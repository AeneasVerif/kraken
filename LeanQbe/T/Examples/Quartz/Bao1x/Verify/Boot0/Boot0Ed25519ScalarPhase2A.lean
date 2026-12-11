/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarPhase1

/-!
# Phase-2B Tier 2C (Part 3): Reflective `BVLinExpr` Abelian-Group Kit, `BitVec 64` Limb Lemmas,
& `Scalar29::montgomery_mul` Stage 2A (`0x6000_e548..0x6000_ea12`, `414` insns)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519ScalarPhase2A`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`ac_rfl`-bombs:
1. Reflective `BVLinExpr` Abelian-group normalizer (`bv_expr_eq`) + `BitVec 64` 32-bit limb lemmas
   (`u64_add_lo_s`, `u64_sub_lo_s`, `bv32_sub_borrow_eq`, `u64_mul_lo_s`, `u64_mul_hi_s`,
   `u64_mul_L8_lo_raw`, `u64_mul_L8_lo_masked`, `u64_mul_L8_hi_masked`, `u64_shr29_lo_hl`,
   `u64_shr29_lo_lh`, `u64_shr29_hi`).
2. Stage 2A of `Scalar29::montgomery_mul` (`0x6000_e548..0x6000_ea12`, `414` branchless insns in
   5 `<= 83`-insn sub-traces, Karatsuba recombination + Montgomery step `n_0`), converting the
   `120`-word `WordTree4` stack back to flat `.word mulSp 120 w717` at `0x6000_ea12`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

public section

/-! ## 1. Reflective `BVLinExpr` Abelian-Group Prover & `BitVec 64` Limb Kit (`<= std3`) -/

/-- Additive/subtractive expression tree over indexed `BitVec w` atoms. -/
inductive BVLinExpr where
  | a (i : Nat)
  | p (x y : BVLinExpr)
  | m (x y : BVLinExpr)

/-- Evaluate a `BVLinExpr` in `BitVec w`. -/
@[expose] def BVLinExpr.eval {w : Nat} (env : Nat → BitVec w) : BVLinExpr → BitVec w
  | .a i => env i
  | .p x y => x.eval env + y.eval env
  | .m x y => x.eval env - y.eval env

/-- Flatten a `BVLinExpr` into a signed atom list. -/
@[expose] def BVLinExpr.flat (sgn : Int) : BVLinExpr → List (Nat × Int) → List (Nat × Int)
  | .a i, acc => (i, sgn) :: acc
  | .p x y, acc => x.flat sgn (y.flat sgn acc)
  | .m x y, acc => x.flat sgn (y.flat (-sgn) acc)

/-- Insert `(i, c)` into a sorted association list, summing duplicate keys and dropping zeros. -/
@[expose] def bvLinAdd (i : Nat) (c : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => if c == 0 then [] else [(i, c)]
  | (j, d) :: t =>
    if i < j then if c == 0 then (j, d) :: t else (i, c) :: (j, d) :: t
    else if i == j then
      let s := c + d
      if s == 0 then t else (j, s) :: t
    else (j, d) :: bvLinAdd i c t

/-- Normalize a signed atom list to canonical sorted sparse form. -/
@[expose] def bvLinNorm (xs : List (Nat × Int)) : List (Nat × Int) :=
  xs.foldr (fun p acc => bvLinAdd p.1 p.2 acc) []

/-- Fast list-backed atom environment for `bv_expr_eq` (zero `match` layout sensitivity). -/
@[expose] def bvEnv {w : Nat} : List (BitVec w) → Nat → BitVec w
  | [], _ => 0#w
  | x :: _, 0 => x
  | _ :: xs, n + 1 => bvEnv xs n

/-- Evaluate a signed atom list in `BitVec w`. -/
@[expose] def bvLinEval {w : Nat} (env : Nat → BitVec w) : List (Nat × Int) → BitVec w
  | [] => 0#w
  | (i, c) :: t => BitVec.ofInt w c * env i + bvLinEval env t

private theorem bv_ofInt_zero (w : Nat) : BitVec.ofInt w 0 = 0#w := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem bv_ofInt_one (w : Nat) : BitVec.ofInt w 1 = 1#w := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem bv_ofInt_add (w : Nat) (a b : Int) :
    BitVec.ofInt w (a + b) = BitVec.ofInt w a + BitVec.ofInt w b :=
  BitVec.ofInt_add a b

private theorem bv_ofInt_neg (w : Nat) (a : Int) :
    BitVec.ofInt w (-a) = -BitVec.ofInt w a := by
  have h := bv_ofInt_add w (-a) a
  rw [Int.add_left_neg, bv_ofInt_zero] at h
  have h2 := congrArg (· - BitVec.ofInt w a) h
  rw [BitVec.add_sub_cancel, BitVec.zero_sub] at h2; exact h2.symm

private theorem bvLinEval_add {w : Nat} (env : Nat → BitVec w) (i : Nat) (c : Int) :
    ∀ xs : List (Nat × Int), bvLinEval env (bvLinAdd i c xs) =
      BitVec.ofInt w c * env i + bvLinEval env xs
  | [] => by
    dsimp only [bvLinAdd]
    by_cases hc : c = 0
    · subst hc; simp [bvLinEval]
    · simp [hc, bvLinEval]
  | (j, d) :: t => by
    dsimp only [bvLinAdd]
    by_cases hlt : i < j
    · rw [ite_eq_left hlt]
      by_cases hc : c = 0
      · subst hc; simp [bvLinEval]
      · simp [hc, bvLinEval]
    · rw [ite_eq_right hlt]
      by_cases heq : i = j
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hs : c + d = 0
        · simp only [hs, beq_self_eq_true, ↓reduceIte, bvLinEval]
          have h0 : BitVec.ofInt w c * env i + BitVec.ofInt w d * env i = 0#w := by
            rw [← BitVec.add_mul, ← bv_ofInt_add, hs, bv_ofInt_zero, BitVec.zero_mul]
          rw [← BitVec.add_assoc, h0, BitVec.zero_add]
        · have hb : (c + d == 0) = false := beq_false_of_ne hs
          rw [hb, ite_eq_right Bool.false_ne_true]
          simp only [bvLinEval, bv_ofInt_add, BitVec.add_mul, BitVec.add_assoc]
      · have hb : (i == j) = false := beq_false_of_ne heq
        rw [hb, ite_eq_right Bool.false_ne_true]
        simp only [bvLinEval, bvLinEval_add env i c t]
        rw [← BitVec.add_assoc, BitVec.add_comm (BitVec.ofInt w d * env j), BitVec.add_assoc]

private theorem bvLinEval_norm {w : Nat} (env : Nat → BitVec w) :
    ∀ xs : List (Nat × Int), bvLinEval env (bvLinNorm xs) = bvLinEval env xs
  | [] => rfl
  | (i, c) :: t => by
    change bvLinEval env (bvLinAdd i c (bvLinNorm t)) = _
    rw [bvLinEval_add, bvLinEval_norm env t]; rfl

private theorem bvLinEval_flat {w : Nat} (env : Nat → BitVec w) :
    ∀ (e : BVLinExpr) (sgn : Int) (acc : List (Nat × Int)),
      bvLinEval env (e.flat sgn acc) =
        BitVec.ofInt w sgn * e.eval env + bvLinEval env acc
  | .a i, sgn, acc => rfl
  | .p x y, sgn, acc => by
    dsimp only [BVLinExpr.flat, BVLinExpr.eval]
    rw [bvLinEval_flat env x sgn, bvLinEval_flat env y sgn, BitVec.mul_add, BitVec.add_assoc]
  | .m x y, sgn, acc => by
    dsimp only [BVLinExpr.flat, BVLinExpr.eval]
    rw [bvLinEval_flat env x sgn, bvLinEval_flat env y (-sgn), bv_ofInt_neg,
        BitVec.neg_mul, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.mul_sub]

/-- **Reflective `BitVec w` Abelian-Group Equality (`<= std3`, discharged by `rfl`!):** -/
theorem bv_expr_eq {w : Nat} (env : Nat → BitVec w) (e1 e2 : BVLinExpr)
    (h : bvLinNorm (e1.flat 1 []) = bvLinNorm (e2.flat 1 [])) :
    e1.eval env = e2.eval env := by
  have h1 : bvLinEval env (bvLinNorm (e1.flat 1 [])) = e1.eval env := by
    rw [bvLinEval_norm, bvLinEval_flat, bv_ofInt_one, BitVec.one_mul, bvLinEval, BitVec.add_zero]
  have h2 : bvLinEval env (bvLinNorm (e2.flat 1 [])) = e2.eval env := by
    rw [bvLinEval_norm, bvLinEval_flat, bv_ofInt_one, BitVec.one_mul, bvLinEval, BitVec.add_zero]
  rw [← h1, h, h2]

theorem edL29_0_eq : (0x1cf5d3ed#32 : BitVec 32) = edL29 (f9 0) := by decide
theorem edL29_1_eq : (0x009318d2#32 : BitVec 32) = edL29 (f9 1) := by decide
theorem edL29_2_eq : (0x1de73596#32 : BitVec 32) = edL29 (f9 2) := by decide
theorem edL29_3_eq : (0x1df3bd45#32 : BitVec 32) = edL29 (f9 3) := by decide
theorem edL29_4_eq : (0x0000014d#32 : BitVec 32) = edL29 (f9 4) := by decide
theorem edL29_8_eq : (0x00100000#32 : BitVec 32) = edL29 (f9 8) := by decide

theorem u64_add_lo_s (x y : BitVec 64) : s64Lo x + s64Lo y = s64Lo (x + y) :=
  u64_add_lo_v2 x y

theorem u64_sub_lo_s (x y : BitVec 64) : s64Lo x - s64Lo y = s64Lo (x - y) := by
  have h : s64Lo (x - y) + s64Lo y = s64Lo x := by
    rw [u64_add_lo_s, BitVec.sub_add_cancel]
  have h2 := congrArg (· - s64Lo y) h
  rw [BitVec.add_sub_cancel] at h2; exact h2.symm

theorem bv32_sub_borrow_eq (x y : BitVec 64) :
    (if (s64Lo x).ult (s64Lo y) then 1#32 else 0#32) = s64Hi x - s64Hi y - s64Hi (x - y) := by
  have h := u64_add_hi_v2 (x - y) y
  rw [BitVec.sub_add_cancel] at h
  have hAdd : s64Lo (x - y) + s64Lo y = s64Lo x := by
    rw [u64_add_lo_s, BitVec.sub_add_cancel]
  have hSym : (s64Lo (x - y) + s64Lo y).ult (s64Lo (x - y)) = (s64Lo x).ult (s64Lo y) := by
    rw [hAdd]
    change decide ((s64Lo x).toNat < (s64Lo (x - y)).toNat) =
           decide ((s64Lo x).toNat < (s64Lo y).toNat)
    have hSub : (s64Lo (x - y)).toNat =
        ((s64Lo x).toNat + (2 ^ 32 - (s64Lo y).toNat)) % 2 ^ 32 := by
      rw [← u64_sub_lo_s, BitVec.toNat_sub, Nat.add_comm]
    have hx := (s64Lo x).isLt; have hy := (s64Lo y).isLt
    by_cases hlt : (s64Lo x).toNat < (s64Lo y).toNat
    · rw [decide_eq_true hlt, hSub, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_true (by omega)
    · rw [decide_eq_false hlt, hSub]
      have h1 : (s64Lo x).toNat + (2 ^ 32 - (s64Lo y).toNat) =
          ((s64Lo x).toNat - (s64Lo y).toNat) + 2 ^ 32 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
  change (if (s64Lo (x - y) + s64Lo y).ult (s64Lo (x - y)) then 1#32 else 0#32) +
      (s64Hi (x - y) + s64Hi y) = s64Hi x at h
  rw [hSym] at h
  have h2 := congrArg (fun u => u - s64Hi y - s64Hi (x - y)) h
  have hL : (if (s64Lo x).ult (s64Lo y) then 1#32 else 0#32) + (s64Hi (x - y) + s64Hi y) -
      s64Hi y - s64Hi (x - y) = if (s64Lo x).ult (s64Lo y) then 1#32 else 0#32 := by
    rw [← BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.add_sub_cancel]
  rw [hL] at h2; exact h2

theorem u64_mul_lo_s (a b : BitVec 32) :
    a * b = s64Lo (a.zeroExtend 64 * b.zeroExtend 64) := u32_mul_lo a b

theorem u64_mul_hi_s (a b : BitVec 32) :
    rvMulhu a b = s64Hi (a.zeroExtend 64 * b.zeroExtend 64) := u32_mul_hi a b

theorem rvMulhu_comm_s (a b : BitVec 32) : rvMulhu a b = rvMulhu b a := by
  unfold rvMulhu; rw [BitVec.mul_comm]

theorem u64_mul_L8_lo_raw (x : BitVec 32) :
    x <<< 20 = s64Lo (mL64 (x &&& SCALAR_M29) (f9 8)) := by
  dsimp only [mL64]; rw [← edL29_8_eq, ← u64_mul_lo_s]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h20 : (0x00100000#32 : BitVec 32) = 1#32 <<< 20 := rfl
  rw [h20, show (x &&& SCALAR_M29) * (1#32 <<< 20) = (x &&& SCALAR_M29) <<< 20 from by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (1#32 <<< 20 : BitVec 32).toNat = 2 ^ 20 from rfl,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases hlt : i < 20
  · simp [hlt]
  · have h29 : (SCALAR_M29 : BitVec 32).getLsbD (i - 20) = true := by
      have h12 : i - 20 < 12 := by omega
      match hi' : i - 20 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
      | _ + 12 => omega
    simp [hlt, h29]

theorem u64_mul_L8_lo_masked (x : BitVec 32) :
    (x &&& SCALAR_M29) <<< 20 = s64Lo (mL64 (x &&& SCALAR_M29) (f9 8)) := by
  have h : (x &&& SCALAR_M29) &&& SCALAR_M29 = x &&& SCALAR_M29 := by
    rw [BitVec.and_assoc, BitVec.and_self]
  simpa only [h] using u64_mul_L8_lo_raw (x &&& SCALAR_M29)

theorem u64_mul_L8_hi_masked (x : BitVec 32) :
    (x &&& SCALAR_M29).ushiftRight 12 = s64Hi (mL64 (x &&& SCALAR_M29) (f9 8)) := by
  dsimp only [mL64, s64Hi]; rw [← edL29_8_eq]
  apply BitVec.eq_of_toNat_eq
  have hMask : (x &&& SCALAR_M29).toNat < 2 ^ 29 := by
    have hm : SCALAR_M29 = BitVec.ofNat 32 (2 ^ 29 - 1) := rfl
    rw [hm, BitVec.toNat_and, show (BitVec.ofNat 32 (2 ^ 29 - 1)).toNat = 2 ^ 29 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hZ1 : ((x &&& SCALAR_M29).zeroExtend 64).toNat = (x &&& SCALAR_M29).toNat := by
    change ((x &&& SCALAR_M29).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hZ2 : ((0x00100000#32 : BitVec 32).zeroExtend 64).toNat = 2 ^ 20 := rfl
  have hLt64 : (x &&& SCALAR_M29).toNat * 2 ^ 20 < 2 ^ 64 := by omega
  change ((x &&& SCALAR_M29) >>> 12).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.extractLsb'_toNat,
      BitVec.toNat_mul, hZ1, hZ2, Nat.mod_eq_of_lt hLt64, Nat.shiftRight_eq_div_pow]
  have h1 : (x &&& SCALAR_M29).toNat * 2 ^ 20 / 2 ^ 32 = (x &&& SCALAR_M29).toNat / 2 ^ 12 := by
    rw [show (2 ^ 32 : Nat) = 2 ^ 12 * 2 ^ 20 from by decide, Nat.mul_div_mul_right _ _ (by decide)]
  rw [h1, Nat.mod_eq_of_lt (by omega)]

theorem u64_shr29_lo_hl (s : BitVec 64) :
    (s64Hi s <<< 3) ||| (s64Lo s).ushiftRight 29 = s64Lo (s.ushiftRight 29) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((s.extractLsb' 32 32 <<< 3) ||| (s.extractLsb' 0 32 >>> 29)).getLsbD i =
    ((s >>> 29).extractLsb' 0 32).getLsbD i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h3 : i < 3
  · simp [h3, show i + 29 < 32 by omega, Nat.add_comm 29 i]
  · simp [h3, show ¬(29 + i < 32) by omega, show i - 3 < 32 by omega,
          show 32 + (i - 3) = 29 + i by omega, show 29 + i < 64 by omega]

theorem u64_shr29_lo_lh (s : BitVec 64) :
    (s64Lo s).ushiftRight 29 ||| (s64Hi s <<< 3) = s64Lo (s.ushiftRight 29) := by
  rw [BitVec.or_comm]; exact u64_shr29_lo_hl s

theorem u64_shr29_hi (s : BitVec 64) :
    (s64Hi s).ushiftRight 29 = s64Hi (s.ushiftRight 29) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change ((s.extractLsb' 32 32) >>> 29).getLsbD i = ((s >>> 29).extractLsb' 32 32).getLsbD i
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · simp [show 29 + i < 32 by omega, show 32 + (29 + i) = 29 + (32 + i) by omega]
  · have hge : s.getLsbD (29 + (32 + i)) = false := by
      have hPow : s.toNat < 2 ^ (29 + (32 + i)) :=
        Nat.lt_of_lt_of_le s.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hPow]; rfl
    simp [show ¬(29 + i < 32) by omega, hge]

theorem montP0_snd_eq (z : Fin 17 → BitVec 64) :
    (montP0 z).2 = (s64Lo (z (f17 0)) * SCALAR_LFACTOR) &&& SCALAR_M29 := rfl

theorem montP0_fst_eq (z : Fin 17 → BitVec 64) :
    (z (f17 0) + mL64 (montP0 z).2 (f9 0)).ushiftRight 29 = (montP0 z).1 := rfl

theorem montP0_fst_p0 (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    (mL64 (montP0 z).2 (f9 0) + P (f65 0)).ushiftRight 29 = (montP0 z).1 := by
  intro z
  have hz0 : P (f65 0) = z (f17 0) := rfl
  rw [BitVec.add_comm, hz0]; exact montP0_fst_eq z

theorem u64_mul_L8_lo_p0 (z : Fin 17 → BitVec 64) :
    (s64Lo (z (f17 0)) * SCALAR_LFACTOR) <<< 20 = s64Lo (mL64 (montP0 z).2 (f9 8)) :=
  u64_mul_L8_lo_raw _

theorem u64_mul_L8_hi_p0 (z : Fin 17 → BitVec 64) :
    (montP0 z).2.ushiftRight 12 = s64Hi (mL64 (montP0 z).2 (f9 8)) :=
  u64_mul_L8_hi_masked _

theorem congrArg2 {α β γ : Type} (f : α → β → γ) {a1 a2 : α} {b1 b2 : β}
    (h1 : a1 = a2) (h2 : b1 = b2) : f a1 b1 = f a2 b2 := by rw [h1, h2]

theorem lo_add {a b : BitVec 32} {x y : BitVec 64} (v : BitVec 32) (z : BitVec 64)
    (hv : v = a + b) (h1 : a = s64Lo x) (h2 : b = s64Lo y) (he : x + y = z) : v = s64Lo z :=
  hv ▸ he ▸ by rw [h1, h2]; exact u64_add_lo_s x y

theorem lo_sub {a b : BitVec 32} {x y : BitVec 64} (v : BitVec 32) (z : BitVec 64)
    (hv : v = a - b) (h1 : a = s64Lo x) (h2 : b = s64Lo y) (he : x - y = z) : v = s64Lo z :=
  hv ▸ he ▸ by rw [h1, h2]; exact u64_sub_lo_s x y

theorem sltu_hi {a b : BitVec 32} (v : BitVec 32) (x y d : BitVec 64)
    (hv : v = if a.ult b then 1#32 else 0#32) (h1 : a = s64Lo x) (h2 : b = s64Lo y)
    (he : x - y = d) : v = s64Hi x - s64Hi y - s64Hi d :=
  hv ▸ he ▸ by rw [h1, h2]; exact bv32_sub_borrow_eq x y

theorem hi_add {a b x y : BitVec 32} (v : BitVec 32) (hv : v = a + b)
    (h1 : a = x) (h2 : b = y) : v = x + y := by rw [hv, h1, h2]
theorem hi_add_to {a b x y : BitVec 32} (v z : BitVec 32) (hv : v = a + b)
    (h1 : a = x) (h2 : b = y) (he : x + y = z) : v = z := by rw [hv, h1, h2, he]
theorem hi_sub {a b x y : BitVec 32} (v : BitVec 32) (hv : v = a - b)
    (h1 : a = x) (h2 : b = y) : v = x - y := by rw [hv, h1, h2]
theorem hi_sub_to {a b x y : BitVec 32} (v z : BitVec 32) (hv : v = a - b)
    (h1 : a = x) (h2 : b = y) (he : x - y = z) : v = z := by rw [hv, h1, h2, he]
theorem lo_zadd {a : BitVec 32} {x : BitVec 64} (v : BitVec 32) (hv : v = 0#32 + a)
    (h : a = s64Lo x) : v = s64Lo x := by rw [hv, BitVec.zero_add, h]
theorem hi_zadd {a x : BitVec 32} (v : BitVec 32) (hv : v = 0#32 + a)
    (h : a = x) : v = x := by rw [hv, BitVec.zero_add, h]

/-! ## 2. Stage 2A (`0x6000_e548..0x6000_ea12`, 414 insns = 5 Sub-Traces) -/

private noncomputable def tr_sp2a_1 : List (BitVec 32 × Nat × Operation) := [
  (0x6000e548#32, 4, .SLTU .a4 .s6 .a1), (0x6000e54c#32, 2, .SW .s6 ⟨.sp, (.int64 8)⟩),
  (0x6000e54e#32, 4, .LW .s10 ⟨.sp, (.int64 376)⟩), (0x6000e552#32, 2, .ADD .s10 .s10 .a4),
  (0x6000e554#32, 4, .LW .a0 ⟨.sp, (.int64 356)⟩), (0x6000e558#32, 2, .LW .a1 ⟨.sp, (.int64 64)⟩),
  (0x6000e55a#32, 2, .ADD .a1 .a1 .a0), (0x6000e55c#32, 4, .SLTU .a2 .a1 .a0),
  (0x6000e560#32, 2, .ADD .s8 .s8 .a2), (0x6000e562#32, 2, .LW .s1 ⟨.sp, (.int64 68)⟩),
  (0x6000e564#32, 2, .ADD .s1 .s1 .s2), (0x6000e566#32, 4, .SLTU .s0 .s1 .s2),
  (0x6000e56a#32, 2, .ADD .s9 .s9 .s0), (0x6000e56c#32, 2, .LW .a0 ⟨.sp, (.int64 72)⟩),
  (0x6000e56e#32, 2, .LW .a6 ⟨.sp, (.int64 40)⟩), (0x6000e570#32, 2, .ADD .a6 .a6 .a0),
  (0x6000e572#32, 4, .SLTU .a5 .a6 .a0), (0x6000e576#32, 2, .ADD .t4 .t4 .a5),
  (0x6000e578#32, 2, .LW .a4 ⟨.sp, (.int64 48)⟩), (0x6000e57a#32, 2, .ADD .a4 .a4 .t6),
  (0x6000e57c#32, 4, .SLTU .a5 .a4 .t6), (0x6000e580#32, 2, .ADD .s11 .s11 .a5),
  (0x6000e582#32, 2, .LW .a5 ⟨.sp, (.int64 132)⟩), (0x6000e584#32, 2, .LW .a0 ⟨.sp, (.int64 112)⟩),
  (0x6000e586#32, 2, .ADD .a5 .a5 .a0), (0x6000e588#32, 4, .SLTU .a2 .a5 .a0),
  (0x6000e58c#32, 4, .LW .s4 ⟨.sp, (.int64 380)⟩), (0x6000e590#32, 2, .ADD .s4 .s4 .a2),
  (0x6000e592#32, 2, .LW .s0 ⟨.sp, (.int64 36)⟩), (0x6000e594#32, 2, .ADD .s0 .s0 .s3),
  (0x6000e596#32, 4, .SLTU .a3 .s0 .s3), (0x6000e59a#32, 4, .ADD .t6 .t2 .a3),
  (0x6000e59e#32, 2, .LW .a2 ⟨.sp, (.int64 52)⟩), (0x6000e5a0#32, 2, .ADD .a2 .a2 .s0),
  (0x6000e5a2#32, 4, .SLTU .s3 .a2 .s0), (0x6000e5a6#32, 4, .SLTU .s2 .a2 .a5),
  (0x6000e5aa#32, 2, .SUB .a2 .a2 .a5), (0x6000e5ac#32, 2, .SW .a2 ⟨.sp, (.int64 140)⟩),
  (0x6000e5ae#32, 4, .LW .a0 ⟨.sp, (.int64 360)⟩), (0x6000e5b2#32, 2, .LW .a3 ⟨.sp, (.int64 104)⟩),
  (0x6000e5b4#32, 2, .ADD .a3 .a3 .a0), (0x6000e5b6#32, 4, .SLTU .a5 .a3 .a0),
  (0x6000e5ba#32, 4, .ADD .s5 .t1 .a5), (0x6000e5be#32, 2, .LW .a5 ⟨.sp, (.int64 56)⟩),
  (0x6000e5c0#32, 2, .ADD .a5 .a5 .t3), (0x6000e5c2#32, 4, .SLTU .s0 .a5 .t3),
  (0x6000e5c6#32, 4, .LW .t3 ⟨.sp, (.int64 372)⟩), (0x6000e5ca#32, 2, .ADD .t3 .t3 .s0),
  (0x6000e5cc#32, 2, .LW .a2 ⟨.sp, (.int64 128)⟩), (0x6000e5ce#32, 2, .ADD .a2 .a2 .a3),
  (0x6000e5d0#32, 4, .SLTU .t1 .a2 .a3), (0x6000e5d4#32, 4, .SLTU .t2 .a5 .a2),
  (0x6000e5d8#32, 2, .SUB .a5 .a5 .a2), (0x6000e5da#32, 4, .SW .a5 ⟨.sp, (.int64 356)⟩),
  (0x6000e5de#32, 2, .LW .a2 ⟨.sp, (.int64 120)⟩), (0x6000e5e0#32, 2, .LW .a0 ⟨.sp, (.int64 108)⟩),
  (0x6000e5e2#32, 2, .ADD .a2 .a2 .a0), (0x6000e5e4#32, 4, .SLTU .a5 .a2 .a0),
  (0x6000e5e8#32, 2, .ADD .t0 .t0 .a5), (0x6000e5ea#32, 2, .LW .a3 ⟨.sp, (.int64 124)⟩),
  (0x6000e5ec#32, 2, .LW .a0 ⟨.sp, (.int64 96)⟩), (0x6000e5ee#32, 2, .ADD .a0 .a0 .a3),
  (0x6000e5f0#32, 4, .SLTU .a3 .a0 .a3), (0x6000e5f4#32, 2, .ADD .a7 .a7 .a3),
  (0x6000e5f6#32, 2, .LW .a3 ⟨.sp, (.int64 100)⟩), (0x6000e5f8#32, 2, .LW .a5 ⟨.sp, (.int64 88)⟩),
  (0x6000e5fa#32, 2, .ADD .a3 .a3 .a5), (0x6000e5fc#32, 4, .SW .a3 ⟨.sp, (.int64 360)⟩),
  (0x6000e600#32, 4, .SLTU .s0 .a3 .a5), (0x6000e604#32, 2, .LW .a3 ⟨.sp, (.int64 180)⟩),
  (0x6000e606#32, 2, .ADD .a3 .a3 .s0), (0x6000e608#32, 4, .SW .a3 ⟨.sp, (.int64 380)⟩),
  (0x6000e60c#32, 4, .SLTU .s0 .t5 .s6), (0x6000e610#32, 2, .LW .a3 ⟨.sp, (.int64 60)⟩),
  (0x6000e612#32, 4, .SUB .s0 .a3 .s0), (0x6000e616#32, 2, .LW .s7 ⟨.sp, (.int64 168)⟩),
  (0x6000e618#32, 2, .ADD .s7 .s7 .a1), (0x6000e61a#32, 4, .SLTU .a1 .s7 .a1),
  (0x6000e61e#32, 2, .ADD .s8 .s8 .a1), (0x6000e620#32, 2, .LW .s6 ⟨.sp, (.int64 188)⟩),
  (0x6000e622#32, 2, .ADD .s6 .s6 .s1), (0x6000e624#32, 4, .SLTU .s1 .s6 .s1),
  (0x6000e628#32, 2, .ADD .s9 .s9 .s1)
] -- 83 insns

private noncomputable def tr_sp2a_2 : List (BitVec 32 × Nat × Operation) := [
  (0x6000e62a#32, 2, .LW .a1 ⟨.sp, (.int64 144)⟩), (0x6000e62c#32, 2, .ADD .a1 .a1 .a6),
  (0x6000e62e#32, 4, .SLTU .s1 .a1 .a6), (0x6000e632#32, 4, .ADD .ra .t4 .s1),
  (0x6000e636#32, 2, .LW .a6 ⟨.sp, (.int64 156)⟩), (0x6000e638#32, 2, .ADD .a6 .a6 .a4),
  (0x6000e63a#32, 4, .SLTU .a4 .a6 .a4), (0x6000e63e#32, 2, .ADD .a4 .a4 .s11),
  (0x6000e640#32, 2, .SW .a4 ⟨.sp, (.int64 156)⟩), (0x6000e642#32, 2, .LW .s1 ⟨.sp, (.int64 152)⟩),
  (0x6000e644#32, 2, .ADD .s1 .s1 .a6), (0x6000e646#32, 4, .SLTU .a3 .s1 .a6),
  (0x6000e64a#32, 2, .SW .a3 ⟨.sp, (.int64 124)⟩), (0x6000e64c#32, 2, .LW .a3 ⟨.sp, (.int64 176)⟩),
  (0x6000e64e#32, 4, .SLTU .a4 .s1 .a3), (0x6000e652#32, 2, .SW .a4 ⟨.sp, (.int64 168)⟩),
  (0x6000e654#32, 2, .SUB .s1 .s1 .a3), (0x6000e656#32, 2, .ADD .t6 .t6 .s3),
  (0x6000e658#32, 2, .SW .t6 ⟨.sp, (.int64 120)⟩), (0x6000e65a#32, 4, .ADD .s11 .s4 .s2),
  (0x6000e65e#32, 4, .ADD .s3 .s5 .t1), (0x6000e662#32, 4, .SUB .t4 .t3 .t2),
  (0x6000e666#32, 2, .LW .a3 ⟨.sp, (.int64 184)⟩), (0x6000e668#32, 4, .ADD .a6 .a2 .a3),
  (0x6000e66c#32, 4, .SLTU .a2 .a6 .a2), (0x6000e670#32, 4, .ADD .t2 .t0 .a2),
  (0x6000e674#32, 2, .LW .a2 ⟨.sp, (.int64 160)⟩), (0x6000e676#32, 2, .ADD .a2 .a2 .a0),
  (0x6000e678#32, 4, .SW .a2 ⟨.sp, (.int64 372)⟩), (0x6000e67c#32, 4, .SLTU .a0 .a2 .a0),
  (0x6000e680#32, 2, .ADD .a0 .a0 .a7), (0x6000e682#32, 4, .SW .a0 ⟨.sp, (.int64 376)⟩),
  (0x6000e686#32, 2, .LW .a0 ⟨.sp, (.int64 28)⟩), (0x6000e688#32, 2, .LW .a2 ⟨.sp, (.int64 24)⟩),
  (0x6000e68a#32, 4, .ADD .a3 .a0 .a2), (0x6000e68e#32, 4, .SLTU .a0 .a3 .a0),
  (0x6000e692#32, 2, .SW .a3 ⟨.sp, (.int64 176)⟩), (0x6000e694#32, 2, .LW .t0 ⟨.sp, (.int64 20)⟩),
  (0x6000e696#32, 4, .ADD .t5 .t0 .a0), (0x6000e69a#32, 4, .LUI .a0 (.int64 0x12548)),
  (0x6000e69e#32, 4, .ADDI .a2 .a0 (.int64 (-485))),
  (0x6000e6a2#32, 2, .SW .a2 ⟨.sp, (.int64 188)⟩), (0x6000e6a4#32, 4, .LUI .t3 (.int64 0x20000)),
  (0x6000e6a8#32, 2, .ADDI .t3 .t3 (.int64 (-1))), (0x6000e6aa#32, 2, .SW .t3 ⟨.sp, (.int64 184)⟩),
  (0x6000e6ac#32, 4, .LUI .a0 (.int64 0x932)), (0x6000e6b0#32, 4, .ADDI .s2 .a0 (.int64 (-1838))),
  (0x6000e6b4#32, 2, .LW .t1 ⟨.sp, (.int64 240)⟩), (0x6000e6b6#32, 4, .MUL .a0 .t1 .a2),
  (0x6000e6ba#32, 4, .AND .a2 .a0 .t3), (0x6000e6be#32, 4, .MULHU .t6 .a2 .s2),
  (0x6000e6c2#32, 2, .SW .s2 ⟨.sp, (.int64 180)⟩), (0x6000e6c4#32, 2, .ADD .t6 .t6 .s10),
  (0x6000e6c6#32, 2, .SW .t6 ⟨.sp, (.int64 128)⟩), (0x6000e6c8#32, 4, .SUB .s0 .s0 .s10),
  (0x6000e6cc#32, 2, .LW .t6 ⟨.sp, (.int64 76)⟩), (0x6000e6ce#32, 4, .SLTU .a4 .t6 .s7),
  (0x6000e6d2#32, 2, .LW .a5 ⟨.sp, (.int64 80)⟩), (0x6000e6d4#32, 4, .SUB .t0 .a5 .a4),
  (0x6000e6d8#32, 2, .LW .t3 ⟨.sp, (.int64 116)⟩), (0x6000e6da#32, 2, .LW .a4 ⟨.sp, (.int64 84)⟩),
  (0x6000e6dc#32, 2, .ADD .t3 .t3 .a4), (0x6000e6de#32, 2, .SW .t3 ⟨.sp, (.int64 132)⟩),
  (0x6000e6e0#32, 4, .SLTU .s4 .t3 .a4), (0x6000e6e4#32, 2, .LW .a4 ⟨.sp, (.int64 16)⟩),
  (0x6000e6e6#32, 2, .ADD .a4 .a4 .s4), (0x6000e6e8#32, 2, .SW .a4 ⟨.sp, (.int64 144)⟩),
  (0x6000e6ea#32, 2, .LW .s5 ⟨.sp, (.int64 44)⟩), (0x6000e6ec#32, 2, .LW .a4 ⟨.sp, (.int64 32)⟩),
  (0x6000e6ee#32, 2, .ADD .s5 .s5 .a4), (0x6000e6f0#32, 4, .SLTU .s10 .s5 .a4),
  (0x6000e6f4#32, 2, .LW .a4 ⟨.sp, (.int64 12)⟩), (0x6000e6f6#32, 2, .ADD .a4 .a4 .s10),
  (0x6000e6f8#32, 2, .SW .a4 ⟨.sp, (.int64 152)⟩), (0x6000e6fa#32, 2, .LW .a4 ⟨.sp, (.int64 216)⟩),
  (0x6000e6fc#32, 2, .ADD .s9 .s9 .a4), (0x6000e6fe#32, 4, .LW .a4 ⟨.sp, (.int64 364)⟩),
  (0x6000e702#32, 4, .ADD .s4 .ra .a4), (0x6000e706#32, 4, .LW .a7 ⟨.sp, (.int64 368)⟩),
  (0x6000e70a#32, 4, .ADD .t3 .a1 .a7), (0x6000e70e#32, 4, .SLTU .a1 .t3 .a1),
  (0x6000e712#32, 2, .LW .a4 ⟨.sp, (.int64 220)⟩), (0x6000e714#32, 2, .ADD .a4 .a4 .a1)
] -- 83 insns

private noncomputable def tr_sp2a_3 : List (BitVec 32 × Nat × Operation) := [
  (0x6000e716#32, 2, .LW .a1 ⟨.sp, (.int64 192)⟩), (0x6000e718#32, 2, .LW .ra ⟨.sp, (.int64 156)⟩),
  (0x6000e71a#32, 2, .ADD .ra .ra .a1), (0x6000e71c#32, 2, .LW .a1 ⟨.sp, (.int64 244)⟩),
  (0x6000e71e#32, 2, .LW .a5 ⟨.sp, (.int64 124)⟩), (0x6000e720#32, 4, .SUB .a1 .a5 .a1),
  (0x6000e724#32, 2, .LW .a5 ⟨.sp, (.int64 120)⟩), (0x6000e726#32, 4, .SUB .a5 .a5 .s11),
  (0x6000e72a#32, 2, .SW .a5 ⟨.sp, (.int64 160)⟩), (0x6000e72c#32, 4, .SUB .a5 .t4 .s3),
  (0x6000e730#32, 2, .SW .a5 ⟨.sp, (.int64 192)⟩), (0x6000e732#32, 2, .LW .a5 ⟨.sp, (.int64 212)⟩),
  (0x6000e734#32, 2, .ADD .t2 .t2 .a5), (0x6000e736#32, 4, .LW .a5 ⟨.sp, (.int64 356)⟩),
  (0x6000e73a#32, 4, .SLTU .a5 .a3 .a5), (0x6000e73e#32, 4, .SUB .a3 .t5 .a5),
  (0x6000e742#32, 2, .SW .a3 ⟨.sp, (.int64 212)⟩), (0x6000e744#32, 2, .LW .s10 ⟨.sp, (.int64 148)⟩),
  (0x6000e746#32, 2, .ADD .s10 .s10 .s0), (0x6000e748#32, 4, .LUI .a5 (.int64 0x1de73)),
  (0x6000e74c#32, 4, .ADDI .t4 .a5 (.int64 1430)), (0x6000e750#32, 4, .MULHU .a5 .a2 .t4),
  (0x6000e754#32, 2, .SW .t4 ⟨.sp, (.int64 216)⟩), (0x6000e756#32, 4, .ADD .s11 .a5 .s8),
  (0x6000e75a#32, 4, .SUB .a3 .t0 .s8), (0x6000e75e#32, 2, .SW .a3 ⟨.sp, (.int64 120)⟩),
  (0x6000e760#32, 4, .SLLI .a7 .a0 20), (0x6000e764#32, 4, .LW .t5 ⟨.sp, (.int64 264)⟩),
  (0x6000e768#32, 2, .ADD .t5 .t5 .s6), (0x6000e76a#32, 4, .SRLI .a5 .a2 12),
  (0x6000e76e#32, 4, .SLTU .s0 .a7 .t5), (0x6000e772#32, 4, .SUB .s0 .a5 .s0),
  (0x6000e776#32, 4, .SLTU .s3 .t5 .s6), (0x6000e77a#32, 2, .ADD .s3 .s3 .s9),
  (0x6000e77c#32, 2, .SW .s3 ⟨.sp, (.int64 148)⟩), (0x6000e77e#32, 2, .ADD .a4 .a4 .s4),
  (0x6000e780#32, 4, .SW .a4 ⟨.sp, (.int64 264)⟩), (0x6000e784#32, 2, .ADD .a1 .a1 .ra),
  (0x6000e786#32, 2, .SW .a1 ⟨.sp, (.int64 124)⟩), (0x6000e788#32, 2, .LW .a0 ⟨.sp, (.int64 252)⟩),
  (0x6000e78a#32, 2, .ADD .a0 .a0 .a6), (0x6000e78c#32, 4, .SW .a0 ⟨.sp, (.int64 364)⟩),
  (0x6000e790#32, 4, .SLTU .a1 .a0 .a6), (0x6000e794#32, 2, .ADD .a1 .a1 .t2),
  (0x6000e796#32, 4, .SW .a1 ⟨.sp, (.int64 368)⟩), (0x6000e79a#32, 4, .LUI .a1 (.int64 0x1cf5d)),
  (0x6000e79e#32, 4, .ADDI .a3 .a1 (.int64 1005)), (0x6000e7a2#32, 2, .SW .a3 ⟨.sp, (.int64 220)⟩),
  (0x6000e7a4#32, 4, .MULHU .a1 .a2 .a3), (0x6000e7a8#32, 4, .LW .s8 ⟨.sp, (.int64 300)⟩),
  (0x6000e7ac#32, 4, .ADD .a4 .a1 .s8), (0x6000e7b0#32, 4, .SLTU .a1 .s1 .t1),
  (0x6000e7b4#32, 2, .ADD .s8 .s8 .a1), (0x6000e7b6#32, 2, .LW .a1 ⟨.sp, (.int64 136)⟩),
  (0x6000e7b8#32, 4, .SLTU .t2 .a1 .s1), (0x6000e7bc#32, 2, .SUB .a1 .a1 .s1),
  (0x6000e7be#32, 2, .SW .a1 ⟨.sp, (.int64 156)⟩), (0x6000e7c0#32, 4, .SUB .s1 .s1 .t1),
  (0x6000e7c4#32, 4, .SW .s1 ⟨.sp, (.int64 300)⟩), (0x6000e7c8#32, 4, .MUL .s1 .a2 .a3),
  (0x6000e7cc#32, 4, .ADD .s3 .s1 .t1), (0x6000e7d0#32, 4, .SLTU .s1 .s3 .s1),
  (0x6000e7d4#32, 4, .ADD .s4 .a4 .s1), (0x6000e7d8#32, 2, .LW .s9 ⟨.sp, (.int64 8)⟩),
  (0x6000e7da#32, 2, .LW .a0 ⟨.sp, (.int64 0)⟩), (0x6000e7dc#32, 4, .SUB .a3 .a0 .s9),
  (0x6000e7e0#32, 4, .MUL .s1 .a2 .s2), (0x6000e7e4#32, 2, .ADD .s9 .s9 .s1),
  (0x6000e7e6#32, 4, .SLTU .s6 .s9 .s1), (0x6000e7ea#32, 2, .LW .a0 ⟨.sp, (.int64 128)⟩),
  (0x6000e7ec#32, 2, .ADD .s6 .s6 .a0), (0x6000e7ee#32, 2, .SW .s6 ⟨.sp, (.int64 136)⟩),
  (0x6000e7f0#32, 4, .SUB .a0 .t6 .s7), (0x6000e7f4#32, 4, .MUL .s1 .a2 .t4),
  (0x6000e7f8#32, 2, .ADD .s7 .s7 .s1), (0x6000e7fa#32, 2, .SW .s7 ⟨.sp, (.int64 252)⟩),
  (0x6000e7fc#32, 4, .SLTU .s1 .s7 .s1), (0x6000e800#32, 2, .ADD .s1 .s1 .s11),
  (0x6000e802#32, 2, .SW .s1 ⟨.sp, (.int64 240)⟩), (0x6000e804#32, 4, .LUI .s1 (.int64 0x1df3c)),
  (0x6000e808#32, 4, .ADDI .s11 .s1 (.int64 (-699))), (0x6000e80c#32, 4, .MUL .t0 .a2 .s11),
  (0x6000e810#32, 2, .ADD .t0 .t0 .t5)
] -- 83 insns

private noncomputable def tr_sp2a_4 : List (BitVec 32 × Nat × Operation) := [
  (0x6000e812#32, 2, .SW .t0 ⟨.sp, (.int64 244)⟩), (0x6000e814#32, 4, .SUB .a6 .a7 .t5),
  (0x6000e818#32, 4, .SLTU .t5 .t0 .t5), (0x6000e81c#32, 4, .MULHU .s6 .a2 .s11),
  (0x6000e820#32, 2, .ADD .s6 .s6 .t5), (0x6000e822#32, 2, .LW .a1 ⟨.sp, (.int64 200)⟩),
  (0x6000e824#32, 2, .ADD .a1 .a1 .a3), (0x6000e826#32, 4, .SLTU .a3 .a1 .a3),
  (0x6000e82a#32, 2, .ADD .s10 .s10 .a3), (0x6000e82c#32, 2, .LW .a3 ⟨.sp, (.int64 228)⟩),
  (0x6000e82e#32, 2, .LW .s2 ⟨.sp, (.int64 120)⟩), (0x6000e830#32, 2, .ADD .s2 .s2 .a3),
  (0x6000e832#32, 2, .LW .a3 ⟨.sp, (.int64 224)⟩), (0x6000e834#32, 2, .ADD .a3 .a3 .a0),
  (0x6000e836#32, 4, .SLTU .a0 .a3 .a0), (0x6000e83a#32, 2, .LW .a5 ⟨.sp, (.int64 204)⟩),
  (0x6000e83c#32, 4, .ADD .t4 .a0 .a5), (0x6000e840#32, 2, .LW .s1 ⟨.sp, (.int64 164)⟩),
  (0x6000e842#32, 4, .ADD .t1 .s0 .s1), (0x6000e846#32, 4, .LW .t5 ⟨.sp, (.int64 304)⟩),
  (0x6000e84a#32, 2, .ADD .t5 .t5 .t3), (0x6000e84c#32, 2, .LW .s1 ⟨.sp, (.int64 132)⟩),
  (0x6000e84e#32, 4, .SLTU .s7 .s1 .t5), (0x6000e852#32, 2, .LW .a0 ⟨.sp, (.int64 144)⟩),
  (0x6000e854#32, 4, .SUB .ra .a0 .s7), (0x6000e858#32, 2, .LW .a0 ⟨.sp, (.int64 172)⟩),
  (0x6000e85a#32, 4, .SUB .t2 .a0 .t2), (0x6000e85e#32, 4, .LW .a0 ⟨.sp, (.int64 388)⟩),
  (0x6000e862#32, 2, .LW .a5 ⟨.sp, (.int64 140)⟩), (0x6000e864#32, 2, .ADD .a0 .a0 .a5),
  (0x6000e866#32, 4, .SLTU .t0 .s5 .a0), (0x6000e86a#32, 2, .LW .a4 ⟨.sp, (.int64 152)⟩),
  (0x6000e86c#32, 4, .SUB .t0 .a4 .t0), (0x6000e870#32, 4, .SLTU .s0 .t5 .t3),
  (0x6000e874#32, 4, .LW .a7 ⟨.sp, (.int64 264)⟩), (0x6000e878#32, 2, .ADD .a7 .a7 .s0),
  (0x6000e87a#32, 2, .LW .a4 ⟨.sp, (.int64 168)⟩), (0x6000e87c#32, 2, .LW .s0 ⟨.sp, (.int64 124)⟩),
  (0x6000e87e#32, 4, .SUB .a4 .s0 .a4), (0x6000e882#32, 4, .LW .s0 ⟨.sp, (.int64 292)⟩),
  (0x6000e886#32, 4, .SUB .s8 .s8 .s0), (0x6000e88a#32, 4, .ADDI .t3 .x0 (.int64 333)),
  (0x6000e88e#32, 4, .MUL .s0 .a2 .t3), (0x6000e892#32, 4, .MULHU .a2 .a2 .t3),
  (0x6000e896#32, 4, .ADD .s7 .t5 .s0), (0x6000e89a#32, 4, .SUB .s1 .s1 .t5),
  (0x6000e89e#32, 2, .SW .s1 ⟨.sp, (.int64 228)⟩), (0x6000e8a0#32, 4, .SLTU .s0 .s7 .t5),
  (0x6000e8a4#32, 4, .ADD .t3 .a2 .s0), (0x6000e8a8#32, 4, .SUB .t6 .s5 .a0),
  (0x6000e8ac#32, 4, .SLTU .a0 .a0 .a5), (0x6000e8b0#32, 4, .ADD .a2 .a1 .a5),
  (0x6000e8b4#32, 4, .SW .a2 ⟨.sp, (.int64 292)⟩), (0x6000e8b8#32, 4, .SLTU .a1 .a2 .a1),
  (0x6000e8bc#32, 2, .LW .s0 ⟨.sp, (.int64 160)⟩), (0x6000e8be#32, 2, .ADD .a1 .a1 .s0),
  (0x6000e8c0#32, 2, .ADD .a1 .a1 .s10), (0x6000e8c2#32, 4, .SW .a1 ⟨.sp, (.int64 264)⟩),
  (0x6000e8c6#32, 2, .ADD .s2 .s2 .t4), (0x6000e8c8#32, 4, .LW .a1 ⟨.sp, (.int64 260)⟩),
  (0x6000e8cc#32, 2, .ADD .a1 .a1 .a3), (0x6000e8ce#32, 2, .LW .s10 ⟨.sp, (.int64 192)⟩),
  (0x6000e8d0#32, 2, .LW .a2 ⟨.sp, (.int64 212)⟩), (0x6000e8d2#32, 4, .SUB .a2 .a2 .s10),
  (0x6000e8d6#32, 4, .SW .a2 ⟨.sp, (.int64 304)⟩), (0x6000e8da#32, 4, .SLTU .a3 .a1 .a3),
  (0x6000e8de#32, 2, .ADD .s10 .s10 .a3), (0x6000e8e0#32, 2, .LW .a2 ⟨.sp, (.int64 148)⟩),
  (0x6000e8e2#32, 2, .ADD .s6 .s6 .a2), (0x6000e8e4#32, 4, .SUB .a5 .t1 .a2),
  (0x6000e8e8#32, 2, .LW .a3 ⟨.sp, (.int64 208)⟩), (0x6000e8ea#32, 2, .ADD .a3 .a3 .a6),
  (0x6000e8ec#32, 4, .SLTU .s1 .a3 .a6), (0x6000e8f0#32, 2, .LW .a2 ⟨.sp, (.int64 236)⟩),
  (0x6000e8f2#32, 2, .ADD .s1 .s1 .a2), (0x6000e8f4#32, 2, .LW .a2 ⟨.sp, (.int64 232)⟩),
  (0x6000e8f6#32, 2, .ADD .t2 .t2 .a2), (0x6000e8f8#32, 4, .LW .a2 ⟨.sp, (.int64 384)⟩),
  (0x6000e8fc#32, 2, .ADD .a2 .a2 .s0), (0x6000e8fe#32, 4, .ADD .t1 .a2 .a0),
  (0x6000e902#32, 2, .LW .a0 ⟨.sp, (.int64 196)⟩), (0x6000e904#32, 2, .ADD .t0 .t0 .a0),
  (0x6000e906#32, 4, .SRLI .a2 .s3 29)
] -- 83 insns

private noncomputable def tr_sp2a_5 : List (BitVec 32 × Nat × Operation) := [
  (0x6000e90a#32, 4, .SLLI .s0 .s4 3), (0x6000e90e#32, 4, .OR .t5 .a2 .s0),
  (0x6000e912#32, 4, .SRLI .a2 .s4 29), (0x6000e916#32, 2, .LW .s4 ⟨.sp, (.int64 136)⟩),
  (0x6000e918#32, 2, .ADD .s4 .s4 .a2), (0x6000e91a#32, 4, .ADD .a6 .s2 .s10),
  (0x6000e91e#32, 4, .ADD .s3 .a5 .s1), (0x6000e922#32, 4, .LW .a5 ⟨.sp, (.int64 276)⟩),
  (0x6000e926#32, 2, .ADD .a5 .a5 .a3), (0x6000e928#32, 4, .SLTU .a3 .a5 .a3),
  (0x6000e92c#32, 4, .LW .a2 ⟨.sp, (.int64 272)⟩), (0x6000e930#32, 2, .ADD .a3 .a3 .a2),
  (0x6000e932#32, 4, .ADD .s2 .a7 .t3), (0x6000e936#32, 4, .SUB .t3 .ra .a7),
  (0x6000e93a#32, 4, .SUB .a2 .a4 .s8), (0x6000e93e#32, 4, .SUB .a4 .t2 .a4),
  (0x6000e942#32, 4, .LW .s1 ⟨.sp, (.int64 280)⟩), (0x6000e946#32, 2, .LW .a0 ⟨.sp, (.int64 156)⟩),
  (0x6000e948#32, 2, .ADD .s1 .s1 .a0), (0x6000e94a#32, 4, .SLTU .s0 .s1 .a0),
  (0x6000e94e#32, 2, .LW .a0 ⟨.sp, (.int64 248)⟩), (0x6000e950#32, 2, .ADD .s0 .s0 .a0),
  (0x6000e952#32, 4, .SUB .t2 .t0 .t1), (0x6000e956#32, 4, .LW .t0 ⟨.sp, (.int64 320)⟩),
  (0x6000e95a#32, 4, .LW .a0 ⟨.sp, (.int64 300)⟩), (0x6000e95e#32, 2, .ADD .t0 .t0 .a0),
  (0x6000e960#32, 4, .SLTU .a0 .t0 .a0), (0x6000e964#32, 4, .ADD .s10 .a2 .a0),
  (0x6000e968#32, 4, .LW .a2 ⟨.sp, (.int64 356)⟩), (0x6000e96c#32, 2, .LW .a0 ⟨.sp, (.int64 176)⟩),
  (0x6000e96e#32, 2, .SUB .a0 .a0 .a2), (0x6000e970#32, 4, .SW .a0 ⟨.sp, (.int64 320)⟩),
  (0x6000e974#32, 2, .ADD .a2 .a2 .a1), (0x6000e976#32, 4, .SW .a2 ⟨.sp, (.int64 300)⟩),
  (0x6000e97a#32, 4, .SLTU .a1 .a2 .a1), (0x6000e97e#32, 2, .ADD .a1 .a1 .a6),
  (0x6000e980#32, 4, .SW .a1 ⟨.sp, (.int64 356)⟩), (0x6000e984#32, 2, .ADD .a3 .a3 .s3),
  (0x6000e986#32, 4, .LW .a1 ⟨.sp, (.int64 296)⟩), (0x6000e98a#32, 2, .ADD .a1 .a1 .a5),
  (0x6000e98c#32, 4, .SLTU .a2 .a1 .a5), (0x6000e990#32, 4, .LW .a0 ⟨.sp, (.int64 312)⟩),
  (0x6000e994#32, 2, .ADD .a2 .a2 .a0), (0x6000e996#32, 2, .ADD .a4 .a4 .s0),
  (0x6000e998#32, 4, .LW .a5 ⟨.sp, (.int64 284)⟩), (0x6000e99c#32, 2, .ADD .a5 .a5 .s1),
  (0x6000e99e#32, 4, .SLTU .s0 .a5 .s1), (0x6000e9a2#32, 4, .LW .a0 ⟨.sp, (.int64 268)⟩),
  (0x6000e9a6#32, 2, .ADD .s0 .s0 .a0), (0x6000e9a8#32, 4, .LW .ra ⟨.sp, (.int64 256)⟩),
  (0x6000e9ac#32, 2, .ADD .ra .ra .t6), (0x6000e9ae#32, 4, .SLTU .s3 .ra .t6),
  (0x6000e9b2#32, 2, .ADD .t2 .t2 .s3), (0x6000e9b4#32, 4, .SW .t2 ⟨.sp, (.int64 312)⟩),
  (0x6000e9b8#32, 2, .ADD .a2 .a2 .a3), (0x6000e9ba#32, 4, .LW .a3 ⟨.sp, (.int64 324)⟩),
  (0x6000e9be#32, 2, .ADD .a3 .a3 .a1), (0x6000e9c0#32, 4, .SLTU .a1 .a3 .a1),
  (0x6000e9c4#32, 4, .LW .a0 ⟨.sp, (.int64 308)⟩), (0x6000e9c8#32, 2, .ADD .a1 .a1 .a0),
  (0x6000e9ca#32, 2, .ADD .s0 .s0 .a4), (0x6000e9cc#32, 2, .ADD .t5 .t5 .s9),
  (0x6000e9ce#32, 4, .SLTU .a4 .t5 .s9), (0x6000e9d2#32, 2, .ADD .s4 .s4 .a4),
  (0x6000e9d4#32, 4, .ADD .a4 .a2 .a1), (0x6000e9d8#32, 4, .LW .s9 ⟨.sp, (.int64 288)⟩),
  (0x6000e9dc#32, 2, .ADD .s9 .s9 .a5), (0x6000e9de#32, 4, .SLTU .a2 .s9 .a5),
  (0x6000e9e2#32, 4, .LW .a0 ⟨.sp, (.int64 380)⟩), (0x6000e9e6#32, 2, .SUB .a2 .a2 .a0),
  (0x6000e9e8#32, 2, .ADD .a2 .a2 .s0), (0x6000e9ea#32, 4, .LW .t6 ⟨.sp, (.int64 316)⟩),
  (0x6000e9ee#32, 4, .ADD .a1 .a3 .t6), (0x6000e9f2#32, 4, .SLTU .a3 .a1 .a3),
  (0x6000e9f6#32, 4, .SW .a1 ⟨.sp, (.int64 324)⟩), (0x6000e9fa#32, 4, .LW .a0 ⟨.sp, (.int64 368)⟩),
  (0x6000e9fe#32, 2, .SUB .a3 .a3 .a0), (0x6000ea00#32, 4, .ADD .a6 .a4 .a3),
  (0x6000ea04#32, 4, .LW .t1 ⟨.sp, (.int64 360)⟩), (0x6000ea08#32, 4, .SLTU .a3 .s9 .t1),
  (0x6000ea0c#32, 4, .SUB .s8 .a2 .a3), (0x6000ea10#32, 2, .LW .t6 ⟨.sp, (.int64 188)⟩)
] -- 82 insns

private theorem chk_sp2a_1 : boot0CheckTrace tr_sp2a_1 := by decide
private theorem chk_sp2a_2 : boot0CheckTrace tr_sp2a_2 := by decide
private theorem chk_sp2a_3 : boot0CheckTrace tr_sp2a_3 := by decide
private theorem chk_sp2a_4 : boot0CheckTrace tr_sp2a_4 := by decide
private theorem chk_sp2a_5 : boot0CheckTrace tr_sp2a_5 := by decide

private noncomputable def runScalarP2A_5 (cs0 : CryptoSymStateV2) : Option CryptoSymStateV2 :=
  match cryptoSymTraceV2 tr_sp2a_1 cs0 with
  | none => none
  | some cs1 =>
    match cryptoSymTraceV2 tr_sp2a_2 cs1 with
    | none => none
    | some cs2 =>
      match cryptoSymTraceV2 tr_sp2a_3 cs2 with
      | none => none
      | some cs3 =>
        match cryptoSymTraceV2 tr_sp2a_4 cs3 with
        | none => none
        | some cs4 => cryptoSymTraceV2 tr_sp2a_5 cs4

private theorem runScalarP2A_5_sound {α : Type} (env : MmioEnv 32) (cs0 : CryptoSymStateV2)
    (frame : Mem 32 → Prop) (st0 : MmioState 32) (summary : CryptoSymStateV2 → α) (exp : α)
    (hMatch : cs0.Matches frame st0) (hRun : (runScalarP2A_5 cs0).map summary = some exp) :
    ∃ (cs5 : CryptoSymStateV2) (st5 : MmioState 32),
      Boot0Steps env 414 st0 st5 ∧ st5.mmioLog = st0.mmioLog ∧
      cs5.Matches frame st5 ∧ summary cs5 = exp := by
  obtain ⟨cs5, hR, hEq⟩ := option_map_some_exists hRun
  unfold runScalarP2A_5 at hR
  cases h1 : cryptoSymTraceV2 tr_sp2a_1 cs0 with
  | none => rw [h1] at hR; cases hR
  | some cs1 =>
    rw [h1] at hR; dsimp only at hR
    cases h2 : cryptoSymTraceV2 tr_sp2a_2 cs1 with
    | none => rw [h2] at hR; cases hR
    | some cs2 =>
      rw [h2] at hR; dsimp only at hR
      cases h3 : cryptoSymTraceV2 tr_sp2a_3 cs2 with
      | none => rw [h3] at hR; cases hR
      | some cs3 =>
        rw [h3] at hR; dsimp only at hR
        cases h4 : cryptoSymTraceV2 tr_sp2a_4 cs3 with
        | none => rw [h4] at hR; cases hR
        | some cs4 =>
          rw [h4] at hR; dsimp only at hR
          obtain ⟨st1, hB1, hL1, hM1⟩ := cryptoSymTraceV2_sound env tr_sp2a_1 chk_sp2a_1 hMatch h1
          obtain ⟨st2, hB2, hL2, hM2⟩ := cryptoSymTraceV2_sound env tr_sp2a_2 chk_sp2a_2 hM1 h2
          obtain ⟨st3, hB3, hL3, hM3⟩ := cryptoSymTraceV2_sound env tr_sp2a_3 chk_sp2a_3 hM2 h3
          obtain ⟨st4, hB4, hL4, hM4⟩ := cryptoSymTraceV2_sound env tr_sp2a_4 chk_sp2a_4 hM3 h4
          obtain ⟨st5, hB5, hL5, hM5⟩ := cryptoSymTraceV2_sound env tr_sp2a_5 chk_sp2a_5 hM4 hR
          exact ⟨cs5, st5, (((hB1.trans hB2).trans hB3).trans hB4).trans hB5,
            by rw [hL5, hL4, hL3, hL2, hL1], hM5, hEq⟩

private noncomputable def seg0_z15 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v41 := lo (f65 36) + lo (f65 39); let v42 := if (v41).ult (lo (f65 39)) then 1#32 else 0#32
  let v43 := (hi (f65 36) + hi (f65 39)) + v42
  (v41, v43)

private theorem seg0_z15_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_z15 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 15)), s64Hi (z (f17 15))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x37 := P (f65 39); let x38 := P (f65 36); let x80 := (x38 + x37)
  let v41 := lo (f65 36) + lo (f65 39); let v42 := if (v41).ult (lo (f65 39)) then 1#32 else 0#32
  let v43 := (hi (f65 36) + hi (f65 39)) + v42
  have h_v41 := lo_add v41 x80 rfl rfl rfl rfl
  have h_v42 := sltu_hi v42 x80 x37 x38 rfl h_v41 rfl (show (x80 - x37) = x38 from bv_expr_eq (bvEnv
    [P (f65 36), P (f65 39)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v43 := hi_add_to v43 (s64Hi x80) rfl rfl h_v42 (bv_expr_eq (bvEnv [s64Hi x37, s64Hi x38,
    s64Hi x80]) (.p (.p (.a 1) (.a 0)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  change (v41, v43) = _
  refine Prod.ext ?_ ?_
  · exact h_v41
  · exact h_v43

private noncomputable def seg0_z14 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v38 := lo (f65 35) + lo (f65 32); let v39 := if (v38).ult (lo (f65 32)) then 1#32 else 0#32
  let v40 := ((hi (f65 32) + hi (f65 35)) + hi (f65 38)) + v39; let v69 := lo (f65 38) + v38
  let v70 := if (v69).ult (v38) then 1#32 else 0#32; let v71 := v70 + v40
  (v69, v71)

private theorem seg0_z14_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_z14 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 14)), s64Hi (z (f17 14))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x1 := P (f65 32); let x2 := P (f65 35); let x3 := P (f65 38); let x79 := (x2 + x1)
  let x89 := (x3 + x79)
  let v38 := lo (f65 35) + lo (f65 32); let v39 := if (v38).ult (lo (f65 32)) then 1#32 else 0#32
  let v40 := ((hi (f65 32) + hi (f65 35)) + hi (f65 38)) + v39; let v69 := lo (f65 38) + v38
  let v70 := if (v69).ult (v38) then 1#32 else 0#32; let v71 := v70 + v40
  have h_v38 := lo_add v38 x79 rfl rfl rfl rfl
  have h_v39 := sltu_hi v39 x79 x1 x2 rfl h_v38 rfl (show (x79 - x1) = x2 from bv_expr_eq (bvEnv [P
    (f65 32), P (f65 35)]) (.m (.p (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v40 := hi_add_to v40 ((s64Hi x3 + s64Hi x79)) rfl rfl h_v39 (bv_expr_eq (bvEnv [s64Hi x1,
    s64Hi x2, s64Hi x3, s64Hi x79]) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.m (.m (.a 3) (.a 0)) (.a
    1))) (.p (.a 2) (.a 3)) rfl)
  have h_v69 := lo_add v69 x89 rfl rfl h_v38 rfl
  have h_v70 := sltu_hi v70 x89 x79 x3 rfl h_v69 h_v38 (show (x89 - x79) = x3 from bv_expr_eq (bvEnv
    [P (f65 32), P (f65 35), P (f65 38)]) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 1) (.a 0))) (.a
    2) rfl)
  have h_v71 := hi_add_to v71 (s64Hi x89) rfl h_v70 h_v40 (bv_expr_eq (bvEnv [s64Hi x3, s64Hi x79,
    s64Hi x89]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  change (v69, v71) = _
  refine Prod.ext ?_ ?_
  · exact h_v69.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 32), P (f65 35), P (f65 38)]) (.p
      (.a 2) (.p (.a 1) (.a 0))) (.p (.p (.a 0) (.a 1)) (.a 2)) rfl))
  · exact h_v71.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 32), P (f65 35), P (f65 38)]) (.p
      (.a 2) (.p (.a 1) (.a 0))) (.p (.p (.a 0) (.a 1)) (.a 2)) rfl))

private noncomputable def seg0_z13 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v35 := lo (f65 31) + lo (f65 34); let v36 := if (v35).ult (lo (f65 34)) then 1#32 else 0#32
  let v37 := ((hi (f65 31) + hi (f65 34)) + hi (f65 28)) + v36; let v66 := v35 + lo (f65 28)
  let v67 := if (v66).ult (v35) then 1#32 else 0#32; let v68 := v37 + v67
  let v97 := v68 + hi (f65 37); let v113 := lo (f65 37) + v66
  let v114 := if (v113).ult (v66) then 1#32 else 0#32; let v115 := v114 + v97
  (v113, v115)

private theorem seg0_z13_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_z13 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 13)), s64Hi (z (f17 13))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x16 := P (f65 31); let x17 := P (f65 34); let x18 := P (f65 28); let x48 := P (f65 37)
  let x78 := (x16 + x17); let x88 := (x78 + x18); let x101 := (x48 + x88)
  let v35 := lo (f65 31) + lo (f65 34); let v36 := if (v35).ult (lo (f65 34)) then 1#32 else 0#32
  let v37 := ((hi (f65 31) + hi (f65 34)) + hi (f65 28)) + v36; let v66 := v35 + lo (f65 28)
  let v67 := if (v66).ult (v35) then 1#32 else 0#32; let v68 := v37 + v67
  let v97 := v68 + hi (f65 37); let v113 := lo (f65 37) + v66
  let v114 := if (v113).ult (v66) then 1#32 else 0#32; let v115 := v114 + v97
  have h_v35 := lo_add v35 x78 rfl rfl rfl rfl
  have h_v36 := sltu_hi v36 x78 x17 x16 rfl h_v35 rfl (show (x78 - x17) = x16 from bv_expr_eq (bvEnv
    [P (f65 31), P (f65 34)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v37 := hi_add_to v37 ((s64Hi x18 + s64Hi x78)) rfl rfl h_v36 (bv_expr_eq (bvEnv [s64Hi x16,
    s64Hi x17, s64Hi x18, s64Hi x78]) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.m (.m (.a 3) (.a 1)) (.a
    0))) (.p (.a 2) (.a 3)) rfl)
  have h_v66 := lo_add v66 x88 rfl h_v35 rfl rfl
  have h_v67 := sltu_hi v67 x88 x78 x18 rfl h_v66 h_v35 (show (x88 - x78) = x18 from bv_expr_eq
    (bvEnv [P (f65 28), P (f65 31), P (f65 34)]) (.m (.p (.p (.a 1) (.a 2)) (.a 0)) (.p (.a 1) (.a
    2))) (.a 0) rfl)
  have h_v68 := hi_add_to v68 (s64Hi x88) rfl h_v37 h_v67 (bv_expr_eq (bvEnv [s64Hi x18, s64Hi x78,
    s64Hi x88]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v97 := hi_add_to v97 ((s64Hi x48 + s64Hi x88)) rfl h_v68 rfl (bv_expr_eq (bvEnv [s64Hi x48,
    s64Hi x88]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v113 := lo_add v113 x101 rfl rfl h_v66 rfl
  have h_v114 := sltu_hi v114 x101 x88 x48 rfl h_v113 h_v66 (show (x101 - x88) = x48 from bv_expr_eq
    (bvEnv [P (f65 28), P (f65 31), P (f65 34), P (f65 37)]) (.m (.p (.a 3) (.p (.p (.a 1) (.a 2))
    (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0))) (.a 3) rfl)
  have h_v115 := hi_add_to v115 (s64Hi x101) rfl h_v114 h_v97 (bv_expr_eq (bvEnv [s64Hi x101, s64Hi
    x48, s64Hi x88]) (.p (.m (.m (.a 0) (.a 2)) (.a 1)) (.p (.a 1) (.a 2))) (.a 0) rfl)
  change (v113, v115) = _
  refine Prod.ext ?_ ?_
  · exact h_v113.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 28), P (f65 31), P (f65 34), P
      (f65 37)]) (.p (.a 3) (.p (.p (.a 1) (.a 2)) (.a 0))) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a
      3)) rfl))
  · exact h_v115.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 28), P (f65 31), P (f65 34), P
      (f65 37)]) (.p (.a 3) (.p (.p (.a 1) (.a 2)) (.a 0))) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a
      3)) rfl))

private noncomputable def seg0_s1 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v0 := lo (f65 5) + lo (f65 1); let v1 := if (v0).ult (lo (f65 5)) then 1#32 else 0#32
  let v2 := (hi (f65 1) + hi (f65 5)) + v1; let v75 := lo (f65 0) * 0x12547e1b#32
  let v76 := v75 &&& 0x1fffffff#32; let v77 := rvMulhu (v76) (0x009318d2#32); let v78 := v77 + v2
  let v116 := rvMulhu (v76) (0x1cf5d3ed#32); let v117 := v116 + hi (f65 0)
  let v123 := v76 * 0x1cf5d3ed#32; let v124 := v123 + lo (f65 0)
  let v125 := if (v124).ult (v123) then 1#32 else 0#32; let v126 := v117 + v125
  let v128 := v76 * 0x009318d2#32; let v129 := v0 + v128
  let v130 := if (v129).ult (v128) then 1#32 else 0#32; let v131 := v130 + v78
  let v188 := (v124).ushiftRight 29; let v189 := v126 <<< 3; let v190 := v188 ||| v189
  let v191 := (v126).ushiftRight 29; let v192 := v131 + v191; let v229 := v190 + v129
  let v230 := if (v229).ult (v129) then 1#32 else 0#32; let v231 := v192 + v230
  (v229, v231)

private theorem seg0_s1_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_s1 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1))), s64Hi (((montP0 z).1 + z (f17
        1) + mL64 (montP0 z).2 (f9 1)))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x0 := P (f65 5); let x9 := P (f65 1); let x10 := (x0 + x9); let x54 := P (f65 0)
  let x91 := mL64 (montP0 z).2 (f9 1); let x102 := mL64 (montP0 z).2 (f9 0)
  let x105 := (x102 + x54); let x106 := (x10 + x91); let x121 := (montP0 z).1
  let x130 := (x121 + x106)
  let v0 := lo (f65 5) + lo (f65 1); let v1 := if (v0).ult (lo (f65 5)) then 1#32 else 0#32
  let v2 := (hi (f65 1) + hi (f65 5)) + v1; let v75 := lo (f65 0) * 0x12547e1b#32
  let v76 := v75 &&& 0x1fffffff#32; let v77 := rvMulhu (v76) (0x009318d2#32); let v78 := v77 + v2
  let v116 := rvMulhu (v76) (0x1cf5d3ed#32); let v117 := v116 + hi (f65 0)
  let v123 := v76 * 0x1cf5d3ed#32; let v124 := v123 + lo (f65 0)
  let v125 := if (v124).ult (v123) then 1#32 else 0#32; let v126 := v117 + v125
  let v128 := v76 * 0x009318d2#32; let v129 := v0 + v128
  let v130 := if (v129).ult (v128) then 1#32 else 0#32; let v131 := v130 + v78
  let v188 := (v124).ushiftRight 29; let v189 := v126 <<< 3; let v190 := v188 ||| v189
  let v191 := (v126).ushiftRight 29; let v192 := v131 + v191; let v229 := v190 + v129
  let v230 := if (v229).ult (v129) then 1#32 else 0#32; let v231 := v192 + v230
  have h_v0 : v0 = s64Lo x10 := u64_add_lo_s x0 x9
  have h_v1 := sltu_hi v1 x10 x0 x9 rfl h_v0 rfl (show (x10 - x0) = x9 from bv_expr_eq (bvEnv [P
    (f65 1), P (f65 5)]) (.m (.p (.a 1) (.a 0)) (.a 1)) (.a 0) rfl)
  have h_v2 := hi_add_to v2 (s64Hi x10) rfl rfl h_v1 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x10, s64Hi
    x9]) (.p (.p (.a 2) (.a 0)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v75 : v75 = s64Lo (z (f17 0)) * SCALAR_LFACTOR := congrArg (· * SCALAR_LFACTOR) (rfl.trans
    (congrArg s64Lo (rfl)))
  have h_v76 : v76 = (montP0 z).2 := (congrArg (· &&& SCALAR_M29) h_v75).trans (montP0_snd_eq
    z).symm
  have h_v77 : v77 = s64Hi x91 := (congrArg2 rvMulhu h_v76 edL29_1_eq).trans (u64_mul_hi_s (montP0
    z).2 (edL29 (f9 1)))
  have h_v78 := hi_add_to v78 ((s64Hi x10 + s64Hi x91)) rfl h_v77 h_v2 (bv_expr_eq (bvEnv [s64Hi
    x10, s64Hi x91]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v116 : v116 = s64Hi x102 := (congrArg2 rvMulhu h_v76 edL29_0_eq).trans (u64_mul_hi_s
    (montP0 z).2 (edL29 (f9 0)))
  have h_v117 := hi_add v117 rfl h_v116 rfl
  have h_v123 : v123 = s64Lo x102 := (congrArg2 (· * ·) h_v76 edL29_0_eq).trans (u64_mul_lo_s
    (montP0 z).2 (edL29 (f9 0)))
  have h_v124 := lo_add v124 x105 rfl h_v123 rfl rfl
  have h_v125 := sltu_hi v125 x105 x102 x54 rfl h_v124 h_v123 (show (x105 - x102) = x54 from
    bv_expr_eq (bvEnv [P (f65 0), mL64 (montP0 z).2 (f9 0)]) (.m (.p (.a 1) (.a 0)) (.a 1)) (.a 0)
    rfl)
  have h_v126 := hi_add_to v126 (s64Hi x105) rfl h_v117 h_v125 (bv_expr_eq (bvEnv [s64Hi x102, s64Hi
    x105, s64Hi x54]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v128 : v128 = s64Lo x91 := (congrArg2 (· * ·) h_v76 edL29_1_eq).trans (u64_mul_lo_s (montP0
    z).2 (edL29 (f9 1)))
  have h_v129 := lo_add v129 x106 rfl h_v0 h_v128 rfl
  have h_v130 := sltu_hi v130 x106 x91 x10 rfl h_v129 h_v128 (show (x106 - x91) = x10 from
    bv_expr_eq (bvEnv [P (f65 1), P (f65 5), mL64 (montP0 z).2 (f9 1)]) (.m (.p (.p (.a 1) (.a 0))
    (.a 2)) (.a 2)) (.p (.a 1) (.a 0)) rfl)
  have h_v131 := hi_add_to v131 (s64Hi x106) rfl h_v130 h_v78 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi
    x106, s64Hi x91]) (.p (.m (.m (.a 1) (.a 2)) (.a 0)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  have h_v188 : v188 = (s64Lo x105).ushiftRight 29 := congrArg (·.ushiftRight 29) h_v124
  have h_v189 : v189 = s64Hi x105 <<< 3 := congrArg (fun x : BitVec 32 => x <<< 3) h_v126
  have h_v190 : v190 = s64Lo x121 := ((congrArg2 (· ||| ·) h_v188 h_v189).trans (u64_shr29_lo_lh
    x105)).trans (congrArg s64Lo (montP0_fst_p0 P))
  have h_v191 : v191 = s64Hi x121 := ((congrArg (·.ushiftRight 29) h_v126).trans (u64_shr29_hi
    x105)).trans (congrArg s64Hi (montP0_fst_p0 P))
  have h_v192 := hi_add v192 rfl h_v131 h_v191
  have h_v229 := lo_add v229 x130 rfl h_v190 h_v129 rfl
  have h_v230 := sltu_hi v230 x130 x106 x121 rfl h_v229 h_v129 (show (x130 - x106) = x121 from
    bv_expr_eq (bvEnv [P (f65 1), P (f65 5), (montP0 z).1, mL64 (montP0 z).2 (f9 1)]) (.m (.p (.a 2)
    (.p (.p (.a 1) (.a 0)) (.a 3))) (.p (.p (.a 1) (.a 0)) (.a 3))) (.a 2) rfl)
  have h_v231 := hi_add_to v231 (s64Hi x130) rfl h_v192 h_v230 (bv_expr_eq (bvEnv [s64Hi x106, s64Hi
    x121, s64Hi x130]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  change (v229, v231) = _
  refine Prod.ext ?_ ?_
  · exact h_v229.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 1), P (f65 5), (montP0 z).1, mL64
      (montP0 z).2 (f9 1)]) (.p (.a 2) (.p (.p (.a 1) (.a 0)) (.a 3))) (.p (.p (.a 2) (.p (.a 0) (.a
      1))) (.a 3)) rfl))
  · exact h_v231.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 1), P (f65 5), (montP0 z).1, mL64
      (montP0 z).2 (f9 1)]) (.p (.a 2) (.p (.p (.a 1) (.a 0)) (.a 3))) (.p (.p (.a 2) (.p (.a 0) (.a
      1))) (.a 3)) rfl))

private noncomputable def seg0_A2_0 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v3 := lo (f65 6) + lo (f65 2); let v4 := if (v3).ult (lo (f65 2)) then 1#32 else 0#32
  let v5 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + v4; let v46 := lo (f65 10) + v3
  let v47 := if (v46).ult (v3) then 1#32 else 0#32; let v48 := v5 + v47
  let v75 := lo (f65 0) * 0x12547e1b#32; let v76 := v75 &&& 0x1fffffff#32
  let v101 := rvMulhu (v76) (0x1de73596#32); let v102 := v101 + v48; let v133 := v76 * 0x1de73596#32
  let v134 := v46 + v133; let v135 := if (v134).ult (v133) then 1#32 else 0#32
  let v136 := v135 + v102
  (v134, v136)

private theorem seg0_A2_0_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_A2_0 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 2) + mL64 (montP0 z).2 (f9 2))), s64Hi ((z (f17 2) + mL64 (montP0 z).2 (f9
        2)))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x11 := P (f65 6); let x12 := P (f65 2); let x13 := P (f65 10); let x66 := (x11 + x12)
  let x82 := (x13 + x66); let x97 := mL64 (montP0 z).2 (f9 2); let x107 := (x82 + x97)
  let v3 := lo (f65 6) + lo (f65 2); let v4 := if (v3).ult (lo (f65 2)) then 1#32 else 0#32
  let v5 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + v4; let v46 := lo (f65 10) + v3
  let v47 := if (v46).ult (v3) then 1#32 else 0#32; let v48 := v5 + v47
  let v75 := lo (f65 0) * 0x12547e1b#32; let v76 := v75 &&& 0x1fffffff#32
  let v101 := rvMulhu (v76) (0x1de73596#32); let v102 := v101 + v48; let v133 := v76 * 0x1de73596#32
  let v134 := v46 + v133; let v135 := if (v134).ult (v133) then 1#32 else 0#32
  let v136 := v135 + v102
  have h_v3 := lo_add v3 x66 rfl rfl rfl rfl
  have h_v4 := sltu_hi v4 x66 x12 x11 rfl h_v3 rfl (show (x66 - x12) = x11 from bv_expr_eq (bvEnv [P
    (f65 2), P (f65 6)]) (.m (.p (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v5 := hi_add_to v5 ((s64Hi x13 + s64Hi x66)) rfl rfl h_v4 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x12, s64Hi x13, s64Hi x66]) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.m (.m (.a 3) (.a 1)) (.a
    0))) (.p (.a 2) (.a 3)) rfl)
  have h_v46 := lo_add v46 x82 rfl rfl h_v3 rfl
  have h_v47 := sltu_hi v47 x82 x66 x13 rfl h_v46 h_v3 (show (x82 - x66) = x13 from bv_expr_eq
    (bvEnv [P (f65 2), P (f65 6), P (f65 10)]) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 1) (.a
    0))) (.a 2) rfl)
  have h_v48 := hi_add_to v48 (s64Hi x82) rfl h_v5 h_v47 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x66,
    s64Hi x82]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v75 : v75 = s64Lo (z (f17 0)) * SCALAR_LFACTOR := congrArg (· * SCALAR_LFACTOR) (rfl.trans
    (congrArg s64Lo (rfl)))
  have h_v76 : v76 = (montP0 z).2 := (congrArg (· &&& SCALAR_M29) h_v75).trans (montP0_snd_eq
    z).symm
  have h_v101 : v101 = s64Hi x97 := (congrArg2 rvMulhu h_v76 edL29_2_eq).trans (u64_mul_hi_s (montP0
    z).2 (edL29 (f9 2)))
  have h_v102 := hi_add_to v102 ((s64Hi x82 + s64Hi x97)) rfl h_v101 h_v48 (bv_expr_eq (bvEnv [s64Hi
    x82, s64Hi x97]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v133 : v133 = s64Lo x97 := (congrArg2 (· * ·) h_v76 edL29_2_eq).trans (u64_mul_lo_s (montP0
    z).2 (edL29 (f9 2)))
  have h_v134 := lo_add v134 x107 rfl h_v46 h_v133 rfl
  have h_v135 := sltu_hi v135 x107 x97 x82 rfl h_v134 h_v133 (show (x107 - x97) = x82 from
    bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), mL64 (montP0 z).2 (f9 2)]) (.m (.p (.p (.a
    2) (.p (.a 1) (.a 0))) (.a 3)) (.a 3)) (.p (.a 2) (.p (.a 1) (.a 0))) rfl)
  have h_v136 := hi_add_to v136 (s64Hi x107) rfl h_v135 h_v102 (bv_expr_eq (bvEnv [s64Hi x107, s64Hi
    x82, s64Hi x97]) (.p (.m (.m (.a 0) (.a 2)) (.a 1)) (.p (.a 1) (.a 2))) (.a 0) rfl)
  change (v134, v136) = _
  refine Prod.ext ?_ ?_
  · exact h_v134.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), mL64
      (montP0 z).2 (f9 2)]) (.p (.p (.a 2) (.p (.a 1) (.a 0))) (.a 3)) (.p (.p (.p (.a 0) (.a 1))
      (.a 2)) (.a 3)) rfl))
  · exact h_v136.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), mL64
      (montP0 z).2 (f9 2)]) (.p (.p (.a 2) (.p (.a 1) (.a 0))) (.a 3)) (.p (.p (.p (.a 0) (.a 1))
      (.a 2)) (.a 3)) rfl))

private noncomputable def seg0_A3_0 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v6 := lo (f65 7) + lo (f65 11); let v7 := if (v6).ult (lo (f65 11)) then 1#32 else 0#32
  let v8 := (hi (f65 3) + (hi (f65 7) + hi (f65 11))) + v7; let v49 := lo (f65 3) + v6
  let v50 := if (v49).ult (v6) then 1#32 else 0#32; let v51 := v8 + v50
  let v75 := lo (f65 0) * 0x12547e1b#32; let v76 := v75 &&& 0x1fffffff#32
  let v88 := v51 + hi (f65 15); let v105 := lo (f65 15) + v49
  let v109 := if (v105).ult (v49) then 1#32 else 0#32; let v110 := v109 + v88
  let v137 := v76 * 0x1df3bd45#32; let v138 := v137 + v105
  let v140 := if (v138).ult (v105) then 1#32 else 0#32; let v141 := rvMulhu (v76) (0x1df3bd45#32)
  let v142 := v141 + v140; let v179 := v142 + v110
  (v138, v179)

private theorem seg0_A3_0_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_A3_0 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 3) + mL64 (montP0 z).2 (f9 3))), s64Hi ((z (f17 3) + mL64 (montP0 z).2 (f9
        3)))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x7 := P (f65 11); let x14 := P (f65 3); let x15 := P (f65 7); let x49 := P (f65 15)
  let x67 := (x15 + x7); let x83 := (x14 + x67); let x99 := (x49 + x83)
  let x108 := mL64 (montP0 z).2 (f9 3); let x109 := (x108 + x99)
  let v6 := lo (f65 7) + lo (f65 11); let v7 := if (v6).ult (lo (f65 11)) then 1#32 else 0#32
  let v8 := (hi (f65 3) + (hi (f65 7) + hi (f65 11))) + v7; let v49 := lo (f65 3) + v6
  let v50 := if (v49).ult (v6) then 1#32 else 0#32; let v51 := v8 + v50
  let v75 := lo (f65 0) * 0x12547e1b#32; let v76 := v75 &&& 0x1fffffff#32
  let v88 := v51 + hi (f65 15); let v105 := lo (f65 15) + v49
  let v109 := if (v105).ult (v49) then 1#32 else 0#32; let v110 := v109 + v88
  let v137 := v76 * 0x1df3bd45#32; let v138 := v137 + v105
  let v140 := if (v138).ult (v105) then 1#32 else 0#32; let v141 := rvMulhu (v76) (0x1df3bd45#32)
  let v142 := v141 + v140; let v179 := v142 + v110
  have h_v6 := lo_add v6 x67 rfl rfl rfl rfl
  have h_v7 := sltu_hi v7 x67 x7 x15 rfl h_v6 rfl (show (x67 - x7) = x15 from bv_expr_eq (bvEnv [P
    (f65 7), P (f65 11)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v8 := hi_add_to v8 ((s64Hi x14 + s64Hi x67)) rfl rfl h_v7 (bv_expr_eq (bvEnv [s64Hi x14,
    s64Hi x15, s64Hi x67, s64Hi x7]) (.p (.p (.a 0) (.p (.a 1) (.a 3))) (.m (.m (.a 2) (.a 3)) (.a
    1))) (.p (.a 0) (.a 2)) rfl)
  have h_v49 := lo_add v49 x83 rfl rfl h_v6 rfl
  have h_v50 := sltu_hi v50 x83 x67 x14 rfl h_v49 h_v6 (show (x83 - x67) = x14 from bv_expr_eq
    (bvEnv [P (f65 3), P (f65 7), P (f65 11)]) (.m (.p (.a 0) (.p (.a 1) (.a 2))) (.p (.a 1) (.a
    2))) (.a 0) rfl)
  have h_v51 := hi_add_to v51 (s64Hi x83) rfl h_v8 h_v50 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x67,
    s64Hi x83]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v75 : v75 = s64Lo (z (f17 0)) * SCALAR_LFACTOR := congrArg (· * SCALAR_LFACTOR) (rfl.trans
    (congrArg s64Lo (rfl)))
  have h_v76 : v76 = (montP0 z).2 := (congrArg (· &&& SCALAR_M29) h_v75).trans (montP0_snd_eq
    z).symm
  have h_v88 := hi_add_to v88 ((s64Hi x49 + s64Hi x83)) rfl h_v51 rfl (bv_expr_eq (bvEnv [s64Hi x49,
    s64Hi x83]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v105 := lo_add v105 x99 rfl rfl h_v49 rfl
  have h_v109 := sltu_hi v109 x99 x83 x49 rfl h_v105 h_v49 (show (x99 - x83) = x49 from bv_expr_eq
    (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15)]) (.m (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a
    2)))) (.p (.a 0) (.p (.a 1) (.a 2)))) (.a 3) rfl)
  have h_v110 := hi_add_to v110 (s64Hi x99) rfl h_v109 h_v88 (bv_expr_eq (bvEnv [s64Hi x49, s64Hi
    x83, s64Hi x99]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v137 : v137 = s64Lo x108 := (congrArg2 (· * ·) h_v76 edL29_3_eq).trans (u64_mul_lo_s
    (montP0 z).2 (edL29 (f9 3)))
  have h_v138 := lo_add v138 x109 rfl h_v137 h_v105 rfl
  have h_v140 := sltu_hi v140 x109 x99 x108 rfl h_v138 h_v105 (show (x109 - x99) = x108 from
    bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15), mL64 (montP0 z).2 (f9 3)]) (.m
    (.p (.a 4) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2))))) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a
    2))))) (.a 4) rfl)
  have h_v141 : v141 = s64Hi x108 := (congrArg2 rvMulhu h_v76 edL29_3_eq).trans (u64_mul_hi_s
    (montP0 z).2 (edL29 (f9 3)))
  have h_v142 := hi_add_to v142 ((s64Hi x109 - s64Hi x99)) rfl h_v141 h_v140 (bv_expr_eq (bvEnv
    [s64Hi x108, s64Hi x109, s64Hi x99]) (.p (.a 0) (.m (.m (.a 1) (.a 2)) (.a 0))) (.m (.a 1) (.a
    2)) rfl)
  have h_v179 := hi_add_to v179 (s64Hi x109) rfl h_v142 h_v110 (bv_expr_eq (bvEnv [s64Hi x109, s64Hi
    x99]) (.p (.m (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  change (v138, v179) = _
  refine Prod.ext ?_ ?_
  · exact h_v138.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65
      15), mL64 (montP0 z).2 (f9 3)]) (.p (.a 4) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2))))) (.p (.p
      (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) (.a 4)) rfl))
  · exact h_v179.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65
      15), mL64 (montP0 z).2 (f9 3)]) (.p (.a 4) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2))))) (.p (.p
      (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) (.a 4)) rfl))

private noncomputable def seg0_A4_0 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v9 := lo (f65 12) + lo (f65 8); let v10 := if (v9).ult (lo (f65 8)) then 1#32 else 0#32
  let v11 := ((hi (f65 8) + hi (f65 12)) + hi (f65 16)) + v10; let v52 := lo (f65 16) + v9
  let v53 := if (v52).ult (v9) then 1#32 else 0#32; let v54 := v11 + v53
  let v75 := lo (f65 0) * 0x12547e1b#32; let v76 := v75 &&& 0x1fffffff#32
  let v89 := v54 + hi (f65 4); let v90 := v52 + lo (f65 4)
  let v91 := if (v90).ult (v52) then 1#32 else 0#32; let v92 := hi (f65 20) + v91
  let v111 := v92 + v89; let v151 := lo (f65 20) + v90
  let v158 := if (v151).ult (v90) then 1#32 else 0#32; let v159 := v111 + v158
  let v162 := v76 * 0x0000014d#32; let v163 := rvMulhu (v76) (0x0000014d#32)
  let v164 := v151 + v162; let v166 := if (v164).ult (v151) then 1#32 else 0#32
  let v167 := v163 + v166; let v198 := v159 + v167
  (v164, v198)

private theorem seg0_A4_0_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_A4_0 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4))), s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9
        4)))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x25 := P (f65 8); let x26 := P (f65 12); let x27 := P (f65 16); let x50 := P (f65 20)
  let x64 := P (f65 4); let x68 := (x26 + x25); let x84 := (x27 + x68); let x95 := (x84 + x64)
  let x112 := (x50 + x95); let x116 := mL64 (montP0 z).2 (f9 4); let x117 := (x112 + x116)
  let v9 := lo (f65 12) + lo (f65 8); let v10 := if (v9).ult (lo (f65 8)) then 1#32 else 0#32
  let v11 := ((hi (f65 8) + hi (f65 12)) + hi (f65 16)) + v10; let v52 := lo (f65 16) + v9
  let v53 := if (v52).ult (v9) then 1#32 else 0#32; let v54 := v11 + v53
  let v75 := lo (f65 0) * 0x12547e1b#32; let v76 := v75 &&& 0x1fffffff#32
  let v89 := v54 + hi (f65 4); let v90 := v52 + lo (f65 4)
  let v91 := if (v90).ult (v52) then 1#32 else 0#32; let v92 := hi (f65 20) + v91
  let v111 := v92 + v89; let v151 := lo (f65 20) + v90
  let v158 := if (v151).ult (v90) then 1#32 else 0#32; let v159 := v111 + v158
  let v162 := v76 * 0x0000014d#32; let v163 := rvMulhu (v76) (0x0000014d#32)
  let v164 := v151 + v162; let v166 := if (v164).ult (v151) then 1#32 else 0#32
  let v167 := v163 + v166; let v198 := v159 + v167
  have h_v9 := lo_add v9 x68 rfl rfl rfl rfl
  have h_v10 := sltu_hi v10 x68 x25 x26 rfl h_v9 rfl (show (x68 - x25) = x26 from bv_expr_eq (bvEnv
    [P (f65 8), P (f65 12)]) (.m (.p (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v11 := hi_add_to v11 ((s64Hi x27 + s64Hi x68)) rfl rfl h_v10 (bv_expr_eq (bvEnv [s64Hi x25,
    s64Hi x26, s64Hi x27, s64Hi x68]) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.m (.m (.a 3) (.a 0)) (.a
    1))) (.p (.a 2) (.a 3)) rfl)
  have h_v52 := lo_add v52 x84 rfl rfl h_v9 rfl
  have h_v53 := sltu_hi v53 x84 x68 x27 rfl h_v52 h_v9 (show (x84 - x68) = x27 from bv_expr_eq
    (bvEnv [P (f65 8), P (f65 12), P (f65 16)]) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 1) (.a
    0))) (.a 2) rfl)
  have h_v54 := hi_add_to v54 (s64Hi x84) rfl h_v11 h_v53 (bv_expr_eq (bvEnv [s64Hi x27, s64Hi x68,
    s64Hi x84]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v75 : v75 = s64Lo (z (f17 0)) * SCALAR_LFACTOR := congrArg (· * SCALAR_LFACTOR) (rfl.trans
    (congrArg s64Lo (rfl)))
  have h_v76 : v76 = (montP0 z).2 := (congrArg (· &&& SCALAR_M29) h_v75).trans (montP0_snd_eq
    z).symm
  have h_v89 := hi_add_to v89 ((s64Hi x64 + s64Hi x84)) rfl h_v54 rfl (bv_expr_eq (bvEnv [s64Hi x64,
    s64Hi x84]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v90 := lo_add v90 x95 rfl h_v52 rfl rfl
  have h_v91 := sltu_hi v91 x95 x84 x64 rfl h_v90 h_v52 (show (x95 - x84) = x64 from bv_expr_eq
    (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65 16)]) (.m (.p (.p (.a 3) (.p (.a 2) (.a 1)))
    (.a 0)) (.p (.a 3) (.p (.a 2) (.a 1)))) (.a 0) rfl)
  have h_v92 := hi_add_to v92 ((((s64Hi x50 + s64Hi x95) - s64Hi x64) - s64Hi x84)) rfl rfl h_v91
    (bv_expr_eq (bvEnv [s64Hi x50, s64Hi x64, s64Hi x84, s64Hi x95]) (.p (.a 0) (.m (.m (.a 3) (.a
    2)) (.a 1))) (.m (.m (.p (.a 0) (.a 3)) (.a 1)) (.a 2)) rfl)
  have h_v111 := hi_add_to v111 ((s64Hi x50 + s64Hi x95)) rfl h_v92 h_v89 (bv_expr_eq (bvEnv [s64Hi
    x50, s64Hi x64, s64Hi x84, s64Hi x95]) (.p (.m (.m (.p (.a 0) (.a 3)) (.a 1)) (.a 2)) (.p (.a 1)
    (.a 2))) (.p (.a 0) (.a 3)) rfl)
  have h_v151 := lo_add v151 x112 rfl rfl h_v90 rfl
  have h_v158 := sltu_hi v158 x112 x95 x50 rfl h_v151 h_v90 (show (x112 - x95) = x50 from bv_expr_eq
    (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65 16), P (f65 20)]) (.m (.p (.a 4) (.p (.p (.a 3)
    (.p (.a 2) (.a 1))) (.a 0))) (.p (.p (.a 3) (.p (.a 2) (.a 1))) (.a 0))) (.a 4) rfl)
  have h_v159 := hi_add_to v159 (s64Hi x112) rfl h_v111 h_v158 (bv_expr_eq (bvEnv [s64Hi x112, s64Hi
    x50, s64Hi x95]) (.p (.p (.a 1) (.a 2)) (.m (.m (.a 0) (.a 2)) (.a 1))) (.a 0) rfl)
  have h_v162 : v162 = s64Lo x116 := (congrArg2 (· * ·) h_v76 edL29_4_eq).trans (u64_mul_lo_s
    (montP0 z).2 (edL29 (f9 4)))
  have h_v163 : v163 = s64Hi x116 := (congrArg2 rvMulhu h_v76 edL29_4_eq).trans (u64_mul_hi_s
    (montP0 z).2 (edL29 (f9 4)))
  have h_v164 := lo_add v164 x117 rfl h_v151 h_v162 rfl
  have h_v166 := sltu_hi v166 x117 x112 x116 rfl h_v164 h_v151 (show (x117 - x112) = x116 from
    bv_expr_eq (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65 16), P (f65 20), mL64 (montP0 z).2
    (f9 4)]) (.m (.p (.p (.a 4) (.p (.p (.a 3) (.p (.a 2) (.a 1))) (.a 0))) (.a 5)) (.p (.a 4) (.p
    (.p (.a 3) (.p (.a 2) (.a 1))) (.a 0)))) (.a 5) rfl)
  have h_v167 := hi_add_to v167 ((s64Hi x117 - s64Hi x112)) rfl h_v163 h_v166 (bv_expr_eq (bvEnv
    [s64Hi x112, s64Hi x116, s64Hi x117]) (.p (.a 1) (.m (.m (.a 2) (.a 0)) (.a 1))) (.m (.a 2) (.a
    0)) rfl)
  have h_v198 := hi_add_to v198 (s64Hi x117) rfl h_v159 h_v167 (bv_expr_eq (bvEnv [s64Hi x112, s64Hi
    x117]) (.p (.a 0) (.m (.a 1) (.a 0))) (.a 1) rfl)
  change (v164, v198) = _
  refine Prod.ext ?_ ?_
  · exact h_v164.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65
      16), P (f65 20), mL64 (montP0 z).2 (f9 4)]) (.p (.p (.a 4) (.p (.p (.a 3) (.p (.a 2) (.a 1)))
      (.a 0))) (.a 5)) (.p (.p (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl))
  · exact h_v198.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65
      16), P (f65 20), mL64 (montP0 z).2 (f9 4)]) (.p (.p (.a 4) (.p (.p (.a 3) (.p (.a 2) (.a 1)))
      (.a 0))) (.a 5)) (.p (.p (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) (.a 4)) (.a 5)) rfl))

private noncomputable def seg0_k9 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v9 := lo (f65 12) + lo (f65 8); let v10 := if (v9).ult (lo (f65 8)) then 1#32 else 0#32
  let v11 := ((hi (f65 8) + hi (f65 12)) + hi (f65 16)) + v10; let v52 := lo (f65 16) + v9
  let v53 := if (v52).ult (v9) then 1#32 else 0#32; let v54 := v11 + v53
  let v82 := lo (f65 45) + lo (f65 61); let v83 := if (v82).ult (lo (f65 61)) then 1#32 else 0#32
  let v84 := (hi (f65 61) + hi (f65 45)) + v83; let v89 := v54 + hi (f65 4)
  let v90 := v52 + lo (f65 4); let v91 := if (v90).ult (v52) then 1#32 else 0#32
  let v92 := hi (f65 20) + v91; let v111 := v92 + v89; let v151 := lo (f65 20) + v90
  let v152 := if (v82).ult (v151) then 1#32 else 0#32; let v153 := v84 - v152
  let v158 := if (v151).ult (v90) then 1#32 else 0#32; let v159 := v111 + v158
  let v165 := v82 - v151; let v199 := v153 - v159
  (v165, v199)

private theorem seg0_k9_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_k9 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((P (f65 45) + P (f65 61) - z (f17 4))), s64Hi ((P (f65 45) + P (f65 61) - z (f17 4))))
        := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x25 := P (f65 8); let x26 := P (f65 12); let x27 := P (f65 16); let x31 := P (f65 61)
  let x32 := P (f65 45); let x50 := P (f65 20); let x64 := P (f65 4); let x68 := (x26 + x25)
  let x84 := (x27 + x68); let x93 := (x32 + x31); let x95 := (x84 + x64); let x112 := (x50 + x95)
  let x113 := (x93 - x112)
  let v9 := lo (f65 12) + lo (f65 8); let v10 := if (v9).ult (lo (f65 8)) then 1#32 else 0#32
  let v11 := ((hi (f65 8) + hi (f65 12)) + hi (f65 16)) + v10; let v52 := lo (f65 16) + v9
  let v53 := if (v52).ult (v9) then 1#32 else 0#32; let v54 := v11 + v53
  let v82 := lo (f65 45) + lo (f65 61); let v83 := if (v82).ult (lo (f65 61)) then 1#32 else 0#32
  let v84 := (hi (f65 61) + hi (f65 45)) + v83; let v89 := v54 + hi (f65 4)
  let v90 := v52 + lo (f65 4); let v91 := if (v90).ult (v52) then 1#32 else 0#32
  let v92 := hi (f65 20) + v91; let v111 := v92 + v89; let v151 := lo (f65 20) + v90
  let v152 := if (v82).ult (v151) then 1#32 else 0#32; let v153 := v84 - v152
  let v158 := if (v151).ult (v90) then 1#32 else 0#32; let v159 := v111 + v158
  let v165 := v82 - v151; let v199 := v153 - v159
  have h_v9 := lo_add v9 x68 rfl rfl rfl rfl
  have h_v10 := sltu_hi v10 x68 x25 x26 rfl h_v9 rfl (show (x68 - x25) = x26 from bv_expr_eq (bvEnv
    [P (f65 8), P (f65 12)]) (.m (.p (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v11 := hi_add_to v11 ((s64Hi x27 + s64Hi x68)) rfl rfl h_v10 (bv_expr_eq (bvEnv [s64Hi x25,
    s64Hi x26, s64Hi x27, s64Hi x68]) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.m (.m (.a 3) (.a 0)) (.a
    1))) (.p (.a 2) (.a 3)) rfl)
  have h_v52 := lo_add v52 x84 rfl rfl h_v9 rfl
  have h_v53 := sltu_hi v53 x84 x68 x27 rfl h_v52 h_v9 (show (x84 - x68) = x27 from bv_expr_eq
    (bvEnv [P (f65 8), P (f65 12), P (f65 16)]) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 1) (.a
    0))) (.a 2) rfl)
  have h_v54 := hi_add_to v54 (s64Hi x84) rfl h_v11 h_v53 (bv_expr_eq (bvEnv [s64Hi x27, s64Hi x68,
    s64Hi x84]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v82 := lo_add v82 x93 rfl rfl rfl rfl
  have h_v83 := sltu_hi v83 x93 x31 x32 rfl h_v82 rfl (show (x93 - x31) = x32 from bv_expr_eq (bvEnv
    [P (f65 45), P (f65 61)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v84 := hi_add_to v84 (s64Hi x93) rfl rfl h_v83 (bv_expr_eq (bvEnv [s64Hi x31, s64Hi x32,
    s64Hi x93]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v89 := hi_add_to v89 ((s64Hi x64 + s64Hi x84)) rfl h_v54 rfl (bv_expr_eq (bvEnv [s64Hi x64,
    s64Hi x84]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v90 := lo_add v90 x95 rfl h_v52 rfl rfl
  have h_v91 := sltu_hi v91 x95 x84 x64 rfl h_v90 h_v52 (show (x95 - x84) = x64 from bv_expr_eq
    (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65 16)]) (.m (.p (.p (.a 3) (.p (.a 2) (.a 1)))
    (.a 0)) (.p (.a 3) (.p (.a 2) (.a 1)))) (.a 0) rfl)
  have h_v92 := hi_add_to v92 ((((s64Hi x50 + s64Hi x95) - s64Hi x64) - s64Hi x84)) rfl rfl h_v91
    (bv_expr_eq (bvEnv [s64Hi x50, s64Hi x64, s64Hi x84, s64Hi x95]) (.p (.a 0) (.m (.m (.a 3) (.a
    2)) (.a 1))) (.m (.m (.p (.a 0) (.a 3)) (.a 1)) (.a 2)) rfl)
  have h_v111 := hi_add_to v111 ((s64Hi x50 + s64Hi x95)) rfl h_v92 h_v89 (bv_expr_eq (bvEnv [s64Hi
    x50, s64Hi x64, s64Hi x84, s64Hi x95]) (.p (.m (.m (.p (.a 0) (.a 3)) (.a 1)) (.a 2)) (.p (.a 1)
    (.a 2))) (.p (.a 0) (.a 3)) rfl)
  have h_v151 := lo_add v151 x112 rfl rfl h_v90 rfl
  have h_v152 := sltu_hi v152 x93 x112 x113 rfl h_v82 h_v151 rfl
  have h_v153 := hi_sub_to v153 ((s64Hi x112 + s64Hi x113)) rfl h_v84 h_v152 (bv_expr_eq (bvEnv
    [s64Hi x112, s64Hi x113, s64Hi x93]) (.m (.a 2) (.m (.m (.a 2) (.a 0)) (.a 1))) (.p (.a 0) (.a
    1)) rfl)
  have h_v158 := sltu_hi v158 x112 x95 x50 rfl h_v151 h_v90 (show (x112 - x95) = x50 from bv_expr_eq
    (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65 16), P (f65 20)]) (.m (.p (.a 4) (.p (.p (.a 3)
    (.p (.a 2) (.a 1))) (.a 0))) (.p (.p (.a 3) (.p (.a 2) (.a 1))) (.a 0))) (.a 4) rfl)
  have h_v159 := hi_add_to v159 (s64Hi x112) rfl h_v111 h_v158 (bv_expr_eq (bvEnv [s64Hi x112, s64Hi
    x50, s64Hi x95]) (.p (.p (.a 1) (.a 2)) (.m (.m (.a 0) (.a 2)) (.a 1))) (.a 0) rfl)
  have h_v165 := lo_sub v165 x113 rfl h_v82 h_v151 (show (x93 - x112) = x113 from rfl)
  have h_v199 := hi_sub_to v199 (s64Hi x113) rfl h_v153 h_v159 (bv_expr_eq (bvEnv [s64Hi x112, s64Hi
    x113]) (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  change (v165, v199) = _
  refine Prod.ext ?_ ?_
  · exact h_v165.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65
      16), P (f65 20), P (f65 45), P (f65 61)]) (.m (.p (.a 5) (.a 6)) (.p (.a 4) (.p (.p (.a 3) (.p
      (.a 2) (.a 1))) (.a 0)))) (.m (.p (.a 5) (.a 6)) (.p (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a
      3)) (.a 4))) rfl))
  · exact h_v199.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 4), P (f65 8), P (f65 12), P (f65
      16), P (f65 20), P (f65 45), P (f65 61)]) (.m (.p (.a 5) (.a 6)) (.p (.a 4) (.p (.p (.a 3) (.p
      (.a 2) (.a 1))) (.a 0)))) (.m (.p (.a 5) (.a 6)) (.p (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a
      3)) (.a 4))) rfl))

private noncomputable def seg0_z5 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v12 := lo (f65 13) + lo (f65 17); let v13 := if (v12).ult (lo (f65 17)) then 1#32 else 0#32
  let v14 := (hi (f65 9) + (hi (f65 17) + hi (f65 13))) + v13; let v55 := lo (f65 9) + v12
  let v56 := if (v55).ult (v12) then 1#32 else 0#32; let v57 := v56 + v14
  let v58 := lo (f65 21) + v55; let v59 := if (v58).ult (v55) then 1#32 else 0#32
  let v60 := if (v58).ult (lo (f65 25)) then 1#32 else 0#32; let v61 := v58 - lo (f65 25)
  let v93 := v57 + hi (f65 21); let v94 := v59 - hi (f65 25); let v112 := v94 + v93
  let v118 := if (v61).ult (lo (f65 0)) then 1#32 else 0#32; let v119 := hi (f65 0) + v118
  let v122 := v61 - lo (f65 0); let v160 := v112 - v60; let v161 := v119 - hi (f65 41)
  let v200 := v160 - v161; let v206 := lo (f65 41) + v122
  let v207 := if (v206).ult (v122) then 1#32 else 0#32; let v208 := v200 + v207
  (v206, v208)

private theorem seg0_z5_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_z5 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 5)), s64Hi (z (f17 5))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x4 := P (f65 9); let x5 := P (f65 17); let x6 := P (f65 13); let x43 := P (f65 21)
  let x45 := P (f65 25); let x54 := P (f65 0); let x58 := P (f65 41); let x69 := (x6 + x5)
  let x85 := (x4 + x69); let x86 := (x43 + x85); let x87 := (x86 - x45); let x103 := (x87 - x54)
  let x124 := (x58 + x103)
  let v12 := lo (f65 13) + lo (f65 17); let v13 := if (v12).ult (lo (f65 17)) then 1#32 else 0#32
  let v14 := (hi (f65 9) + (hi (f65 17) + hi (f65 13))) + v13; let v55 := lo (f65 9) + v12
  let v56 := if (v55).ult (v12) then 1#32 else 0#32; let v57 := v56 + v14
  let v58 := lo (f65 21) + v55; let v59 := if (v58).ult (v55) then 1#32 else 0#32
  let v60 := if (v58).ult (lo (f65 25)) then 1#32 else 0#32; let v61 := v58 - lo (f65 25)
  let v93 := v57 + hi (f65 21); let v94 := v59 - hi (f65 25); let v112 := v94 + v93
  let v118 := if (v61).ult (lo (f65 0)) then 1#32 else 0#32; let v119 := hi (f65 0) + v118
  let v122 := v61 - lo (f65 0); let v160 := v112 - v60; let v161 := v119 - hi (f65 41)
  let v200 := v160 - v161; let v206 := lo (f65 41) + v122
  let v207 := if (v206).ult (v122) then 1#32 else 0#32; let v208 := v200 + v207
  have h_v12 := lo_add v12 x69 rfl rfl rfl rfl
  have h_v13 := sltu_hi v13 x69 x5 x6 rfl h_v12 rfl (show (x69 - x5) = x6 from bv_expr_eq (bvEnv [P
    (f65 13), P (f65 17)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v14 := hi_add_to v14 ((s64Hi x4 + s64Hi x69)) rfl rfl h_v13 (bv_expr_eq (bvEnv [s64Hi x4,
    s64Hi x5, s64Hi x6, s64Hi x69]) (.p (.p (.a 0) (.p (.a 1) (.a 2))) (.m (.m (.a 3) (.a 1)) (.a
    2))) (.p (.a 0) (.a 3)) rfl)
  have h_v55 := lo_add v55 x85 rfl rfl h_v12 rfl
  have h_v56 := sltu_hi v56 x85 x69 x4 rfl h_v55 h_v12 (show (x85 - x69) = x4 from bv_expr_eq (bvEnv
    [P (f65 9), P (f65 13), P (f65 17)]) (.m (.p (.a 0) (.p (.a 1) (.a 2))) (.p (.a 1) (.a 2))) (.a
    0) rfl)
  have h_v57 := hi_add_to v57 (s64Hi x85) rfl h_v56 h_v14 (bv_expr_eq (bvEnv [s64Hi x4, s64Hi x69,
    s64Hi x85]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v58 := lo_add v58 x86 rfl rfl h_v55 rfl
  have h_v59 := sltu_hi v59 x86 x85 x43 rfl h_v58 h_v55 (show (x86 - x85) = x43 from bv_expr_eq
    (bvEnv [P (f65 9), P (f65 13), P (f65 17), P (f65 21)]) (.m (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a
    2)))) (.p (.a 0) (.p (.a 1) (.a 2)))) (.a 3) rfl)
  have h_v60 := sltu_hi v60 x86 x45 x87 rfl h_v58 rfl rfl
  have h_v61 := lo_sub v61 x87 rfl h_v58 rfl (show (x86 - x45) = x87 from rfl)
  have h_v93 := hi_add_to v93 ((s64Hi x43 + s64Hi x85)) rfl h_v57 rfl (bv_expr_eq (bvEnv [s64Hi x43,
    s64Hi x85]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v94 := hi_sub_to v94 ((((s64Hi x86 - s64Hi x43) - s64Hi x45) - s64Hi x85)) rfl h_v59 rfl
    (bv_expr_eq (bvEnv [s64Hi x43, s64Hi x45, s64Hi x85, s64Hi x86]) (.m (.m (.m (.a 3) (.a 2)) (.a
    0)) (.a 1)) (.m (.m (.m (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl)
  have h_v112 := hi_add_to v112 ((s64Hi x86 - s64Hi x45)) rfl h_v94 h_v93 (bv_expr_eq (bvEnv [s64Hi
    x43, s64Hi x45, s64Hi x85, s64Hi x86]) (.p (.m (.m (.m (.a 3) (.a 0)) (.a 1)) (.a 2)) (.p (.a 0)
    (.a 2))) (.m (.a 3) (.a 1)) rfl)
  have h_v118 := sltu_hi v118 x87 x54 x103 rfl h_v61 rfl rfl
  have h_v119 := hi_add_to v119 ((s64Hi x87 - s64Hi x103)) rfl rfl h_v118 (bv_expr_eq (bvEnv [s64Hi
    x103, s64Hi x54, s64Hi x87]) (.p (.a 1) (.m (.m (.a 2) (.a 1)) (.a 0))) (.m (.a 2) (.a 0)) rfl)
  have h_v122 := lo_sub v122 x103 rfl h_v61 rfl (show (x87 - x54) = x103 from rfl)
  have h_v160 := hi_sub_to v160 (s64Hi x87) rfl h_v112 h_v60 (bv_expr_eq (bvEnv [s64Hi x45, s64Hi
    x86, s64Hi x87]) (.m (.m (.a 1) (.a 0)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 2) rfl)
  have h_v161 := hi_sub v161 rfl h_v119 rfl
  have h_v200 := hi_sub_to v200 ((s64Hi x103 + s64Hi x58)) rfl h_v160 h_v161 (bv_expr_eq (bvEnv
    [s64Hi x103, s64Hi x58, s64Hi x87]) (.m (.a 2) (.m (.m (.a 2) (.a 0)) (.a 1))) (.p (.a 0) (.a
    1)) rfl)
  have h_v206 := lo_add v206 x124 rfl rfl h_v122 rfl
  have h_v207 := sltu_hi v207 x124 x103 x58 rfl h_v206 h_v122 (show (x124 - x103) = x58 from
    bv_expr_eq (bvEnv [P (f65 0), P (f65 9), P (f65 13), P (f65 17), P (f65 21), P (f65 25), P (f65
    41)]) (.m (.p (.a 6) (.m (.m (.p (.a 4) (.p (.a 1) (.p (.a 2) (.a 3)))) (.a 5)) (.a 0))) (.m (.m
    (.p (.a 4) (.p (.a 1) (.p (.a 2) (.a 3)))) (.a 5)) (.a 0))) (.a 6) rfl)
  have h_v208 := hi_add_to v208 (s64Hi x124) rfl h_v200 h_v207 (bv_expr_eq (bvEnv [s64Hi x103, s64Hi
    x124, s64Hi x58]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  change (v206, v208) = _
  refine Prod.ext ?_ ?_
  · exact h_v206.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 0), P (f65 9), P (f65 13), P (f65
      17), P (f65 21), P (f65 25), P (f65 41)]) (.p (.a 6) (.m (.m (.p (.a 4) (.p (.a 1) (.p (.a 2)
      (.a 3)))) (.a 5)) (.a 0))) (.p (.p (.p (.p (.a 1) (.a 2)) (.a 3)) (.a 4)) (.m (.m (.a 6) (.a
      0)) (.a 5))) rfl))
  · exact h_v208.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 0), P (f65 9), P (f65 13), P (f65
      17), P (f65 21), P (f65 25), P (f65 41)]) (.p (.a 6) (.m (.m (.p (.a 4) (.p (.a 1) (.p (.a 2)
      (.a 3)))) (.a 5)) (.a 0))) (.p (.p (.p (.p (.a 1) (.a 2)) (.a 3)) (.a 4)) (.m (.m (.a 6) (.a
      0)) (.a 5))) rfl))

private noncomputable def seg0_z6 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v0 := lo (f65 5) + lo (f65 1); let v1 := if (v0).ult (lo (f65 5)) then 1#32 else 0#32
  let v2 := (hi (f65 1) + hi (f65 5)) + v1; let v15 := lo (f65 26) + lo (f65 29)
  let v16 := if (v15).ult (lo (f65 29)) then 1#32 else 0#32
  let v17 := (hi (f65 26) + hi (f65 29)) + v16; let v18 := lo (f65 18) + lo (f65 14)
  let v19 := if (v18).ult (lo (f65 14)) then 1#32 else 0#32
  let v20 := ((hi (f65 14) + hi (f65 18)) + hi (f65 22)) + v19; let v21 := lo (f65 22) + v18
  let v22 := if (v21).ult (v18) then 1#32 else 0#32
  let v23 := if (v21).ult (v15) then 1#32 else 0#32; let v24 := v21 - v15
  let v44 := if (lo (f65 42)).ult (v0) then 1#32 else 0#32; let v45 := hi (f65 42) - v44
  let v62 := v20 + v22; let v63 := v17 + v23; let v79 := v45 - v2; let v95 := v62 - v63
  let v100 := hi (f65 46) + v79; let v127 := lo (f65 42) - v0; let v143 := lo (f65 46) + v127
  let v144 := if (v143).ult (v127) then 1#32 else 0#32; let v145 := v100 + v144
  let v170 := v143 + v24; let v171 := if (v170).ult (v143) then 1#32 else 0#32
  let v172 := v171 + v95; let v173 := v172 + v145
  (v170, v173)

private theorem seg0_z6_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_z6 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 6)), s64Hi (z (f17 6))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x0 := P (f65 5); let x8 := P (f65 14); let x9 := P (f65 1); let x10 := (x0 + x9)
  let x22 := P (f65 18); let x23 := P (f65 22); let x28 := P (f65 42); let x39 := P (f65 29)
  let x40 := P (f65 26); let x42 := P (f65 46); let x70 := (x40 + x39); let x71 := (x22 + x8)
  let x72 := (x23 + x71); let x73 := (x72 - x70); let x81 := (x28 - x10); let x110 := (x42 + x81)
  let x118 := (x110 + x73)
  let v0 := lo (f65 5) + lo (f65 1); let v1 := if (v0).ult (lo (f65 5)) then 1#32 else 0#32
  let v2 := (hi (f65 1) + hi (f65 5)) + v1; let v15 := lo (f65 26) + lo (f65 29)
  let v16 := if (v15).ult (lo (f65 29)) then 1#32 else 0#32
  let v17 := (hi (f65 26) + hi (f65 29)) + v16; let v18 := lo (f65 18) + lo (f65 14)
  let v19 := if (v18).ult (lo (f65 14)) then 1#32 else 0#32
  let v20 := ((hi (f65 14) + hi (f65 18)) + hi (f65 22)) + v19; let v21 := lo (f65 22) + v18
  let v22 := if (v21).ult (v18) then 1#32 else 0#32
  let v23 := if (v21).ult (v15) then 1#32 else 0#32; let v24 := v21 - v15
  let v44 := if (lo (f65 42)).ult (v0) then 1#32 else 0#32; let v45 := hi (f65 42) - v44
  let v62 := v20 + v22; let v63 := v17 + v23; let v79 := v45 - v2; let v95 := v62 - v63
  let v100 := hi (f65 46) + v79; let v127 := lo (f65 42) - v0; let v143 := lo (f65 46) + v127
  let v144 := if (v143).ult (v127) then 1#32 else 0#32; let v145 := v100 + v144
  let v170 := v143 + v24; let v171 := if (v170).ult (v143) then 1#32 else 0#32
  let v172 := v171 + v95; let v173 := v172 + v145
  have h_v0 : v0 = s64Lo x10 := u64_add_lo_s x0 x9
  have h_v1 := sltu_hi v1 x10 x0 x9 rfl h_v0 rfl (show (x10 - x0) = x9 from bv_expr_eq (bvEnv [P
    (f65 1), P (f65 5)]) (.m (.p (.a 1) (.a 0)) (.a 1)) (.a 0) rfl)
  have h_v2 := hi_add_to v2 (s64Hi x10) rfl rfl h_v1 (bv_expr_eq (bvEnv [s64Hi x0, s64Hi x10, s64Hi
    x9]) (.p (.p (.a 2) (.a 0)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  have h_v15 := lo_add v15 x70 rfl rfl rfl rfl
  have h_v16 := sltu_hi v16 x70 x39 x40 rfl h_v15 rfl (show (x70 - x39) = x40 from bv_expr_eq (bvEnv
    [P (f65 26), P (f65 29)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v17 := hi_add_to v17 (s64Hi x70) rfl rfl h_v16 (bv_expr_eq (bvEnv [s64Hi x39, s64Hi x40,
    s64Hi x70]) (.p (.p (.a 1) (.a 0)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v18 := lo_add v18 x71 rfl rfl rfl rfl
  have h_v19 := sltu_hi v19 x71 x8 x22 rfl h_v18 rfl (show (x71 - x8) = x22 from bv_expr_eq (bvEnv
    [P (f65 14), P (f65 18)]) (.m (.p (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v20 := hi_add_to v20 ((s64Hi x23 + s64Hi x71)) rfl rfl h_v19 (bv_expr_eq (bvEnv [s64Hi x22,
    s64Hi x23, s64Hi x71, s64Hi x8]) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.m (.m (.a 2) (.a 3)) (.a
    0))) (.p (.a 1) (.a 2)) rfl)
  have h_v21 := lo_add v21 x72 rfl rfl h_v18 rfl
  have h_v22 := sltu_hi v22 x72 x71 x23 rfl h_v21 h_v18 (show (x72 - x71) = x23 from bv_expr_eq
    (bvEnv [P (f65 14), P (f65 18), P (f65 22)]) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 1) (.a
    0))) (.a 2) rfl)
  have h_v23 := sltu_hi v23 x72 x70 x73 rfl h_v21 h_v15 rfl
  have h_v24 := lo_sub v24 x73 rfl h_v21 h_v15 (show (x72 - x70) = x73 from rfl)
  have h_v44 := sltu_hi v44 x28 x10 x81 rfl rfl h_v0 rfl
  have h_v45 := hi_sub_to v45 ((s64Hi x10 + s64Hi x81)) rfl rfl h_v44 (bv_expr_eq (bvEnv [s64Hi x10,
    s64Hi x28, s64Hi x81]) (.m (.a 1) (.m (.m (.a 1) (.a 0)) (.a 2))) (.p (.a 0) (.a 2)) rfl)
  have h_v62 := hi_add_to v62 (s64Hi x72) rfl h_v20 h_v22 (bv_expr_eq (bvEnv [s64Hi x23, s64Hi x71,
    s64Hi x72]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v63 := hi_add_to v63 ((s64Hi x72 - s64Hi x73)) rfl h_v17 h_v23 (bv_expr_eq (bvEnv [s64Hi
    x70, s64Hi x72, s64Hi x73]) (.p (.a 0) (.m (.m (.a 1) (.a 0)) (.a 2))) (.m (.a 1) (.a 2)) rfl)
  have h_v79 := hi_sub_to v79 (s64Hi x81) rfl h_v45 h_v2 (bv_expr_eq (bvEnv [s64Hi x10, s64Hi x81])
    (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v95 := hi_sub_to v95 (s64Hi x73) rfl h_v62 h_v63 (bv_expr_eq (bvEnv [s64Hi x72, s64Hi x73])
    (.m (.a 0) (.m (.a 0) (.a 1))) (.a 1) rfl)
  have h_v100 := hi_add v100 rfl rfl h_v79
  have h_v127 := lo_sub v127 x81 rfl rfl h_v0 (show (x28 - x10) = x81 from rfl)
  have h_v143 := lo_add v143 x110 rfl rfl h_v127 rfl
  have h_v144 := sltu_hi v144 x110 x81 x42 rfl h_v143 h_v127 (show (x110 - x81) = x42 from
    bv_expr_eq (bvEnv [P (f65 1), P (f65 5), P (f65 42), P (f65 46)]) (.m (.p (.a 3) (.m (.a 2) (.p
    (.a 1) (.a 0)))) (.m (.a 2) (.p (.a 1) (.a 0)))) (.a 3) rfl)
  have h_v145 := hi_add_to v145 (s64Hi x110) rfl h_v100 h_v144 (bv_expr_eq (bvEnv [s64Hi x110, s64Hi
    x42, s64Hi x81]) (.p (.p (.a 1) (.a 2)) (.m (.m (.a 0) (.a 2)) (.a 1))) (.a 0) rfl)
  have h_v170 := lo_add v170 x118 rfl h_v143 h_v24 rfl
  have h_v171 := sltu_hi v171 x118 x110 x73 rfl h_v170 h_v143 (show (x118 - x110) = x73 from
    bv_expr_eq (bvEnv [P (f65 1), P (f65 5), P (f65 14), P (f65 18), P (f65 22), P (f65 26), P (f65
    29), P (f65 42), P (f65 46)]) (.m (.p (.p (.a 8) (.m (.a 7) (.p (.a 1) (.a 0)))) (.m (.p (.a 4)
    (.p (.a 3) (.a 2))) (.p (.a 5) (.a 6)))) (.p (.a 8) (.m (.a 7) (.p (.a 1) (.a 0))))) (.m (.p (.a
    4) (.p (.a 3) (.a 2))) (.p (.a 5) (.a 6))) rfl)
  have h_v172 := hi_add_to v172 ((s64Hi x118 - s64Hi x110)) rfl h_v171 h_v95 (bv_expr_eq (bvEnv
    [s64Hi x110, s64Hi x118, s64Hi x73]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.a 2)) (.m (.a 1) (.a
    0)) rfl)
  have h_v173 := hi_add_to v173 (s64Hi x118) rfl h_v172 h_v145 (bv_expr_eq (bvEnv [s64Hi x110, s64Hi
    x118]) (.p (.m (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  change (v170, v173) = _
  refine Prod.ext ?_ ?_
  · exact h_v170.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 1), P (f65 5), P (f65 14), P (f65
      18), P (f65 22), P (f65 26), P (f65 29), P (f65 42), P (f65 46)]) (.p (.p (.a 8) (.m (.a 7)
      (.p (.a 1) (.a 0)))) (.m (.p (.a 4) (.p (.a 3) (.a 2))) (.p (.a 5) (.a 6)))) (.p (.p (.p (.a
      2) (.a 3)) (.a 4)) (.m (.m (.p (.a 7) (.a 8)) (.p (.a 0) (.a 1))) (.p (.a 5) (.a 6)))) rfl))
  · exact h_v173.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 1), P (f65 5), P (f65 14), P (f65
      18), P (f65 22), P (f65 26), P (f65 29), P (f65 42), P (f65 46)]) (.p (.p (.a 8) (.m (.a 7)
      (.p (.a 1) (.a 0)))) (.m (.p (.a 4) (.p (.a 3) (.a 2))) (.p (.a 5) (.a 6)))) (.p (.p (.p (.a
      2) (.a 3)) (.a 4)) (.m (.m (.p (.a 7) (.a 8)) (.p (.a 0) (.a 1))) (.p (.a 5) (.a 6)))) rfl))

private noncomputable def seg0_z7 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v3 := lo (f65 6) + lo (f65 2); let v4 := if (v3).ult (lo (f65 2)) then 1#32 else 0#32
  let v5 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + v4; let v25 := lo (f65 30) + lo (f65 27)
  let v26 := if (v25).ult (lo (f65 27)) then 1#32 else 0#32
  let v27 := (hi (f65 33) + (hi (f65 30) + hi (f65 27))) + v26; let v28 := lo (f65 19) + lo (f65 23)
  let v29 := if (v28).ult (lo (f65 23)) then 1#32 else 0#32
  let v30 := (hi (f65 19) + hi (f65 23)) + v29; let v31 := lo (f65 33) + v25
  let v32 := if (v31).ult (v25) then 1#32 else 0#32
  let v33 := if (v28).ult (v31) then 1#32 else 0#32; let v34 := v28 - v31
  let v46 := lo (f65 10) + v3; let v47 := if (v46).ult (v3) then 1#32 else 0#32; let v48 := v5 + v47
  let v64 := v27 + v32; let v65 := v30 - v33
  let v80 := if (lo (f65 47)).ult (v46) then 1#32 else 0#32; let v81 := hi (f65 47) - v80
  let v96 := v65 - v64; let v103 := v81 - v48; let v132 := lo (f65 47) - v46
  let v146 := v103 + hi (f65 43); let v147 := lo (f65 43) + v132
  let v148 := if (v147).ult (v132) then 1#32 else 0#32; let v149 := v148 + hi (f65 51)
  let v174 := v146 + v149; let v175 := lo (f65 51) + v147
  let v177 := if (v175).ult (v147) then 1#32 else 0#32; let v178 := v96 + v177
  let v193 := v174 + v178; let v210 := v34 + v175
  let v211 := if (v210).ult (v175) then 1#32 else 0#32; let v212 := v211 + v193
  (v210, v212)

private theorem seg0_z7_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_z7 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 7)), s64Hi (z (f17 7))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x11 := P (f65 6); let x12 := P (f65 2); let x13 := P (f65 10); let x19 := P (f65 33)
  let x20 := P (f65 30); let x21 := P (f65 27); let x24 := P (f65 23); let x35 := P (f65 19)
  let x36 := P (f65 47); let x47 := P (f65 51); let x51 := P (f65 43); let x66 := (x11 + x12)
  let x74 := (x20 + x21); let x75 := (x35 + x24); let x76 := (x19 + x74); let x77 := (x75 - x76)
  let x82 := (x13 + x66); let x92 := (x36 - x82); let x111 := (x51 + x92); let x119 := (x47 + x111)
  let x125 := (x77 + x119)
  let v3 := lo (f65 6) + lo (f65 2); let v4 := if (v3).ult (lo (f65 2)) then 1#32 else 0#32
  let v5 := ((hi (f65 6) + hi (f65 2)) + hi (f65 10)) + v4; let v25 := lo (f65 30) + lo (f65 27)
  let v26 := if (v25).ult (lo (f65 27)) then 1#32 else 0#32
  let v27 := (hi (f65 33) + (hi (f65 30) + hi (f65 27))) + v26; let v28 := lo (f65 19) + lo (f65 23)
  let v29 := if (v28).ult (lo (f65 23)) then 1#32 else 0#32
  let v30 := (hi (f65 19) + hi (f65 23)) + v29; let v31 := lo (f65 33) + v25
  let v32 := if (v31).ult (v25) then 1#32 else 0#32
  let v33 := if (v28).ult (v31) then 1#32 else 0#32; let v34 := v28 - v31
  let v46 := lo (f65 10) + v3; let v47 := if (v46).ult (v3) then 1#32 else 0#32; let v48 := v5 + v47
  let v64 := v27 + v32; let v65 := v30 - v33
  let v80 := if (lo (f65 47)).ult (v46) then 1#32 else 0#32; let v81 := hi (f65 47) - v80
  let v96 := v65 - v64; let v103 := v81 - v48; let v132 := lo (f65 47) - v46
  let v146 := v103 + hi (f65 43); let v147 := lo (f65 43) + v132
  let v148 := if (v147).ult (v132) then 1#32 else 0#32; let v149 := v148 + hi (f65 51)
  let v174 := v146 + v149; let v175 := lo (f65 51) + v147
  let v177 := if (v175).ult (v147) then 1#32 else 0#32; let v178 := v96 + v177
  let v193 := v174 + v178; let v210 := v34 + v175
  let v211 := if (v210).ult (v175) then 1#32 else 0#32; let v212 := v211 + v193
  have h_v3 := lo_add v3 x66 rfl rfl rfl rfl
  have h_v4 := sltu_hi v4 x66 x12 x11 rfl h_v3 rfl (show (x66 - x12) = x11 from bv_expr_eq (bvEnv [P
    (f65 2), P (f65 6)]) (.m (.p (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v5 := hi_add_to v5 ((s64Hi x13 + s64Hi x66)) rfl rfl h_v4 (bv_expr_eq (bvEnv [s64Hi x11,
    s64Hi x12, s64Hi x13, s64Hi x66]) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.m (.m (.a 3) (.a 1)) (.a
    0))) (.p (.a 2) (.a 3)) rfl)
  have h_v25 := lo_add v25 x74 rfl rfl rfl rfl
  have h_v26 := sltu_hi v26 x74 x21 x20 rfl h_v25 rfl (show (x74 - x21) = x20 from bv_expr_eq (bvEnv
    [P (f65 27), P (f65 30)]) (.m (.p (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v27 := hi_add_to v27 ((s64Hi x19 + s64Hi x74)) rfl rfl h_v26 (bv_expr_eq (bvEnv [s64Hi x19,
    s64Hi x20, s64Hi x21, s64Hi x74]) (.p (.p (.a 0) (.p (.a 1) (.a 2))) (.m (.m (.a 3) (.a 2)) (.a
    1))) (.p (.a 0) (.a 3)) rfl)
  have h_v28 := lo_add v28 x75 rfl rfl rfl rfl
  have h_v29 := sltu_hi v29 x75 x24 x35 rfl h_v28 rfl (show (x75 - x24) = x35 from bv_expr_eq (bvEnv
    [P (f65 19), P (f65 23)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v30 := hi_add_to v30 (s64Hi x75) rfl rfl h_v29 (bv_expr_eq (bvEnv [s64Hi x24, s64Hi x35,
    s64Hi x75]) (.p (.p (.a 1) (.a 0)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v31 := lo_add v31 x76 rfl rfl h_v25 rfl
  have h_v32 := sltu_hi v32 x76 x74 x19 rfl h_v31 h_v25 (show (x76 - x74) = x19 from bv_expr_eq
    (bvEnv [P (f65 27), P (f65 30), P (f65 33)]) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 1) (.a
    0))) (.a 2) rfl)
  have h_v33 := sltu_hi v33 x75 x76 x77 rfl h_v28 h_v31 rfl
  have h_v34 := lo_sub v34 x77 rfl h_v28 h_v31 (show (x75 - x76) = x77 from rfl)
  have h_v46 := lo_add v46 x82 rfl rfl h_v3 rfl
  have h_v47 := sltu_hi v47 x82 x66 x13 rfl h_v46 h_v3 (show (x82 - x66) = x13 from bv_expr_eq
    (bvEnv [P (f65 2), P (f65 6), P (f65 10)]) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 1) (.a
    0))) (.a 2) rfl)
  have h_v48 := hi_add_to v48 (s64Hi x82) rfl h_v5 h_v47 (bv_expr_eq (bvEnv [s64Hi x13, s64Hi x66,
    s64Hi x82]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v64 := hi_add_to v64 (s64Hi x76) rfl h_v27 h_v32 (bv_expr_eq (bvEnv [s64Hi x19, s64Hi x74,
    s64Hi x76]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v65 := hi_sub_to v65 ((s64Hi x76 + s64Hi x77)) rfl h_v30 h_v33 (bv_expr_eq (bvEnv [s64Hi
    x75, s64Hi x76, s64Hi x77]) (.m (.a 0) (.m (.m (.a 0) (.a 1)) (.a 2))) (.p (.a 1) (.a 2)) rfl)
  have h_v80 := sltu_hi v80 x36 x82 x92 rfl rfl h_v46 rfl
  have h_v81 := hi_sub_to v81 ((s64Hi x82 + s64Hi x92)) rfl rfl h_v80 (bv_expr_eq (bvEnv [s64Hi x36,
    s64Hi x82, s64Hi x92]) (.m (.a 0) (.m (.m (.a 0) (.a 1)) (.a 2))) (.p (.a 1) (.a 2)) rfl)
  have h_v96 := hi_sub_to v96 (s64Hi x77) rfl h_v65 h_v64 (bv_expr_eq (bvEnv [s64Hi x76, s64Hi x77])
    (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v103 := hi_sub_to v103 (s64Hi x92) rfl h_v81 h_v48 (bv_expr_eq (bvEnv [s64Hi x82, s64Hi
    x92]) (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v132 := lo_sub v132 x92 rfl rfl h_v46 (show (x36 - x82) = x92 from rfl)
  have h_v146 := hi_add_to v146 ((s64Hi x51 + s64Hi x92)) rfl h_v103 rfl (bv_expr_eq (bvEnv [s64Hi
    x51, s64Hi x92]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v147 := lo_add v147 x111 rfl rfl h_v132 rfl
  have h_v148 := sltu_hi v148 x111 x92 x51 rfl h_v147 h_v132 (show (x111 - x92) = x51 from
    bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), P (f65 43), P (f65 47)]) (.m (.p (.a 3) (.m
    (.a 4) (.p (.a 2) (.p (.a 1) (.a 0))))) (.m (.a 4) (.p (.a 2) (.p (.a 1) (.a 0))))) (.a 3) rfl)
  have h_v149 := hi_add_to v149 ((((s64Hi x111 + s64Hi x47) - s64Hi x51) - s64Hi x92)) rfl h_v148
    rfl (bv_expr_eq (bvEnv [s64Hi x111, s64Hi x47, s64Hi x51, s64Hi x92]) (.p (.m (.m (.a 0) (.a 3))
    (.a 2)) (.a 1)) (.m (.m (.p (.a 0) (.a 1)) (.a 2)) (.a 3)) rfl)
  have h_v174 := hi_add_to v174 ((s64Hi x111 + s64Hi x47)) rfl h_v146 h_v149 (bv_expr_eq (bvEnv
    [s64Hi x111, s64Hi x47, s64Hi x51, s64Hi x92]) (.p (.p (.a 2) (.a 3)) (.m (.m (.p (.a 0) (.a 1))
    (.a 2)) (.a 3))) (.p (.a 0) (.a 1)) rfl)
  have h_v175 := lo_add v175 x119 rfl rfl h_v147 rfl
  have h_v177 := sltu_hi v177 x119 x111 x47 rfl h_v175 h_v147 (show (x119 - x111) = x47 from
    bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), P (f65 43), P (f65 47), P (f65 51)]) (.m
    (.p (.a 5) (.p (.a 3) (.m (.a 4) (.p (.a 2) (.p (.a 1) (.a 0)))))) (.p (.a 3) (.m (.a 4) (.p (.a
    2) (.p (.a 1) (.a 0)))))) (.a 5) rfl)
  have h_v178 := hi_add_to v178 ((((s64Hi x119 + s64Hi x77) - s64Hi x111) - s64Hi x47)) rfl h_v96
    h_v177 (bv_expr_eq (bvEnv [s64Hi x111, s64Hi x119, s64Hi x47, s64Hi x77]) (.p (.a 3) (.m (.m (.a
    1) (.a 0)) (.a 2))) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v193 := hi_add_to v193 ((s64Hi x119 + s64Hi x77)) rfl h_v174 h_v178 (bv_expr_eq (bvEnv
    [s64Hi x111, s64Hi x119, s64Hi x47, s64Hi x77]) (.p (.p (.a 0) (.a 2)) (.m (.m (.p (.a 1) (.a
    3)) (.a 0)) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v210 := lo_add v210 x125 rfl h_v34 h_v175 rfl
  have h_v211 := sltu_hi v211 x125 x119 x77 rfl h_v210 h_v175 (show (x125 - x119) = x77 from
    bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), P (f65 19), P (f65 23), P (f65 27), P (f65
    30), P (f65 33), P (f65 43), P (f65 47), P (f65 51)]) (.m (.p (.m (.p (.a 3) (.a 4)) (.p (.a 7)
    (.p (.a 6) (.a 5)))) (.p (.a 10) (.p (.a 8) (.m (.a 9) (.p (.a 2) (.p (.a 1) (.a 0))))))) (.p
    (.a 10) (.p (.a 8) (.m (.a 9) (.p (.a 2) (.p (.a 1) (.a 0))))))) (.m (.p (.a 3) (.a 4)) (.p (.a
    7) (.p (.a 6) (.a 5)))) rfl)
  have h_v212 := hi_add_to v212 (s64Hi x125) rfl h_v211 h_v193 (bv_expr_eq (bvEnv [s64Hi x119, s64Hi
    x125, s64Hi x77]) (.p (.m (.m (.a 1) (.a 0)) (.a 2)) (.p (.a 0) (.a 2))) (.a 1) rfl)
  change (v210, v212) = _
  refine Prod.ext ?_ ?_
  · exact h_v210.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), P (f65
      19), P (f65 23), P (f65 27), P (f65 30), P (f65 33), P (f65 43), P (f65 47), P (f65 51)]) (.p
      (.m (.p (.a 3) (.a 4)) (.p (.a 7) (.p (.a 6) (.a 5)))) (.p (.a 10) (.p (.a 8) (.m (.a 9) (.p
      (.a 2) (.p (.a 1) (.a 0))))))) (.p (.p (.a 3) (.a 4)) (.m (.m (.p (.p (.a 8) (.a 9)) (.a 10))
      (.p (.p (.a 0) (.a 1)) (.a 2))) (.p (.p (.a 5) (.a 6)) (.a 7)))) rfl))
  · exact h_v212.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 2), P (f65 6), P (f65 10), P (f65
      19), P (f65 23), P (f65 27), P (f65 30), P (f65 33), P (f65 43), P (f65 47), P (f65 51)]) (.p
      (.m (.p (.a 3) (.a 4)) (.p (.a 7) (.p (.a 6) (.a 5)))) (.p (.a 10) (.p (.a 8) (.m (.a 9) (.p
      (.a 2) (.p (.a 1) (.a 0))))))) (.p (.p (.a 3) (.a 4)) (.m (.m (.p (.p (.a 8) (.a 9)) (.a 10))
      (.p (.p (.a 0) (.a 1)) (.a 2))) (.p (.p (.a 5) (.a 6)) (.a 7)))) rfl))

private noncomputable def seg0_z12 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v25 := lo (f65 30) + lo (f65 27); let v26 := if (v25).ult (lo (f65 27)) then 1#32 else 0#32
  let v27 := (hi (f65 33) + (hi (f65 30) + hi (f65 27))) + v26; let v28 := lo (f65 19) + lo (f65 23)
  let v29 := if (v28).ult (lo (f65 23)) then 1#32 else 0#32
  let v30 := (hi (f65 19) + hi (f65 23)) + v29; let v31 := lo (f65 33) + v25
  let v32 := if (v31).ult (v25) then 1#32 else 0#32
  let v33 := if (v28).ult (v31) then 1#32 else 0#32; let v34 := v28 - v31; let v64 := v27 + v32
  let v65 := v30 - v33; let v72 := lo (f65 60) + lo (f65 64)
  let v73 := if (v72).ult (lo (f65 60)) then 1#32 else 0#32
  let v74 := (hi (f65 64) + hi (f65 60)) + v73; let v96 := v65 - v64
  let v98 := if (v72).ult (v34) then 1#32 else 0#32; let v99 := v74 - v98; let v176 := v99 - v96
  let v209 := v72 - v34
  (v209, v176)

private theorem seg0_z12_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_z12 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 12)), s64Hi (z (f17 12))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x19 := P (f65 33); let x20 := P (f65 30); let x21 := P (f65 27); let x24 := P (f65 23)
  let x33 := P (f65 64); let x34 := P (f65 60); let x35 := P (f65 19); let x74 := (x20 + x21)
  let x75 := (x35 + x24); let x76 := (x19 + x74); let x77 := (x75 - x76); let x90 := (x34 + x33)
  let x96 := (x90 - x77)
  let v25 := lo (f65 30) + lo (f65 27); let v26 := if (v25).ult (lo (f65 27)) then 1#32 else 0#32
  let v27 := (hi (f65 33) + (hi (f65 30) + hi (f65 27))) + v26; let v28 := lo (f65 19) + lo (f65 23)
  let v29 := if (v28).ult (lo (f65 23)) then 1#32 else 0#32
  let v30 := (hi (f65 19) + hi (f65 23)) + v29; let v31 := lo (f65 33) + v25
  let v32 := if (v31).ult (v25) then 1#32 else 0#32
  let v33 := if (v28).ult (v31) then 1#32 else 0#32; let v34 := v28 - v31; let v64 := v27 + v32
  let v65 := v30 - v33; let v72 := lo (f65 60) + lo (f65 64)
  let v73 := if (v72).ult (lo (f65 60)) then 1#32 else 0#32
  let v74 := (hi (f65 64) + hi (f65 60)) + v73; let v96 := v65 - v64
  let v98 := if (v72).ult (v34) then 1#32 else 0#32; let v99 := v74 - v98; let v176 := v99 - v96
  let v209 := v72 - v34
  have h_v25 := lo_add v25 x74 rfl rfl rfl rfl
  have h_v26 := sltu_hi v26 x74 x21 x20 rfl h_v25 rfl (show (x74 - x21) = x20 from bv_expr_eq (bvEnv
    [P (f65 27), P (f65 30)]) (.m (.p (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v27 := hi_add_to v27 ((s64Hi x19 + s64Hi x74)) rfl rfl h_v26 (bv_expr_eq (bvEnv [s64Hi x19,
    s64Hi x20, s64Hi x21, s64Hi x74]) (.p (.p (.a 0) (.p (.a 1) (.a 2))) (.m (.m (.a 3) (.a 2)) (.a
    1))) (.p (.a 0) (.a 3)) rfl)
  have h_v28 := lo_add v28 x75 rfl rfl rfl rfl
  have h_v29 := sltu_hi v29 x75 x24 x35 rfl h_v28 rfl (show (x75 - x24) = x35 from bv_expr_eq (bvEnv
    [P (f65 19), P (f65 23)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v30 := hi_add_to v30 (s64Hi x75) rfl rfl h_v29 (bv_expr_eq (bvEnv [s64Hi x24, s64Hi x35,
    s64Hi x75]) (.p (.p (.a 1) (.a 0)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v31 := lo_add v31 x76 rfl rfl h_v25 rfl
  have h_v32 := sltu_hi v32 x76 x74 x19 rfl h_v31 h_v25 (show (x76 - x74) = x19 from bv_expr_eq
    (bvEnv [P (f65 27), P (f65 30), P (f65 33)]) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 1) (.a
    0))) (.a 2) rfl)
  have h_v33 := sltu_hi v33 x75 x76 x77 rfl h_v28 h_v31 rfl
  have h_v34 := lo_sub v34 x77 rfl h_v28 h_v31 (show (x75 - x76) = x77 from rfl)
  have h_v64 := hi_add_to v64 (s64Hi x76) rfl h_v27 h_v32 (bv_expr_eq (bvEnv [s64Hi x19, s64Hi x74,
    s64Hi x76]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v65 := hi_sub_to v65 ((s64Hi x76 + s64Hi x77)) rfl h_v30 h_v33 (bv_expr_eq (bvEnv [s64Hi
    x75, s64Hi x76, s64Hi x77]) (.m (.a 0) (.m (.m (.a 0) (.a 1)) (.a 2))) (.p (.a 1) (.a 2)) rfl)
  have h_v72 := lo_add v72 x90 rfl rfl rfl rfl
  have h_v73 := sltu_hi v73 x90 x34 x33 rfl h_v72 rfl (show (x90 - x34) = x33 from bv_expr_eq (bvEnv
    [P (f65 60), P (f65 64)]) (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v74 := hi_add_to v74 (s64Hi x90) rfl rfl h_v73 (bv_expr_eq (bvEnv [s64Hi x33, s64Hi x34,
    s64Hi x90]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v96 := hi_sub_to v96 (s64Hi x77) rfl h_v65 h_v64 (bv_expr_eq (bvEnv [s64Hi x76, s64Hi x77])
    (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v98 := sltu_hi v98 x90 x77 x96 rfl h_v72 h_v34 rfl
  have h_v99 := hi_sub_to v99 ((s64Hi x77 + s64Hi x96)) rfl h_v74 h_v98 (bv_expr_eq (bvEnv [s64Hi
    x77, s64Hi x90, s64Hi x96]) (.m (.a 1) (.m (.m (.a 1) (.a 0)) (.a 2))) (.p (.a 0) (.a 2)) rfl)
  have h_v176 := hi_sub_to v176 (s64Hi x96) rfl h_v99 h_v96 (bv_expr_eq (bvEnv [s64Hi x77, s64Hi
    x96]) (.m (.p (.a 0) (.a 1)) (.a 0)) (.a 1) rfl)
  have h_v209 := lo_sub v209 x96 rfl h_v72 h_v34 (show (x90 - x77) = x96 from rfl)
  change (v209, v176) = _
  refine Prod.ext ?_ ?_
  · exact h_v209.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 19), P (f65 23), P (f65 27), P
      (f65 30), P (f65 33), P (f65 60), P (f65 64)]) (.m (.p (.a 5) (.a 6)) (.m (.p (.a 0) (.a 1))
      (.p (.a 4) (.p (.a 3) (.a 2))))) (.p (.p (.p (.a 2) (.a 3)) (.a 4)) (.m (.p (.a 5) (.a 6)) (.p
      (.a 0) (.a 1)))) rfl))
  · exact h_v176.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 19), P (f65 23), P (f65 27), P
      (f65 30), P (f65 33), P (f65 60), P (f65 64)]) (.m (.p (.a 5) (.a 6)) (.m (.p (.a 0) (.a 1))
      (.p (.a 4) (.p (.a 3) (.a 2))))) (.p (.p (.p (.a 2) (.a 3)) (.a 4)) (.m (.p (.a 5) (.a 6)) (.p
      (.a 0) (.a 1)))) rfl))

private noncomputable def seg0_z11 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v15 := lo (f65 26) + lo (f65 29); let v16 := if (v15).ult (lo (f65 29)) then 1#32 else 0#32
  let v17 := (hi (f65 26) + hi (f65 29)) + v16; let v18 := lo (f65 18) + lo (f65 14)
  let v19 := if (v18).ult (lo (f65 14)) then 1#32 else 0#32
  let v20 := ((hi (f65 14) + hi (f65 18)) + hi (f65 22)) + v19; let v21 := lo (f65 22) + v18
  let v22 := if (v21).ult (v18) then 1#32 else 0#32
  let v23 := if (v21).ult (v15) then 1#32 else 0#32; let v24 := v21 - v15; let v62 := v20 + v22
  let v63 := v17 + v23; let v85 := lo (f65 55) + lo (f65 63)
  let v86 := if (v85).ult (lo (f65 63)) then 1#32 else 0#32
  let v87 := (hi (f65 63) + hi (f65 55)) + v86; let v95 := v62 - v63; let v155 := lo (f65 40) + v24
  let v156 := if (v85).ult (v155) then 1#32 else 0#32; let v157 := v87 - v156
  let v168 := v85 - v155; let v169 := if (v155).ult (v24) then 1#32 else 0#32
  let v185 := hi (f65 40) + v95; let v186 := v185 + v169; let v187 := v157 + hi (f65 59)
  let v205 := v187 - v186; let v221 := lo (f65 59) + v168
  let v222 := if (v221).ult (v168) then 1#32 else 0#32; let v223 := v205 + v222
  (v221, v223)

private theorem seg0_z11_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_z11 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo (z (f17 11)), s64Hi (z (f17 11))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x8 := P (f65 14); let x22 := P (f65 18); let x23 := P (f65 22); let x29 := P (f65 63)
  let x30 := P (f65 55); let x39 := P (f65 29); let x40 := P (f65 26); let x46 := P (f65 59)
  let x65 := P (f65 40); let x70 := (x40 + x39); let x71 := (x22 + x8); let x72 := (x23 + x71)
  let x73 := (x72 - x70); let x94 := (x30 + x29); let x114 := (x65 + x73); let x115 := (x94 - x114)
  let x128 := (x46 + x115)
  let v15 := lo (f65 26) + lo (f65 29); let v16 := if (v15).ult (lo (f65 29)) then 1#32 else 0#32
  let v17 := (hi (f65 26) + hi (f65 29)) + v16; let v18 := lo (f65 18) + lo (f65 14)
  let v19 := if (v18).ult (lo (f65 14)) then 1#32 else 0#32
  let v20 := ((hi (f65 14) + hi (f65 18)) + hi (f65 22)) + v19; let v21 := lo (f65 22) + v18
  let v22 := if (v21).ult (v18) then 1#32 else 0#32
  let v23 := if (v21).ult (v15) then 1#32 else 0#32; let v24 := v21 - v15; let v62 := v20 + v22
  let v63 := v17 + v23; let v85 := lo (f65 55) + lo (f65 63)
  let v86 := if (v85).ult (lo (f65 63)) then 1#32 else 0#32
  let v87 := (hi (f65 63) + hi (f65 55)) + v86; let v95 := v62 - v63; let v155 := lo (f65 40) + v24
  let v156 := if (v85).ult (v155) then 1#32 else 0#32; let v157 := v87 - v156
  let v168 := v85 - v155; let v169 := if (v155).ult (v24) then 1#32 else 0#32
  let v185 := hi (f65 40) + v95; let v186 := v185 + v169; let v187 := v157 + hi (f65 59)
  let v205 := v187 - v186; let v221 := lo (f65 59) + v168
  let v222 := if (v221).ult (v168) then 1#32 else 0#32; let v223 := v205 + v222
  have h_v15 := lo_add v15 x70 rfl rfl rfl rfl
  have h_v16 := sltu_hi v16 x70 x39 x40 rfl h_v15 rfl (show (x70 - x39) = x40 from bv_expr_eq (bvEnv
    [P (f65 26), P (f65 29)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v17 := hi_add_to v17 (s64Hi x70) rfl rfl h_v16 (bv_expr_eq (bvEnv [s64Hi x39, s64Hi x40,
    s64Hi x70]) (.p (.p (.a 1) (.a 0)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v18 := lo_add v18 x71 rfl rfl rfl rfl
  have h_v19 := sltu_hi v19 x71 x8 x22 rfl h_v18 rfl (show (x71 - x8) = x22 from bv_expr_eq (bvEnv
    [P (f65 14), P (f65 18)]) (.m (.p (.a 1) (.a 0)) (.a 0)) (.a 1) rfl)
  have h_v20 := hi_add_to v20 ((s64Hi x23 + s64Hi x71)) rfl rfl h_v19 (bv_expr_eq (bvEnv [s64Hi x22,
    s64Hi x23, s64Hi x71, s64Hi x8]) (.p (.p (.p (.a 3) (.a 0)) (.a 1)) (.m (.m (.a 2) (.a 3)) (.a
    0))) (.p (.a 1) (.a 2)) rfl)
  have h_v21 := lo_add v21 x72 rfl rfl h_v18 rfl
  have h_v22 := sltu_hi v22 x72 x71 x23 rfl h_v21 h_v18 (show (x72 - x71) = x23 from bv_expr_eq
    (bvEnv [P (f65 14), P (f65 18), P (f65 22)]) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 1) (.a
    0))) (.a 2) rfl)
  have h_v23 := sltu_hi v23 x72 x70 x73 rfl h_v21 h_v15 rfl
  have h_v24 := lo_sub v24 x73 rfl h_v21 h_v15 (show (x72 - x70) = x73 from rfl)
  have h_v62 := hi_add_to v62 (s64Hi x72) rfl h_v20 h_v22 (bv_expr_eq (bvEnv [s64Hi x23, s64Hi x71,
    s64Hi x72]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v63 := hi_add_to v63 ((s64Hi x72 - s64Hi x73)) rfl h_v17 h_v23 (bv_expr_eq (bvEnv [s64Hi
    x70, s64Hi x72, s64Hi x73]) (.p (.a 0) (.m (.m (.a 1) (.a 0)) (.a 2))) (.m (.a 1) (.a 2)) rfl)
  have h_v85 := lo_add v85 x94 rfl rfl rfl rfl
  have h_v86 := sltu_hi v86 x94 x29 x30 rfl h_v85 rfl (show (x94 - x29) = x30 from bv_expr_eq (bvEnv
    [P (f65 55), P (f65 63)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v87 := hi_add_to v87 (s64Hi x94) rfl rfl h_v86 (bv_expr_eq (bvEnv [s64Hi x29, s64Hi x30,
    s64Hi x94]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v95 := hi_sub_to v95 (s64Hi x73) rfl h_v62 h_v63 (bv_expr_eq (bvEnv [s64Hi x72, s64Hi x73])
    (.m (.a 0) (.m (.a 0) (.a 1))) (.a 1) rfl)
  have h_v155 := lo_add v155 x114 rfl rfl h_v24 rfl
  have h_v156 := sltu_hi v156 x94 x114 x115 rfl h_v85 h_v155 rfl
  have h_v157 := hi_sub_to v157 ((s64Hi x114 + s64Hi x115)) rfl h_v87 h_v156 (bv_expr_eq (bvEnv
    [s64Hi x114, s64Hi x115, s64Hi x94]) (.m (.a 2) (.m (.m (.a 2) (.a 0)) (.a 1))) (.p (.a 0) (.a
    1)) rfl)
  have h_v168 := lo_sub v168 x115 rfl h_v85 h_v155 (show (x94 - x114) = x115 from rfl)
  have h_v169 := sltu_hi v169 x114 x73 x65 rfl h_v155 h_v24 (show (x114 - x73) = x65 from bv_expr_eq
    (bvEnv [P (f65 14), P (f65 18), P (f65 22), P (f65 26), P (f65 29), P (f65 40)]) (.m (.p (.a 5)
    (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 3) (.a 4)))) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p
    (.a 3) (.a 4)))) (.a 5) rfl)
  have h_v185 := hi_add v185 rfl rfl h_v95
  have h_v186 := hi_add_to v186 (s64Hi x114) rfl h_v185 h_v169 (bv_expr_eq (bvEnv [s64Hi x114, s64Hi
    x65, s64Hi x73]) (.p (.p (.a 1) (.a 2)) (.m (.m (.a 0) (.a 2)) (.a 1))) (.a 0) rfl)
  have h_v187 := hi_add v187 rfl h_v157 rfl
  have h_v205 := hi_sub_to v205 ((s64Hi x115 + s64Hi x46)) rfl h_v187 h_v186 (bv_expr_eq (bvEnv
    [s64Hi x114, s64Hi x115, s64Hi x46]) (.m (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 0)) (.p (.a 1) (.a
    2)) rfl)
  have h_v221 := lo_add v221 x128 rfl rfl h_v168 rfl
  have h_v222 := sltu_hi v222 x128 x115 x46 rfl h_v221 h_v168 (show (x128 - x115) = x46 from
    bv_expr_eq (bvEnv [P (f65 14), P (f65 18), P (f65 22), P (f65 26), P (f65 29), P (f65 40), P
    (f65 55), P (f65 59), P (f65 63)]) (.m (.p (.a 7) (.m (.p (.a 6) (.a 8)) (.p (.a 5) (.m (.p (.a
    2) (.p (.a 1) (.a 0))) (.p (.a 3) (.a 4)))))) (.m (.p (.a 6) (.a 8)) (.p (.a 5) (.m (.p (.a 2)
    (.p (.a 1) (.a 0))) (.p (.a 3) (.a 4)))))) (.a 7) rfl)
  have h_v223 := hi_add_to v223 (s64Hi x128) rfl h_v205 h_v222 (bv_expr_eq (bvEnv [s64Hi x115, s64Hi
    x128, s64Hi x46]) (.p (.p (.a 0) (.a 2)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 1) rfl)
  change (v221, v223) = _
  refine Prod.ext ?_ ?_
  · exact h_v221.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 14), P (f65 18), P (f65 22), P
      (f65 26), P (f65 29), P (f65 40), P (f65 55), P (f65 59), P (f65 63)]) (.p (.a 7) (.m (.p (.a
      6) (.a 8)) (.p (.a 5) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 3) (.a 4)))))) (.p (.p (.a 3)
      (.a 4)) (.m (.m (.p (.p (.a 6) (.a 7)) (.a 8)) (.p (.p (.a 0) (.a 1)) (.a 2))) (.a 5))) rfl))
  · exact h_v223.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 14), P (f65 18), P (f65 22), P
      (f65 26), P (f65 29), P (f65 40), P (f65 55), P (f65 59), P (f65 63)]) (.p (.a 7) (.m (.p (.a
      6) (.a 8)) (.p (.a 5) (.m (.p (.a 2) (.p (.a 1) (.a 0))) (.p (.a 3) (.a 4)))))) (.p (.p (.a 3)
      (.a 4)) (.m (.m (.p (.p (.a 6) (.a 7)) (.a 8)) (.p (.p (.a 0) (.a 1)) (.a 2))) (.a 5))) rfl))

private noncomputable def seg0_z10 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v12 := lo (f65 13) + lo (f65 17); let v13 := if (v12).ult (lo (f65 17)) then 1#32 else 0#32
  let v14 := (hi (f65 9) + (hi (f65 17) + hi (f65 13))) + v13; let v41 := lo (f65 36) + lo (f65 39)
  let v42 := if (v41).ult (lo (f65 39)) then 1#32 else 0#32
  let v43 := (hi (f65 36) + hi (f65 39)) + v42; let v55 := lo (f65 9) + v12
  let v56 := if (v55).ult (v12) then 1#32 else 0#32; let v57 := v56 + v14
  let v58 := lo (f65 21) + v55; let v59 := if (v58).ult (v55) then 1#32 else 0#32
  let v60 := if (v58).ult (lo (f65 25)) then 1#32 else 0#32; let v61 := v58 - lo (f65 25)
  let v93 := v57 + hi (f65 21); let v94 := v59 - hi (f65 25); let v112 := v94 + v93
  let v120 := if (lo (f65 62)).ult (v61) then 1#32 else 0#32; let v121 := lo (f65 62) - v61
  let v154 := hi (f65 62) - v120; let v160 := v112 - v60; let v184 := v154 + hi (f65 50)
  let v201 := v184 - v160; let v202 := lo (f65 50) + v121
  let v203 := if (v202).ult (v121) then 1#32 else 0#32; let v204 := v203 + hi (f65 54)
  let v217 := v201 + v204; let v218 := lo (f65 54) + v202
  let v219 := if (v218).ult (v202) then 1#32 else 0#32; let v220 := v219 + hi (f65 58)
  let v228 := v220 + v217; let v233 := lo (f65 58) + v218
  let v234 := if (v233).ult (v218) then 1#32 else 0#32; let v235 := v234 - v43
  let v236 := v235 + v228; let v241 := if (v233).ult (v41) then 1#32 else 0#32
  let v242 := v236 - v241
  (v233, v242)

private theorem seg0_z10_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_z10 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 10) + z (f17 15))), s64Hi (z (f17 10))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x4 := P (f65 9); let x5 := P (f65 17); let x6 := P (f65 13); let x37 := P (f65 39)
  let x38 := P (f65 36); let x41 := P (f65 62); let x43 := P (f65 21); let x45 := P (f65 25)
  let x52 := P (f65 50); let x55 := P (f65 54); let x56 := P (f65 58); let x69 := (x6 + x5)
  let x80 := (x38 + x37); let x85 := (x4 + x69); let x86 := (x43 + x85); let x87 := (x86 - x45)
  let x104 := (x41 - x87); let x123 := (x52 + x104); let x127 := (x55 + x123)
  let x131 := (x56 + x127); let x133 := (x131 - x80)
  let v12 := lo (f65 13) + lo (f65 17); let v13 := if (v12).ult (lo (f65 17)) then 1#32 else 0#32
  let v14 := (hi (f65 9) + (hi (f65 17) + hi (f65 13))) + v13; let v41 := lo (f65 36) + lo (f65 39)
  let v42 := if (v41).ult (lo (f65 39)) then 1#32 else 0#32
  let v43 := (hi (f65 36) + hi (f65 39)) + v42; let v55 := lo (f65 9) + v12
  let v56 := if (v55).ult (v12) then 1#32 else 0#32; let v57 := v56 + v14
  let v58 := lo (f65 21) + v55; let v59 := if (v58).ult (v55) then 1#32 else 0#32
  let v60 := if (v58).ult (lo (f65 25)) then 1#32 else 0#32; let v61 := v58 - lo (f65 25)
  let v93 := v57 + hi (f65 21); let v94 := v59 - hi (f65 25); let v112 := v94 + v93
  let v120 := if (lo (f65 62)).ult (v61) then 1#32 else 0#32; let v121 := lo (f65 62) - v61
  let v154 := hi (f65 62) - v120; let v160 := v112 - v60; let v184 := v154 + hi (f65 50)
  let v201 := v184 - v160; let v202 := lo (f65 50) + v121
  let v203 := if (v202).ult (v121) then 1#32 else 0#32; let v204 := v203 + hi (f65 54)
  let v217 := v201 + v204; let v218 := lo (f65 54) + v202
  let v219 := if (v218).ult (v202) then 1#32 else 0#32; let v220 := v219 + hi (f65 58)
  let v228 := v220 + v217; let v233 := lo (f65 58) + v218
  let v234 := if (v233).ult (v218) then 1#32 else 0#32; let v235 := v234 - v43
  let v236 := v235 + v228; let v241 := if (v233).ult (v41) then 1#32 else 0#32
  let v242 := v236 - v241
  have h_v12 := lo_add v12 x69 rfl rfl rfl rfl
  have h_v13 := sltu_hi v13 x69 x5 x6 rfl h_v12 rfl (show (x69 - x5) = x6 from bv_expr_eq (bvEnv [P
    (f65 13), P (f65 17)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v14 := hi_add_to v14 ((s64Hi x4 + s64Hi x69)) rfl rfl h_v13 (bv_expr_eq (bvEnv [s64Hi x4,
    s64Hi x5, s64Hi x6, s64Hi x69]) (.p (.p (.a 0) (.p (.a 1) (.a 2))) (.m (.m (.a 3) (.a 1)) (.a
    2))) (.p (.a 0) (.a 3)) rfl)
  have h_v41 := lo_add v41 x80 rfl rfl rfl rfl
  have h_v42 := sltu_hi v42 x80 x37 x38 rfl h_v41 rfl (show (x80 - x37) = x38 from bv_expr_eq (bvEnv
    [P (f65 36), P (f65 39)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v43 := hi_add_to v43 (s64Hi x80) rfl rfl h_v42 (bv_expr_eq (bvEnv [s64Hi x37, s64Hi x38,
    s64Hi x80]) (.p (.p (.a 1) (.a 0)) (.m (.m (.a 2) (.a 0)) (.a 1))) (.a 2) rfl)
  have h_v55 := lo_add v55 x85 rfl rfl h_v12 rfl
  have h_v56 := sltu_hi v56 x85 x69 x4 rfl h_v55 h_v12 (show (x85 - x69) = x4 from bv_expr_eq (bvEnv
    [P (f65 9), P (f65 13), P (f65 17)]) (.m (.p (.a 0) (.p (.a 1) (.a 2))) (.p (.a 1) (.a 2))) (.a
    0) rfl)
  have h_v57 := hi_add_to v57 (s64Hi x85) rfl h_v56 h_v14 (bv_expr_eq (bvEnv [s64Hi x4, s64Hi x69,
    s64Hi x85]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v58 := lo_add v58 x86 rfl rfl h_v55 rfl
  have h_v59 := sltu_hi v59 x86 x85 x43 rfl h_v58 h_v55 (show (x86 - x85) = x43 from bv_expr_eq
    (bvEnv [P (f65 9), P (f65 13), P (f65 17), P (f65 21)]) (.m (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a
    2)))) (.p (.a 0) (.p (.a 1) (.a 2)))) (.a 3) rfl)
  have h_v60 := sltu_hi v60 x86 x45 x87 rfl h_v58 rfl rfl
  have h_v61 := lo_sub v61 x87 rfl h_v58 rfl (show (x86 - x45) = x87 from rfl)
  have h_v93 := hi_add_to v93 ((s64Hi x43 + s64Hi x85)) rfl h_v57 rfl (bv_expr_eq (bvEnv [s64Hi x43,
    s64Hi x85]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v94 := hi_sub_to v94 ((((s64Hi x86 - s64Hi x43) - s64Hi x45) - s64Hi x85)) rfl h_v59 rfl
    (bv_expr_eq (bvEnv [s64Hi x43, s64Hi x45, s64Hi x85, s64Hi x86]) (.m (.m (.m (.a 3) (.a 2)) (.a
    0)) (.a 1)) (.m (.m (.m (.a 3) (.a 0)) (.a 1)) (.a 2)) rfl)
  have h_v112 := hi_add_to v112 ((s64Hi x86 - s64Hi x45)) rfl h_v94 h_v93 (bv_expr_eq (bvEnv [s64Hi
    x43, s64Hi x45, s64Hi x85, s64Hi x86]) (.p (.m (.m (.m (.a 3) (.a 0)) (.a 1)) (.a 2)) (.p (.a 0)
    (.a 2))) (.m (.a 3) (.a 1)) rfl)
  have h_v120 := sltu_hi v120 x41 x87 x104 rfl rfl h_v61 rfl
  have h_v121 := lo_sub v121 x104 rfl rfl h_v61 (show (x41 - x87) = x104 from rfl)
  have h_v154 := hi_sub_to v154 ((s64Hi x104 + s64Hi x87)) rfl rfl h_v120 (bv_expr_eq (bvEnv [s64Hi
    x104, s64Hi x41, s64Hi x87]) (.m (.a 1) (.m (.m (.a 1) (.a 2)) (.a 0))) (.p (.a 0) (.a 2)) rfl)
  have h_v160 := hi_sub_to v160 (s64Hi x87) rfl h_v112 h_v60 (bv_expr_eq (bvEnv [s64Hi x45, s64Hi
    x86, s64Hi x87]) (.m (.m (.a 1) (.a 0)) (.m (.m (.a 1) (.a 0)) (.a 2))) (.a 2) rfl)
  have h_v184 := hi_add_to v184 (((s64Hi x104 + s64Hi x52) + s64Hi x87)) rfl h_v154 rfl (bv_expr_eq
    (bvEnv [s64Hi x104, s64Hi x52, s64Hi x87]) (.p (.p (.a 0) (.a 2)) (.a 1)) (.p (.p (.a 0) (.a 1))
    (.a 2)) rfl)
  have h_v201 := hi_sub_to v201 ((s64Hi x104 + s64Hi x52)) rfl h_v184 h_v160 (bv_expr_eq (bvEnv
    [s64Hi x104, s64Hi x52, s64Hi x87]) (.m (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 2)) (.p (.a 0) (.a
    1)) rfl)
  have h_v202 := lo_add v202 x123 rfl rfl h_v121 rfl
  have h_v203 := sltu_hi v203 x123 x104 x52 rfl h_v202 h_v121 (show (x123 - x104) = x52 from
    bv_expr_eq (bvEnv [P (f65 9), P (f65 13), P (f65 17), P (f65 21), P (f65 25), P (f65 50), P (f65
    62)]) (.m (.p (.a 5) (.m (.a 6) (.m (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2)))) (.a 4)))) (.m (.a
    6) (.m (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2)))) (.a 4)))) (.a 5) rfl)
  have h_v204 := hi_add_to v204 ((((s64Hi x123 + s64Hi x55) - s64Hi x104) - s64Hi x52)) rfl h_v203
    rfl (bv_expr_eq (bvEnv [s64Hi x104, s64Hi x123, s64Hi x52, s64Hi x55]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v217 := hi_add_to v217 ((s64Hi x123 + s64Hi x55)) rfl h_v201 h_v204 (bv_expr_eq (bvEnv
    [s64Hi x104, s64Hi x123, s64Hi x52, s64Hi x55]) (.p (.p (.a 0) (.a 2)) (.m (.m (.p (.a 1) (.a
    3)) (.a 0)) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v218 := lo_add v218 x127 rfl rfl h_v202 rfl
  have h_v219 := sltu_hi v219 x127 x123 x55 rfl h_v218 h_v202 (show (x127 - x123) = x55 from
    bv_expr_eq (bvEnv [P (f65 9), P (f65 13), P (f65 17), P (f65 21), P (f65 25), P (f65 50), P (f65
    54), P (f65 62)]) (.m (.p (.a 6) (.p (.a 5) (.m (.a 7) (.m (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a
    2)))) (.a 4))))) (.p (.a 5) (.m (.a 7) (.m (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2)))) (.a 4)))))
    (.a 6) rfl)
  have h_v220 := hi_add_to v220 ((((s64Hi x127 + s64Hi x56) - s64Hi x123) - s64Hi x55)) rfl h_v219
    rfl (bv_expr_eq (bvEnv [s64Hi x123, s64Hi x127, s64Hi x55, s64Hi x56]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v228 := hi_add_to v228 ((s64Hi x127 + s64Hi x56)) rfl h_v220 h_v217 (bv_expr_eq (bvEnv
    [s64Hi x123, s64Hi x127, s64Hi x55, s64Hi x56]) (.p (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2))
    (.p (.a 0) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v233 := lo_add v233 x131 rfl rfl h_v218 rfl
  have h_v234 := sltu_hi v234 x131 x127 x56 rfl h_v233 h_v218 (show (x131 - x127) = x56 from
    bv_expr_eq (bvEnv [P (f65 9), P (f65 13), P (f65 17), P (f65 21), P (f65 25), P (f65 50), P (f65
    54), P (f65 58), P (f65 62)]) (.m (.p (.a 7) (.p (.a 6) (.p (.a 5) (.m (.a 8) (.m (.p (.a 3) (.p
    (.a 0) (.p (.a 1) (.a 2)))) (.a 4)))))) (.p (.a 6) (.p (.a 5) (.m (.a 8) (.m (.p (.a 3) (.p (.a
    0) (.p (.a 1) (.a 2)))) (.a 4)))))) (.a 7) rfl)
  have h_v235 := hi_sub v235 rfl h_v234 h_v43
  have h_v236 := hi_add_to v236 ((s64Hi x131 - s64Hi x80)) rfl h_v235 h_v228 (bv_expr_eq (bvEnv
    [s64Hi x127, s64Hi x131, s64Hi x56, s64Hi x80]) (.p (.m (.m (.m (.a 1) (.a 0)) (.a 2)) (.a 3))
    (.p (.a 0) (.a 2))) (.m (.a 1) (.a 3)) rfl)
  have h_v241 := sltu_hi v241 x131 x80 x133 rfl h_v233 h_v41 rfl
  have h_v242 := hi_sub_to v242 (s64Hi x133) rfl h_v236 h_v241 (bv_expr_eq (bvEnv [s64Hi x131, s64Hi
    x133, s64Hi x80]) (.m (.m (.a 0) (.a 2)) (.m (.m (.a 0) (.a 2)) (.a 1))) (.a 1) rfl)
  change (v233, v242) = _
  refine Prod.ext ?_ ?_
  · exact h_v233.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 9), P (f65 13), P (f65 17), P (f65
      21), P (f65 25), P (f65 36), P (f65 39), P (f65 50), P (f65 54), P (f65 58), P (f65 62)]) (.p
      (.a 9) (.p (.a 8) (.p (.a 7) (.m (.a 10) (.m (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2)))) (.a
      4)))))) (.p (.p (.a 4) (.m (.m (.p (.p (.p (.a 7) (.a 8)) (.a 9)) (.a 10)) (.p (.p (.p (.a 0)
      (.a 1)) (.a 2)) (.a 3))) (.p (.a 5) (.a 6)))) (.p (.a 5) (.a 6))) rfl))
  · exact h_v242.trans (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 9), P (f65 13), P (f65 17), P (f65
      21), P (f65 25), P (f65 36), P (f65 39), P (f65 50), P (f65 54), P (f65 58), P (f65 62)]) (.m
      (.p (.a 9) (.p (.a 8) (.p (.a 7) (.m (.a 10) (.m (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2))))
      (.a 4)))))) (.p (.a 5) (.a 6))) (.p (.a 4) (.m (.m (.p (.p (.p (.a 7) (.a 8)) (.a 9)) (.a 10))
      (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 3))) (.p (.a 5) (.a 6)))) rfl))

private noncomputable def seg0_A8_0 (lo hi : Fin 65 → BitVec 32) : BitVec 32 × BitVec 32 :=
  let v6 := lo (f65 7) + lo (f65 11); let v7 := if (v6).ult (lo (f65 11)) then 1#32 else 0#32
  let v8 := (hi (f65 3) + (hi (f65 7) + hi (f65 11))) + v7; let v35 := lo (f65 31) + lo (f65 34)
  let v36 := if (v35).ult (lo (f65 34)) then 1#32 else 0#32
  let v37 := ((hi (f65 31) + hi (f65 34)) + hi (f65 28)) + v36; let v49 := lo (f65 3) + v6
  let v50 := if (v49).ult (v6) then 1#32 else 0#32; let v51 := v8 + v50
  let v66 := v35 + lo (f65 28); let v67 := if (v66).ult (v35) then 1#32 else 0#32
  let v68 := v37 + v67; let v75 := lo (f65 0) * 0x12547e1b#32; let v76 := v75 &&& 0x1fffffff#32
  let v88 := v51 + hi (f65 15); let v97 := v68 + hi (f65 37); let v104 := v75 <<< 20
  let v105 := lo (f65 15) + v49; let v106 := (v76).ushiftRight 12
  let v107 := if (v104).ult (v105) then 1#32 else 0#32; let v108 := v106 - v107
  let v109 := if (v105).ult (v49) then 1#32 else 0#32; let v110 := v109 + v88
  let v113 := lo (f65 37) + v66; let v114 := if (v113).ult (v66) then 1#32 else 0#32
  let v115 := v114 + v97; let v139 := v104 - v105; let v150 := v108 + hi (f65 24)
  let v180 := v150 - v110; let v181 := lo (f65 24) + v139
  let v182 := if (v181).ult (v139) then 1#32 else 0#32; let v183 := v182 + hi (f65 48)
  let v194 := v180 + v183; let v195 := lo (f65 48) + v181
  let v196 := if (v195).ult (v181) then 1#32 else 0#32; let v197 := v196 + hi (f65 52)
  let v213 := v197 + v194; let v214 := lo (f65 52) + v195
  let v215 := if (v214).ult (v195) then 1#32 else 0#32; let v216 := v215 + hi (f65 44)
  let v224 := v216 + v213; let v225 := lo (f65 44) + v214
  let v226 := if (v225).ult (v214) then 1#32 else 0#32; let v227 := v226 + hi (f65 56)
  let v232 := v224 + v227; let v237 := v225 + lo (f65 56)
  let v238 := if (v237).ult (v225) then 1#32 else 0#32; let v239 := v238 - v115
  let v240 := v232 + v239
  (v237, v240)

private theorem seg0_A8_0_eq (P : Fin 65 → BitVec 64) :
    let z := scalarKaratsubaRecombine P
    seg0_A8_0 (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) =
      (s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))), (s64Hi ((z (f17 8) + mL64
        (montP0 z).2 (f9 8) + z (f17 13))) - s64Hi (z (f17 13)))) := by
  intro z; let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let x7 := P (f65 11); let x14 := P (f65 3); let x15 := P (f65 7); let x16 := P (f65 31)
  let x17 := P (f65 34); let x18 := P (f65 28); let x44 := P (f65 24); let x48 := P (f65 37)
  let x49 := P (f65 15); let x53 := P (f65 48); let x57 := P (f65 52); let x59 := P (f65 56)
  let x60 := P (f65 44); let x67 := (x15 + x7); let x78 := (x16 + x17); let x83 := (x14 + x67)
  let x88 := (x78 + x18); let x98 := mL64 (montP0 z).2 (f9 8); let x99 := (x49 + x83)
  let x100 := (x98 - x99); let x101 := (x48 + x88); let x120 := (x44 + x100)
  let x122 := (x53 + x120); let x126 := (x57 + x122); let x129 := (x60 + x126)
  let x132 := (x129 + x59)
  let v6 := lo (f65 7) + lo (f65 11); let v7 := if (v6).ult (lo (f65 11)) then 1#32 else 0#32
  let v8 := (hi (f65 3) + (hi (f65 7) + hi (f65 11))) + v7; let v35 := lo (f65 31) + lo (f65 34)
  let v36 := if (v35).ult (lo (f65 34)) then 1#32 else 0#32
  let v37 := ((hi (f65 31) + hi (f65 34)) + hi (f65 28)) + v36; let v49 := lo (f65 3) + v6
  let v50 := if (v49).ult (v6) then 1#32 else 0#32; let v51 := v8 + v50
  let v66 := v35 + lo (f65 28); let v67 := if (v66).ult (v35) then 1#32 else 0#32
  let v68 := v37 + v67; let v75 := lo (f65 0) * 0x12547e1b#32; let v76 := v75 &&& 0x1fffffff#32
  let v88 := v51 + hi (f65 15); let v97 := v68 + hi (f65 37); let v104 := v75 <<< 20
  let v105 := lo (f65 15) + v49; let v106 := (v76).ushiftRight 12
  let v107 := if (v104).ult (v105) then 1#32 else 0#32; let v108 := v106 - v107
  let v109 := if (v105).ult (v49) then 1#32 else 0#32; let v110 := v109 + v88
  let v113 := lo (f65 37) + v66; let v114 := if (v113).ult (v66) then 1#32 else 0#32
  let v115 := v114 + v97; let v139 := v104 - v105; let v150 := v108 + hi (f65 24)
  let v180 := v150 - v110; let v181 := lo (f65 24) + v139
  let v182 := if (v181).ult (v139) then 1#32 else 0#32; let v183 := v182 + hi (f65 48)
  let v194 := v180 + v183; let v195 := lo (f65 48) + v181
  let v196 := if (v195).ult (v181) then 1#32 else 0#32; let v197 := v196 + hi (f65 52)
  let v213 := v197 + v194; let v214 := lo (f65 52) + v195
  let v215 := if (v214).ult (v195) then 1#32 else 0#32; let v216 := v215 + hi (f65 44)
  let v224 := v216 + v213; let v225 := lo (f65 44) + v214
  let v226 := if (v225).ult (v214) then 1#32 else 0#32; let v227 := v226 + hi (f65 56)
  let v232 := v224 + v227; let v237 := v225 + lo (f65 56)
  let v238 := if (v237).ult (v225) then 1#32 else 0#32; let v239 := v238 - v115
  let v240 := v232 + v239
  have h_v6 := lo_add v6 x67 rfl rfl rfl rfl
  have h_v7 := sltu_hi v7 x67 x7 x15 rfl h_v6 rfl (show (x67 - x7) = x15 from bv_expr_eq (bvEnv [P
    (f65 7), P (f65 11)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v8 := hi_add_to v8 ((s64Hi x14 + s64Hi x67)) rfl rfl h_v7 (bv_expr_eq (bvEnv [s64Hi x14,
    s64Hi x15, s64Hi x67, s64Hi x7]) (.p (.p (.a 0) (.p (.a 1) (.a 3))) (.m (.m (.a 2) (.a 3)) (.a
    1))) (.p (.a 0) (.a 2)) rfl)
  have h_v35 := lo_add v35 x78 rfl rfl rfl rfl
  have h_v36 := sltu_hi v36 x78 x17 x16 rfl h_v35 rfl (show (x78 - x17) = x16 from bv_expr_eq (bvEnv
    [P (f65 31), P (f65 34)]) (.m (.p (.a 0) (.a 1)) (.a 1)) (.a 0) rfl)
  have h_v37 := hi_add_to v37 ((s64Hi x18 + s64Hi x78)) rfl rfl h_v36 (bv_expr_eq (bvEnv [s64Hi x16,
    s64Hi x17, s64Hi x18, s64Hi x78]) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.m (.m (.a 3) (.a 1)) (.a
    0))) (.p (.a 2) (.a 3)) rfl)
  have h_v49 := lo_add v49 x83 rfl rfl h_v6 rfl
  have h_v50 := sltu_hi v50 x83 x67 x14 rfl h_v49 h_v6 (show (x83 - x67) = x14 from bv_expr_eq
    (bvEnv [P (f65 3), P (f65 7), P (f65 11)]) (.m (.p (.a 0) (.p (.a 1) (.a 2))) (.p (.a 1) (.a
    2))) (.a 0) rfl)
  have h_v51 := hi_add_to v51 (s64Hi x83) rfl h_v8 h_v50 (bv_expr_eq (bvEnv [s64Hi x14, s64Hi x67,
    s64Hi x83]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v66 := lo_add v66 x88 rfl h_v35 rfl rfl
  have h_v67 := sltu_hi v67 x88 x78 x18 rfl h_v66 h_v35 (show (x88 - x78) = x18 from bv_expr_eq
    (bvEnv [P (f65 28), P (f65 31), P (f65 34)]) (.m (.p (.p (.a 1) (.a 2)) (.a 0)) (.p (.a 1) (.a
    2))) (.a 0) rfl)
  have h_v68 := hi_add_to v68 (s64Hi x88) rfl h_v37 h_v67 (bv_expr_eq (bvEnv [s64Hi x18, s64Hi x78,
    s64Hi x88]) (.p (.p (.a 0) (.a 1)) (.m (.m (.a 2) (.a 1)) (.a 0))) (.a 2) rfl)
  have h_v75 : v75 = s64Lo (z (f17 0)) * SCALAR_LFACTOR := congrArg (· * SCALAR_LFACTOR) (rfl.trans
    (congrArg s64Lo (rfl)))
  have h_v76 : v76 = (montP0 z).2 := (congrArg (· &&& SCALAR_M29) h_v75).trans (montP0_snd_eq
    z).symm
  have h_v88 := hi_add_to v88 ((s64Hi x49 + s64Hi x83)) rfl h_v51 rfl (bv_expr_eq (bvEnv [s64Hi x49,
    s64Hi x83]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v97 := hi_add_to v97 ((s64Hi x48 + s64Hi x88)) rfl h_v68 rfl (bv_expr_eq (bvEnv [s64Hi x48,
    s64Hi x88]) (.p (.a 1) (.a 0)) (.p (.a 0) (.a 1)) rfl)
  have h_v104 : v104 = s64Lo x98 := (congrArg (fun x : BitVec 32 => x <<< 20) h_v75).trans
    (u64_mul_L8_lo_p0 z)
  have h_v105 := lo_add v105 x99 rfl rfl h_v49 rfl
  have h_v106 : v106 = s64Hi x98 := (congrArg (·.ushiftRight 12) h_v76).trans (u64_mul_L8_hi_p0 z)
  have h_v107 := sltu_hi v107 x98 x99 x100 rfl h_v104 h_v105 rfl
  have h_v108 := hi_sub_to v108 ((s64Hi x100 + s64Hi x99)) rfl h_v106 h_v107 (bv_expr_eq (bvEnv
    [s64Hi x100, s64Hi x98, s64Hi x99]) (.m (.a 1) (.m (.m (.a 1) (.a 2)) (.a 0))) (.p (.a 0) (.a
    2)) rfl)
  have h_v109 := sltu_hi v109 x99 x83 x49 rfl h_v105 h_v49 (show (x99 - x83) = x49 from bv_expr_eq
    (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15)]) (.m (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a
    2)))) (.p (.a 0) (.p (.a 1) (.a 2)))) (.a 3) rfl)
  have h_v110 := hi_add_to v110 (s64Hi x99) rfl h_v109 h_v88 (bv_expr_eq (bvEnv [s64Hi x49, s64Hi
    x83, s64Hi x99]) (.p (.m (.m (.a 2) (.a 1)) (.a 0)) (.p (.a 0) (.a 1))) (.a 2) rfl)
  have h_v113 := lo_add v113 x101 rfl rfl h_v66 rfl
  have h_v114 := sltu_hi v114 x101 x88 x48 rfl h_v113 h_v66 (show (x101 - x88) = x48 from bv_expr_eq
    (bvEnv [P (f65 28), P (f65 31), P (f65 34), P (f65 37)]) (.m (.p (.a 3) (.p (.p (.a 1) (.a 2))
    (.a 0))) (.p (.p (.a 1) (.a 2)) (.a 0))) (.a 3) rfl)
  have h_v115 := hi_add_to v115 (s64Hi x101) rfl h_v114 h_v97 (bv_expr_eq (bvEnv [s64Hi x101, s64Hi
    x48, s64Hi x88]) (.p (.m (.m (.a 0) (.a 2)) (.a 1)) (.p (.a 1) (.a 2))) (.a 0) rfl)
  have h_v139 := lo_sub v139 x100 rfl h_v104 h_v105 (show (x98 - x99) = x100 from rfl)
  have h_v150 := hi_add_to v150 (((s64Hi x100 + s64Hi x44) + s64Hi x99)) rfl h_v108 rfl (bv_expr_eq
    (bvEnv [s64Hi x100, s64Hi x44, s64Hi x99]) (.p (.p (.a 0) (.a 2)) (.a 1)) (.p (.p (.a 0) (.a 1))
    (.a 2)) rfl)
  have h_v180 := hi_sub_to v180 ((s64Hi x100 + s64Hi x44)) rfl h_v150 h_v110 (bv_expr_eq (bvEnv
    [s64Hi x100, s64Hi x44, s64Hi x99]) (.m (.p (.p (.a 0) (.a 1)) (.a 2)) (.a 2)) (.p (.a 0) (.a
    1)) rfl)
  have h_v181 := lo_add v181 x120 rfl rfl h_v139 rfl
  have h_v182 := sltu_hi v182 x120 x100 x44 rfl h_v181 h_v139 (show (x120 - x100) = x44 from
    bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15), P (f65 24), mL64 (montP0 z).2
    (f9 8)]) (.m (.p (.a 4) (.m (.a 5) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2)))))) (.m (.a 5) (.p
    (.a 3) (.p (.a 0) (.p (.a 1) (.a 2)))))) (.a 4) rfl)
  have h_v183 := hi_add_to v183 ((((s64Hi x120 + s64Hi x53) - s64Hi x100) - s64Hi x44)) rfl h_v182
    rfl (bv_expr_eq (bvEnv [s64Hi x100, s64Hi x120, s64Hi x44, s64Hi x53]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v194 := hi_add_to v194 ((s64Hi x120 + s64Hi x53)) rfl h_v180 h_v183 (bv_expr_eq (bvEnv
    [s64Hi x100, s64Hi x120, s64Hi x44, s64Hi x53]) (.p (.p (.a 0) (.a 2)) (.m (.m (.p (.a 1) (.a
    3)) (.a 0)) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v195 := lo_add v195 x122 rfl rfl h_v181 rfl
  have h_v196 := sltu_hi v196 x122 x120 x53 rfl h_v195 h_v181 (show (x122 - x120) = x53 from
    bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15), P (f65 24), P (f65 48), mL64
    (montP0 z).2 (f9 8)]) (.m (.p (.a 5) (.p (.a 4) (.m (.a 6) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a
    2))))))) (.p (.a 4) (.m (.a 6) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2))))))) (.a 5) rfl)
  have h_v197 := hi_add_to v197 ((((s64Hi x122 + s64Hi x57) - s64Hi x120) - s64Hi x53)) rfl h_v196
    rfl (bv_expr_eq (bvEnv [s64Hi x120, s64Hi x122, s64Hi x53, s64Hi x57]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v213 := hi_add_to v213 ((s64Hi x122 + s64Hi x57)) rfl h_v197 h_v194 (bv_expr_eq (bvEnv
    [s64Hi x120, s64Hi x122, s64Hi x53, s64Hi x57]) (.p (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2))
    (.p (.a 0) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v214 := lo_add v214 x126 rfl rfl h_v195 rfl
  have h_v215 := sltu_hi v215 x126 x122 x57 rfl h_v214 h_v195 (show (x126 - x122) = x57 from
    bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15), P (f65 24), P (f65 48), P (f65
    52), mL64 (montP0 z).2 (f9 8)]) (.m (.p (.a 6) (.p (.a 5) (.p (.a 4) (.m (.a 7) (.p (.a 3) (.p
    (.a 0) (.p (.a 1) (.a 2)))))))) (.p (.a 5) (.p (.a 4) (.m (.a 7) (.p (.a 3) (.p (.a 0) (.p (.a
    1) (.a 2)))))))) (.a 6) rfl)
  have h_v216 := hi_add_to v216 ((((s64Hi x126 + s64Hi x60) - s64Hi x122) - s64Hi x57)) rfl h_v215
    rfl (bv_expr_eq (bvEnv [s64Hi x122, s64Hi x126, s64Hi x57, s64Hi x60]) (.p (.m (.m (.a 1) (.a
    0)) (.a 2)) (.a 3)) (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2)) rfl)
  have h_v224 := hi_add_to v224 ((s64Hi x126 + s64Hi x60)) rfl h_v216 h_v213 (bv_expr_eq (bvEnv
    [s64Hi x122, s64Hi x126, s64Hi x57, s64Hi x60]) (.p (.m (.m (.p (.a 1) (.a 3)) (.a 0)) (.a 2))
    (.p (.a 0) (.a 2))) (.p (.a 1) (.a 3)) rfl)
  have h_v225 := lo_add v225 x129 rfl rfl h_v214 rfl
  have h_v226 := sltu_hi v226 x129 x126 x60 rfl h_v225 h_v214 (show (x129 - x126) = x60 from
    bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15), P (f65 24), P (f65 44), P (f65
    48), P (f65 52), mL64 (montP0 z).2 (f9 8)]) (.m (.p (.a 5) (.p (.a 7) (.p (.a 6) (.p (.a 4) (.m
    (.a 8) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2))))))))) (.p (.a 7) (.p (.a 6) (.p (.a 4) (.m (.a
    8) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2))))))))) (.a 5) rfl)
  have h_v227 := hi_add_to v227 ((((s64Hi x129 + s64Hi x59) - s64Hi x126) - s64Hi x60)) rfl h_v226
    rfl (bv_expr_eq (bvEnv [s64Hi x126, s64Hi x129, s64Hi x59, s64Hi x60]) (.p (.m (.m (.a 1) (.a
    0)) (.a 3)) (.a 2)) (.m (.m (.p (.a 1) (.a 2)) (.a 0)) (.a 3)) rfl)
  have h_v232 := hi_add_to v232 ((s64Hi x129 + s64Hi x59)) rfl h_v224 h_v227 (bv_expr_eq (bvEnv
    [s64Hi x126, s64Hi x129, s64Hi x59, s64Hi x60]) (.p (.p (.a 0) (.a 3)) (.m (.m (.p (.a 1) (.a
    2)) (.a 0)) (.a 3))) (.p (.a 1) (.a 2)) rfl)
  have h_v237 := lo_add v237 x132 rfl h_v225 rfl rfl
  have h_v238 := sltu_hi v238 x132 x129 x59 rfl h_v237 h_v225 (show (x132 - x129) = x59 from
    bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65 15), P (f65 24), P (f65 44), P (f65
    48), P (f65 52), P (f65 56), mL64 (montP0 z).2 (f9 8)]) (.m (.p (.p (.a 5) (.p (.a 7) (.p (.a 6)
    (.p (.a 4) (.m (.a 9) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2))))))))) (.a 8)) (.p (.a 5) (.p (.a
    7) (.p (.a 6) (.p (.a 4) (.m (.a 9) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2)))))))))) (.a 8) rfl)
  have h_v239 := hi_sub_to v239 ((((s64Hi x132 - s64Hi x101) - s64Hi x129) - s64Hi x59)) rfl h_v238
    h_v115 (bv_expr_eq (bvEnv [s64Hi x101, s64Hi x129, s64Hi x132, s64Hi x59]) (.m (.m (.m (.a 2)
    (.a 1)) (.a 3)) (.a 0)) (.m (.m (.m (.a 2) (.a 0)) (.a 1)) (.a 3)) rfl)
  have h_v240 := hi_add_to v240 ((s64Hi x132 - s64Hi x101)) rfl h_v232 h_v239 (bv_expr_eq (bvEnv
    [s64Hi x101, s64Hi x129, s64Hi x132, s64Hi x59]) (.p (.p (.a 1) (.a 3)) (.m (.m (.m (.a 2) (.a
    0)) (.a 1)) (.a 3))) (.m (.a 2) (.a 0)) rfl)
  change (v237, v240) = _
  refine Prod.ext ?_ ?_
  · exact h_v237.trans (congrArg s64Lo (bv_expr_eq (bvEnv [P (f65 3), P (f65 7), P (f65 11), P (f65
      15), P (f65 24), P (f65 28), P (f65 31), P (f65 34), P (f65 37), P (f65 44), P (f65 48), P
      (f65 52), P (f65 56), mL64 (montP0 z).2 (f9 8)]) (.p (.p (.a 9) (.p (.a 11) (.p (.a 10) (.p
      (.a 4) (.m (.a 13) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2))))))))) (.a 12)) (.p (.p (.p (.a 4)
      (.m (.m (.p (.p (.p (.a 9) (.a 10)) (.a 11)) (.a 12)) (.p (.p (.p (.a 0) (.a 1)) (.a 2)) (.a
      3))) (.p (.p (.p (.a 5) (.a 6)) (.a 7)) (.a 8)))) (.a 13)) (.p (.p (.p (.a 5) (.a 6)) (.a 7))
      (.a 8))) rfl))
  · exact h_v240.trans (congrArg2 (· - ·) (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 3), P (f65 7),
      P (f65 11), P (f65 15), P (f65 24), P (f65 28), P (f65 31), P (f65 34), P (f65 37), P (f65
      44), P (f65 48), P (f65 52), P (f65 56), mL64 (montP0 z).2 (f9 8)]) (.p (.p (.a 9) (.p (.a 11)
      (.p (.a 10) (.p (.a 4) (.m (.a 13) (.p (.a 3) (.p (.a 0) (.p (.a 1) (.a 2))))))))) (.a 12))
      (.p (.p (.p (.a 4) (.m (.m (.p (.p (.p (.a 9) (.a 10)) (.a 11)) (.a 12)) (.p (.p (.p (.a 0)
      (.a 1)) (.a 2)) (.a 3))) (.p (.p (.p (.a 5) (.a 6)) (.a 7)) (.a 8)))) (.a 13)) (.p (.p (.p (.a
      5) (.a 6)) (.a 7)) (.a 8))) rfl)) (congrArg s64Hi (bv_expr_eq (bvEnv [P (f65 28), P (f65 31),
      P (f65 34), P (f65 37)]) (.p (.a 3) (.p (.p (.a 1) (.a 2)) (.a 0))) (.p (.p (.p (.a 0) (.a 1))
      (.a 2)) (.a 3)) rfl)))

structure Scalar717Regs where
  r_a1 : BitVec 32
  r_a6 : BitVec 32
  r_ra : BitVec 32
  r_s10 : BitVec 32
  r_s11 : BitVec 32
  r_s2 : BitVec 32
  r_s4 : BitVec 32
  r_s6 : BitVec 32
  r_s7 : BitVec 32
  r_s8 : BitVec 32
  r_s9 : BitVec 32
  r_t0 : BitVec 32
  r_t1 : BitVec 32
  r_t3 : BitVec 32
  r_t5 : BitVec 32
  r_t6 : BitVec 32

structure Scalar717SpA where
  w_45 : BitVec 32
  w_46 : BitVec 32
  w_54 : BitVec 32
  w_55 : BitVec 32
  w_57 : BitVec 32
  w_60 : BitVec 32
  w_61 : BitVec 32
  w_63 : BitVec 32
  w_66 : BitVec 32
  w_73 : BitVec 32
  w_75 : BitVec 32
  w_76 : BitVec 32
  w_78 : BitVec 32
  w_80 : BitVec 32
  w_81 : BitVec 32
  w_82 : BitVec 32

structure Scalar717SpB where
  w_83 : BitVec 32
  w_84 : BitVec 32
  w_85 : BitVec 32
  w_86 : BitVec 32
  w_87 : BitVec 32
  w_88 : BitVec 32
  w_89 : BitVec 32
  w_90 : BitVec 32
  w_91 : BitVec 32
  w_92 : BitVec 32
  w_93 : BitVec 32
  w_94 : BitVec 32
  w_95 : BitVec 32
  w_96 : BitVec 32
  w_97 : BitVec 32

structure ScalarSaved13 where
  w_107 : BitVec 32
  w_108 : BitVec 32
  w_109 : BitVec 32
  w_110 : BitVec 32
  w_111 : BitVec 32
  w_112 : BitVec 32
  w_113 : BitVec 32
  w_114 : BitVec 32
  w_115 : BitVec 32
  w_116 : BitVec 32
  w_117 : BitVec 32
  w_118 : BitVec 32
  w_119 : BitVec 32

structure Scalar717Out where
  regs : Scalar717Regs
  spA : Scalar717SpA
  spB : Scalar717SpB

private structure ScalarP2ACkpt where
  pc : BitVec 32
  sp : BitVec 32
  out : Scalar717Out
  saved : ScalarSaved13
  r0b : BitVec 32
  r0s : Nat
  r0ok : Bool
  rest : CryptoRegionV2 × CryptoRegionV2 × CryptoRegionV2 × CryptoRegionV2 × CryptoRegionV2

private noncomputable def scalarP2ASummary (cs : CryptoSymStateV2) : ScalarP2ACkpt :=
  let getW (i : Nat) : BitVec 32 := match cs.mem.r0 with
    | .wordTree _ 4 120 t => t.get 4 i | _ => 0#32
  let regs : Scalar717Regs := {
    r_a1 := (cs.regs.get .a1).eval,
    r_a6 := (cs.regs.get .a6).eval,
    r_ra := (cs.regs.get .ra).eval,
    r_s10 := (cs.regs.get .s10).eval,
    r_s11 := (cs.regs.get .s11).eval,
    r_s2 := (cs.regs.get .s2).eval,
    r_s4 := (cs.regs.get .s4).eval,
    r_s6 := (cs.regs.get .s6).eval,
    r_s7 := (cs.regs.get .s7).eval,
    r_s8 := (cs.regs.get .s8).eval,
    r_s9 := (cs.regs.get .s9).eval,
    r_t0 := (cs.regs.get .t0).eval,
    r_t1 := (cs.regs.get .t1).eval,
    r_t3 := (cs.regs.get .t3).eval,
    r_t5 := (cs.regs.get .t5).eval,
    r_t6 := (cs.regs.get .t6).eval }
  let spA : Scalar717SpA := {
    w_45 := getW 45,
    w_46 := getW 46,
    w_54 := getW 54,
    w_55 := getW 55,
    w_57 := getW 57,
    w_60 := getW 60,
    w_61 := getW 61,
    w_63 := getW 63,
    w_66 := getW 66,
    w_73 := getW 73,
    w_75 := getW 75,
    w_76 := getW 76,
    w_78 := getW 78,
    w_80 := getW 80,
    w_81 := getW 81,
    w_82 := getW 82 }
  let spB : Scalar717SpB := {
    w_83 := getW 83,
    w_84 := getW 84,
    w_85 := getW 85,
    w_86 := getW 86,
    w_87 := getW 87,
    w_88 := getW 88,
    w_89 := getW 89,
    w_90 := getW 90,
    w_91 := getW 91,
    w_92 := getW 92,
    w_93 := getW 93,
    w_94 := getW 94,
    w_95 := getW 95,
    w_96 := getW 96,
    w_97 := getW 97 }
  let saved : ScalarSaved13 := {
    w_107 := getW 107,
    w_108 := getW 108,
    w_109 := getW 109,
    w_110 := getW 110,
    w_111 := getW 111,
    w_112 := getW 112,
    w_113 := getW 113,
    w_114 := getW 114,
    w_115 := getW 115,
    w_116 := getW 116,
    w_117 := getW 117,
    w_118 := getW 118,
    w_119 := getW 119 }
  { pc := cs.pc, sp := (cs.regs.get .sp).eval, out := ⟨regs, spA, spB⟩, saved := saved,
    r0b := cs.mem.r0.base, r0s := cs.mem.r0.size,
    r0ok := match cs.mem.r0 with | .wordTree _ 4 120 _ => true | _ => false,
    rest := (cs.mem.r1, cs.mem.r2, cs.mem.r3, cs.mem.r4, cs.mem.r5) }

private noncomputable def scalarP2AExpOut (lo hi : Fin 65 → BitVec 32) (pOut : BitVec 32) :
    Scalar717Out :=
  { regs := {
      r_a1 := (seg0_A8_0 lo hi).1,
      r_a6 := (seg0_A8_0 lo hi).2,
      r_ra := (seg0_z11 lo hi).1,
      r_s10 := (seg0_z5 lo hi).2,
      r_s11 := 0x1df3bd45#32,
      r_s2 := (seg0_A4_0 lo hi).2,
      r_s4 := (seg0_s1 lo hi).2,
      r_s6 := (seg0_A3_0 lo hi).2,
      r_s7 := (seg0_A4_0 lo hi).1,
      r_s8 := (seg0_z10 lo hi).2,
      r_s9 := (seg0_z10 lo hi).1,
      r_t0 := (seg0_z5 lo hi).1,
      r_t1 := (seg0_z15 lo hi).1,
      r_t3 := (seg0_k9 lo hi).2,
      r_t5 := (seg0_s1 lo hi).1,
      r_t6 := 0x12547e1b#32
    }, spA := {
      w_45 := 0x009318d2#32,
      w_46 := 0x1fffffff#32,
      w_54 := 0x1de73596#32,
      w_55 := 0x1cf5d3ed#32,
      w_57 := (seg0_k9 lo hi).1,
      w_60 := (seg0_A2_0 lo hi).2,
      w_61 := (seg0_A3_0 lo hi).1,
      w_63 := (seg0_A2_0 lo hi).1,
      w_66 := (seg0_z6 lo hi).2,
      w_73 := (seg0_z6 lo hi).1,
      w_75 := (seg0_z7 lo hi).1,
      w_76 := (seg0_z12 lo hi).2,
      w_78 := (seg0_z11 lo hi).2,
      w_80 := (seg0_z12 lo hi).1,
      w_81 := (seg0_A8_0 lo hi).1,
      w_82 := lo (f65 53)
    }, spB := {
      w_83 := hi (f65 53),
      w_84 := hi (f65 57),
      w_85 := hi (f65 49),
      w_86 := lo (f65 49),
      w_87 := lo (f65 57),
      w_88 := pOut,
      w_89 := (seg0_z7 lo hi).2,
      w_90 := (seg0_z15 lo hi).1,
      w_91 := (seg0_z13 lo hi).1,
      w_92 := (seg0_z13 lo hi).2,
      w_93 := (seg0_z14 lo hi).1,
      w_94 := (seg0_z14 lo hi).2,
      w_95 := (seg0_z15 lo hi).2,
      w_96 := hi (f65 40),
      w_97 := lo (f65 40)
    } }

@[expose] def scalarP2ACanon (P : Fin 65 → BitVec 64) (pOut : BitVec 32) : Scalar717Out :=
  let z := scalarKaratsubaRecombine P
  { regs := {
      r_a1 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))),
      r_a6 := (s64Hi ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))) - s64Hi (z (f17 13))),
      r_ra := s64Lo (z (f17 11)),
      r_s10 := s64Hi (z (f17 5)),
      r_s11 := edL29 (f9 3),
      r_s2 := s64Hi ((z (f17 4) + mL64 (montP0 z).2 (f9 4))),
      r_s4 := s64Hi (((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1))),
      r_s6 := s64Hi ((z (f17 3) + mL64 (montP0 z).2 (f9 3))),
      r_s7 := s64Lo ((z (f17 4) + mL64 (montP0 z).2 (f9 4))),
      r_s8 := s64Hi (z (f17 10)),
      r_s9 := s64Lo ((z (f17 10) + z (f17 15))),
      r_t0 := s64Lo (z (f17 5)),
      r_t1 := s64Lo (z (f17 15)),
      r_t3 := s64Hi ((P (f65 45) + P (f65 61) - z (f17 4))),
      r_t5 := s64Lo (((montP0 z).1 + z (f17 1) + mL64 (montP0 z).2 (f9 1))),
      r_t6 := SCALAR_LFACTOR
    }, spA := {
      w_45 := edL29 (f9 1),
      w_46 := SCALAR_M29,
      w_54 := edL29 (f9 2),
      w_55 := edL29 (f9 0),
      w_57 := s64Lo ((P (f65 45) + P (f65 61) - z (f17 4))),
      w_60 := s64Hi ((z (f17 2) + mL64 (montP0 z).2 (f9 2))),
      w_61 := s64Lo ((z (f17 3) + mL64 (montP0 z).2 (f9 3))),
      w_63 := s64Lo ((z (f17 2) + mL64 (montP0 z).2 (f9 2))),
      w_66 := s64Hi (z (f17 6)),
      w_73 := s64Lo (z (f17 6)),
      w_75 := s64Lo (z (f17 7)),
      w_76 := s64Hi (z (f17 12)),
      w_78 := s64Hi (z (f17 11)),
      w_80 := s64Lo (z (f17 12)),
      w_81 := s64Lo ((z (f17 8) + mL64 (montP0 z).2 (f9 8) + z (f17 13))),
      w_82 := s64Lo (P (f65 53))
    }, spB := {
      w_83 := s64Hi (P (f65 53)),
      w_84 := s64Hi (P (f65 57)),
      w_85 := s64Hi (P (f65 49)),
      w_86 := s64Lo (P (f65 49)),
      w_87 := s64Lo (P (f65 57)),
      w_88 := pOut,
      w_89 := s64Hi (z (f17 7)),
      w_90 := s64Lo (z (f17 15)),
      w_91 := s64Lo (z (f17 13)),
      w_92 := s64Hi (z (f17 13)),
      w_93 := s64Lo (z (f17 14)),
      w_94 := s64Hi (z (f17 14)),
      w_95 := s64Hi (z (f17 15)),
      w_96 := s64Hi (z (f17 16)),
      w_97 := s64Lo (z (f17 16))
    } }

@[expose] def scalarSaved13Exp (ra : BitVec 32) (rf : RegFile 32) : ScalarSaved13 :=
  { w_107 := rf.X27,
    w_108 := rf.X26,
    w_109 := rf.X25,
    w_110 := rf.X24,
    w_111 := rf.X23,
    w_112 := rf.X22,
    w_113 := rf.X21,
    w_114 := rf.X20,
    w_115 := rf.X19,
    w_116 := rf.X18,
    w_117 := rf.X9,
    w_118 := rf.X8,
    w_119 := ra }

private theorem scalarP2AExpOut_eq_canon (P : Fin 65 → BitVec 64) (pOut : BitVec 32) :
    scalarP2AExpOut (fun k => s64Lo (P k)) (fun k => s64Hi (P k)) pOut =
      scalarP2ACanon P pOut := by
  dsimp only [scalarP2AExpOut, scalarP2ACanon]
  rw [seg0_z15_eq, seg0_z14_eq, seg0_z13_eq, seg0_s1_eq, seg0_A2_0_eq, seg0_A3_0_eq,
      seg0_A4_0_eq, seg0_k9_eq, seg0_z5_eq, seg0_z6_eq, seg0_z7_eq, seg0_z12_eq,
      seg0_z11_eq, seg0_z10_eq, seg0_A8_0_eq, edL29_0_eq, edL29_1_eq, edL29_2_eq, edL29_3_eq]
  rfl

/-- **Stage 2A Machine-Code Theorem (`scalar29_mmul_seg0_correct`, `414` `Boot0Steps`, `<= std3`):**
Executes `0x6000_e548..0x6000_ea12` on `bao1x-boot0.img`, proving all 16 live registers, all 31
live stack words, and all 13 saved callee registers match `scalarP2ACanon P pOut` and converting
the `120`-word stack from `.wordTree` to flat `.word mulSp 120 w717`! -/
theorem scalar29_mmul_seg0_correct (env : MmioEnv 32) (st303 : MmioState 32)
    (frame : Mem 32 → Prop) (mulSp pOut ra : BitVec 32)
    (stackW : Nat → BitVec 32) (rf0 : RegFile 32) (P : Fin 65 → BitVec 64)
    (hMatch :
      let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
      let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
      (CryptoSymStateV2.mk 0x6000_e548#32
        (mkCryptoRegsV2 st303.mach.data.regs (scalarRegsOvs303 mulSp lo hi))
        (CryptoMemV2.mk
          (.wordTree mulSp 4 120 (scalarTree303 stackW pOut ra rf0 lo hi))
          .empty .empty .empty .empty .empty)).Matches frame st303) :
    ∃ (st717 : MmioState 32) (w717 : Nat → BitVec 32),
      Boot0Steps env 414 st303 st717 ∧ st717.mmioLog = st303.mmioLog ∧
      st717.mach.pc = pc64 0x6000_ea12#32 ∧ st717.mach.data.regs.get .sp = mulSp ∧
      (CryptoRegionV2.word mulSp 120 w717).Valid ∧
      (st717.mach.data.dmem =⋆ (CryptoRegionV2.word mulSp 120 w717).asSep ⋆ frame) ∧
      { r_a1 := st717.mach.data.regs.get .a1, r_a6 := st717.mach.data.regs.get .a6,
        r_ra := st717.mach.data.regs.get .ra, r_s10 := st717.mach.data.regs.get .s10,
        r_s11 := st717.mach.data.regs.get .s11, r_s2 := st717.mach.data.regs.get .s2,
        r_s4 := st717.mach.data.regs.get .s4, r_s6 := st717.mach.data.regs.get .s6,
        r_s7 := st717.mach.data.regs.get .s7, r_s8 := st717.mach.data.regs.get .s8,
        r_s9 := st717.mach.data.regs.get .s9, r_t0 := st717.mach.data.regs.get .t0,
        r_t1 := st717.mach.data.regs.get .t1, r_t3 := st717.mach.data.regs.get .t3,
        r_t5 := st717.mach.data.regs.get .t5, r_t6 := st717.mach.data.regs.get .t6
        : Scalar717Regs } = (scalarP2ACanon P pOut).regs ∧
      { w_45 := w717 45, w_46 := w717 46, w_54 := w717 54, w_55 := w717 55,
        w_57 := w717 57, w_60 := w717 60, w_61 := w717 61, w_63 := w717 63,
        w_66 := w717 66, w_73 := w717 73, w_75 := w717 75, w_76 := w717 76,
        w_78 := w717 78, w_80 := w717 80, w_81 := w717 81, w_82 := w717 82
        : Scalar717SpA } = (scalarP2ACanon P pOut).spA ∧
      { w_83 := w717 83, w_84 := w717 84, w_85 := w717 85, w_86 := w717 86,
        w_87 := w717 87, w_88 := w717 88, w_89 := w717 89, w_90 := w717 90,
        w_91 := w717 91, w_92 := w717 92, w_93 := w717 93, w_94 := w717 94,
        w_95 := w717 95, w_96 := w717 96, w_97 := w717 97
        : Scalar717SpB } = (scalarP2ACanon P pOut).spB ∧
      { w_107 := w717 107, w_108 := w717 108, w_109 := w717 109, w_110 := w717 110,
        w_111 := w717 111, w_112 := w717 112, w_113 := w717 113, w_114 := w717 114,
        w_115 := w717 115, w_116 := w717 116, w_117 := w717 117, w_118 := w717 118,
        w_119 := w717 119 : ScalarSaved13 } = scalarSaved13Exp ra rf0 := by
  let lo : Fin 65 → BitVec 32 := fun k => s64Lo (P k)
  let hi : Fin 65 → BitVec 32 := fun k => s64Hi (P k)
  let cs0 : CryptoSymStateV2 :=
    ⟨0x6000_e548#32, mkCryptoRegsV2 st303.mach.data.regs (scalarRegsOvs303 mulSp lo hi),
     ⟨.wordTree mulSp 4 120 (scalarTree303 stackW pOut ra rf0 lo hi),
      .empty, .empty, .empty, .empty, .empty⟩⟩
  let exp : ScalarP2ACkpt :=
    { pc := 0x6000_ea12#32, sp := mulSp + 0#32, out := scalarP2AExpOut lo hi pOut,
      saved := scalarSaved13Exp ra rf0, r0b := mulSp, r0s := 480, r0ok := true,
      rest := (.empty, .empty, .empty, .empty, .empty) }
  have hRun : (runScalarP2A_5 cs0).map scalarP2ASummary = some exp := rfl
  obtain ⟨cs5, st5, hB5, hL5, ⟨hPc5, hAg5, hMem5⟩, hCk5⟩ :=
    runScalarP2A_5_sound env cs0 frame st303 scalarP2ASummary exp hMatch hRun
  have hR0Ok : (match cs5.mem.r0 with | .wordTree _ 4 120 _ => true | _ => false) = true :=
    congrArg ScalarP2ACkpt.r0ok hCk5
  have hR0B : cs5.mem.r0.base = mulSp := congrArg ScalarP2ACkpt.r0b hCk5
  cases hr0 : cs5.mem.r0 with
  | empty | word _ _ _ | byte _ _ _ | rodata _ _ => rw [hr0] at hR0Ok; cases hR0Ok
  | wordTree bp dp np t717 =>
    rw [hr0] at hR0Ok hR0B
    cases dp with
    | zero => cases hR0Ok
    | succ d1 => cases d1 with
      | zero => cases hR0Ok
      | succ d2 => cases d2 with
        | zero => cases hR0Ok
        | succ d3 => cases d3 with
          | zero => cases hR0Ok
          | succ d4 => cases d4 with
            | succ _ => cases hR0Ok
            | zero =>
              have hnp : np = 120 := by
                have hS : cs5.mem.r0.size = 480 := congrArg ScalarP2ACkpt.r0s hCk5
                rw [hr0] at hS; dsimp only [CryptoRegionV2.size] at hS; omega
              subst hnp
              dsimp only [CryptoRegionV2.base] at hR0B; subst bp
              have hMemEq : cs5.mem = CryptoMemV2.mk (.wordTree mulSp 4 120 t717)
                  .empty .empty .empty .empty .empty := by
                have hR := congrArg ScalarP2ACkpt.rest hCk5
                have h1 : cs5.mem.r1 = .empty := congrArg Prod.fst hR
                have h2 : cs5.mem.r2 = .empty := congrArg (fun x => x.2.1) hR
                have h3 : cs5.mem.r3 = .empty := congrArg (fun x => x.2.2.1) hR
                have h4 : cs5.mem.r4 = .empty := congrArg (fun x => x.2.2.2.1) hR
                have h5 : cs5.mem.r5 = .empty := congrArg (fun x => x.2.2.2.2) hR
                cases hm : cs5.mem; rw [hm] at hr0 h1 h2 h3 h4 h5
                dsimp only at hr0 h1 h2 h3 h4 h5; rw [hr0, h1, h2, h3, h4, h5]
              rw [hMemEq] at hMem5
              obtain ⟨hTV, hSepT⟩ := cryptoMemV2_mk1_unmatch hMem5
              let w717 : Nat → BitVec 32 := fun i => t717.get 4 i
              have hWFlat : (CryptoRegionV2.wordTree mulSp 4 120 t717).asSep =
                  (CryptoRegionV2.word mulSp 120 w717).asSep := by
                unfold CryptoRegionV2.asSep CryptoRegionV2.toBytes; rfl
              rw [hWFlat] at hSepT
              have hOutEq : (scalarP2ASummary cs5).out = scalarP2ACanon P pOut :=
                (congrArg ScalarP2ACkpt.out hCk5).trans (scalarP2AExpOut_eq_canon P pOut)
              refine ⟨st5, w717, hB5, hL5,
                hPc5.trans (congrArg pc64 (congrArg ScalarP2ACkpt.pc hCk5)),
                ((hAg5 .sp).1.trans (congrArg ScalarP2ACkpt.sp hCk5)).trans (BitVec.add_zero mulSp),
                ⟨hTV.1, hTV.2.1⟩, hSepT, ?_, ?_, ?_, ?_⟩
              · have hR := congrArg Scalar717Out.regs hOutEq
                rw [← hR]; dsimp only [scalarP2ASummary]
                rw [(hAg5 .a1).1, (hAg5 .a6).1, (hAg5 .ra).1, (hAg5 .s10).1, (hAg5 .s11).1,
                    (hAg5 .s2).1, (hAg5 .s4).1, (hAg5 .s6).1, (hAg5 .s7).1, (hAg5 .s8).1,
                    (hAg5 .s9).1, (hAg5 .t0).1, (hAg5 .t1).1, (hAg5 .t3).1, (hAg5 .t5).1,
                    (hAg5 .t6).1]
              · have hA := congrArg Scalar717Out.spA hOutEq
                rw [← hA]; dsimp only [scalarP2ASummary]; rw [hr0]; rfl
              · have hB := congrArg Scalar717Out.spB hOutEq
                rw [← hB]; dsimp only [scalarP2ASummary]; rw [hr0]; rfl
              · have hS : (scalarP2ASummary cs5).saved = scalarSaved13Exp ra rf0 :=
                  congrArg ScalarP2ACkpt.saved hCk5
                rw [← hS]; dsimp only [scalarP2ASummary]; rw [hr0]; rfl

end

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.scalar29_mmul_seg0_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scalar29_mmul_seg0_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
