/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.FeMulWin4Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SgUpdateDeMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath

/-!
# Shared Pure-BitVec Field & SafeGCD Arithmetic Foundations (`X25519_4Bio.FieldMath`)

Pure `BitVec 32` reference evaluators and exact mod-`p25519` / integer correctness proofs shared
across all 4 cores of `x25519_4bio` (zero `Kraken` imports, zero `sorry`):
- `pfAdd8`: single-pass pre-fold limb-7-first addition (`fe_add_x{16,18,19}`)
- `pfSub8`: single-pass pre-fold limb-7-first subtraction (`fe_sub`, `fe_sub_x{17,18,19}`)
- `maddA24_8`: single-pass pre-fold `aa + 121665 * e` (`fe_madd_a24`)
- `reduce512_8`: shared 512-to-256 bit reduction (`.Lreduce512` / `.Lred_stream_t`)
- `combaSqr16`: 16-column rotating Comba squaring (`fe_sqr` on all 4 cores)
- `win4Mul16`: 4-limb sliding-window multiplication (`fe_mul` on all 4 cores)
- `mul3Rows11` & `mulLo2Merge16`: `(3, 3, 2)` split multiplication (`fe_mul_3rows_push` +
  `fe_mul_lo2_3way`)
- `feFreeze8`: canonical reduction `< p25519` (`fe_freeze`)
- `cswap8` & `sgLimb0`: constant-time swap and parallel 65-cyc SafeGCD limb-0
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_add_carry_eq bv32_add_carry_left_eq bv32_sub_borrow_eq limbs32Val_append)

@[expose] public section

/-! ## 1. Pure `BitVec 32` Multiply-High & Carry/Borrow Helpers -/

def bv32Mulhu (a b : BitVec 32) : BitVec 32 :=
  (a.zeroExtend 64 * b.zeroExtend 64).extractLsb' 32 32

def bv32Mulhsu (a b : BitVec 32) : BitVec 32 :=
  (a.signExtend 64 * b.zeroExtend 64).extractLsb' 32 32

def bv32Mulh (a b : BitVec 32) : BitVec 32 :=
  (a.signExtend 64 * b.signExtend 64).extractLsb' 32 32

theorem bv32Mulhu_exact (a b : BitVec 32) :
    (a * b).toNat + 2 ^ 32 * (bv32Mulhu a b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
    omega
  have hlo : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 := by
    simp [BitVec.toNat_mul]
  have hhi : (bv32Mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
    unfold bv32Mulhu
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.zeroExtend,
      BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hprod]
    have hdiv : a.toNat * b.toNat / 2 ^ 32 < 2 ^ 32 := by omega
    exact Nat.mod_eq_of_lt hdiv
  rw [hlo, hhi]
  omega

theorem bv32_ult_toNat (a b : BitVec 32) :
    (if a.ult b then (1#32 : BitVec 32) else 0#32).toNat = if a.toNat < b.toNat then 1 else 0 := by
  simp only [BitVec.ult, decide_eq_true_eq]
  split <;> rfl

theorem bv32_add3_step (a b c : BitVec 32) :
    let s1 := a + b
    let c1 : BitVec 32 := if s1.ult b then 1#32 else 0#32
    let s2 := s1 + c
    let c2 : BitVec 32 := if s2.ult c then 1#32 else 0#32
    (c2 + c1).toNat = (if s1.ult b then 1 else 0) + (if s2.ult c then 1 else 0) ∧
    (c2 + c1).toNat ≤ 2 ∧
    s2.toNat + 2 ^ 32 * (c2 + c1).toNat = a.toNat + b.toNat + c.toNat := by
  dsimp only
  have h1 := bv32_add_carry_eq a b
  have h2 := bv32_add_carry_eq (a + b) c
  have hb1 : (if (a + b).ult b then (1#32 : BitVec 32) else 0#32).toNat =
      if (a + b).ult b then 1 else 0 := by split <;> rfl
  have hb2 : (if (a + b + c).ult c then (1#32 : BitVec 32) else 0#32).toNat =
      if (a + b + c).ult c then 1 else 0 := by split <;> rfl
  have hsum : ((if (a + b + c).ult c then (1#32 : BitVec 32) else 0#32) +
      (if (a + b).ult b then 1#32 else 0#32)).toNat =
      (if (a + b).ult b then 1 else 0) + (if (a + b + c).ult c then 1 else 0) := by
    rw [BitVec.toNat_add, hb1, hb2]
    split <;> split <;> decide
  refine ⟨hsum, by rw [hsum]; split <;> split <;> omega, ?_⟩
  rw [hsum]
  omega

/-- Commuted variant of `bv32_add3_step` (`a + c` then `+ b`, matching `ADD_PF_*_STEP_B`). -/
theorem bv32_add3_step_comm (a b c : BitVec 32) :
    let s1 := a + c
    let c1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
    let s2 := s1 + b
    let c2 : BitVec 32 := if s2.ult b then 1#32 else 0#32
    (c2 + c1).toNat = (if s1.ult c then 1 else 0) + (if s2.ult b then 1 else 0) ∧
    (c2 + c1).toNat ≤ 2 ∧
    s2.toNat + 2 ^ 32 * (c2 + c1).toNat = a.toNat + b.toNat + c.toNat := by
  dsimp only
  have h1 := bv32_add_carry_eq a c
  have h2 := bv32_add_carry_eq (a + c) b
  have hb1 : (if (a + c).ult c then (1#32 : BitVec 32) else 0#32).toNat =
      if (a + c).ult c then 1 else 0 := by split <;> rfl
  have hb2 : (if (a + c + b).ult b then (1#32 : BitVec 32) else 0#32).toNat =
      if (a + c + b).ult b then 1 else 0 := by split <;> rfl
  have hsum : ((if (a + c + b).ult b then (1#32 : BitVec 32) else 0#32) +
      (if (a + c).ult c then 1#32 else 0#32)).toNat =
      (if (a + c).ult c then 1 else 0) + (if (a + c + b).ult b then 1 else 0) := by
    rw [BitVec.toNat_add, hb1, hb2]
    split <;> split <;> decide
  refine ⟨hsum, by rw [hsum]; split <;> split <;> omega, ?_⟩
  rw [hsum]
  omega

theorem bv32_sub3_step (a b bor : BitVec 32) :
    let b1 : BitVec 32 := if a.ult bor then 1#32 else 0#32
    let d1 := a - bor
    let b2 : BitVec 32 := if d1.ult b then 1#32 else 0#32
    let d2 := d1 - b
    (b2 + b1).toNat ≤ 2 ∧
    (d2.toNat : Int) - 2 ^ 32 * ((b2 + b1).toNat : Int) =
      (a.toNat : Int) - (b.toNat : Int) - (bor.toNat : Int) := by
  dsimp only
  have h1 := bv32_sub_borrow_eq a bor
  have h2 := bv32_sub_borrow_eq (a - bor) b
  have hb1 : (if a.ult bor then (1#32 : BitVec 32) else 0#32).toNat =
      if a.ult bor then 1 else 0 := by split <;> rfl
  have hb2 : (if (a - bor).ult b then (1#32 : BitVec 32) else 0#32).toNat =
      if (a - bor).ult b then 1 else 0 := by split <;> rfl
  have hsum : ((if (a - bor).ult b then (1#32 : BitVec 32) else 0#32) +
      (if a.ult bor then 1#32 else 0#32)).toNat =
      (if a.ult bor then 1 else 0) + (if (a - bor).ult b then 1 else 0) := by
    rw [BitVec.toNat_add, hb1, hb2]
    split <;> split <;> decide
  refine ⟨by rw [hsum]; split <;> split <;> omega, ?_⟩
  rw [hsum]
  cases hu1 : a.ult bor <;> cases hu2 : (a - bor).ult b <;>
    simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega

private theorem bv32_shl1_or_bit (x b : BitVec 32) (hx : x.toNat < 2 ^ 31) (hb : b.toNat ≤ 1) :
    ((x <<< 1) ||| b).toNat = 2 * x.toNat + b.toNat := by
  have h1 : (x <<< 1).toNat = 2 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hand : (x <<< 1) &&& b = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    cases i with
    | zero => simp
    | succ k =>
      have hb0 : b.getLsbD (k + 1) = false := by
        simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hge2 : 2 ≤ 2 ^ (k + 1) := by
          have := Nat.one_le_two_pow (n := k)
          rw [Nat.pow_succ]
          omega
        have hdiv : b.toNat / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      simp [hb0]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, h1]
  omega

private theorem bv32_msb_lo_false :
    ∀ i : Fin 31, (0x80000000#32 : BitVec 32).getLsbD i.val = false := by decide

private theorem bv32_or_msb (d : BitVec 32) :
    (0x80000000#32 ||| d).toNat = d.toNat + (1 - d.toNat / 2 ^ 31) * 2 ^ 31 := by
  have hd := d.isLt
  have hms : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := rfl
  by_cases hlt : d.toNat < 2 ^ 31
  · have hq : d.toNat / 2 ^ 31 = 0 := Nat.div_eq_of_lt hlt
    have hand : 0x80000000#32 &&& d = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h31 : i = 31
      · subst h31
        have : d.getLsbD 31 = false := by
          simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hq]
          rfl
        simpa [BitVec.getLsbD_eq_getElem] using this
      · simp [bv32_msb_lo_false ⟨i, by omega⟩]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hms, hq]
    omega
  · have hq : d.toNat / 2 ^ 31 = 1 := by omega
    have heq : 0x80000000#32 ||| d = d := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_or]
      by_cases h31 : i = 31
      · subst h31
        have : d.getLsbD 31 = true := by
          simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hq]
          rfl
        simp [this]
      · simp [bv32_msb_lo_false ⟨i, by omega⟩]
    rw [heq, hq]
    omega

private theorem pow255_mod_p25519 : 2 ^ 255 % p25519 = 19 := by
  unfold p25519
  decide

private theorem pow256_mod_p25519 : 2 ^ 256 % p25519 = 38 := by
  unfold p25519
  decide

private theorem p25519_eq_sub : (p25519 : Int) = (2 ^ 255 : Int) - 19 := by
  unfold p25519
  decide

/-! ## 2. Single-Pass Pre-Fold Addition (`pfAdd8`) & Subtraction (`pfSub8`) -/

def pfAddStepA (a b cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s1 := a + b
  let c1 : BitVec 32 := if s1.ult b then 1#32 else 0#32
  let s2 := s1 + cin
  let c2 : BitVec 32 := if s2.ult cin then 1#32 else 0#32
  (s2, c2 + c1)

def pfAddStepB (a b cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s1 := a + cin
  let c1 : BitVec 32 := if s1.ult cin then 1#32 else 0#32
  let s2 := s1 + b
  let c2 : BitVec 32 := if s2.ult b then 1#32 else 0#32
  (s2, c2 + c1)

/-- Exact BitVec model of `fe_add_x16`, `fe_add_x18`, and `fe_add_x19`. -/
def pfAdd8 (a b : List (BitVec 32)) : List (BitVec 32) :=
  match a, b with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    let s7 := a7 + b7
    let c7 : BitVec 32 := if s7.ult b7 then 1#32 else 0#32
    let top := (c7 <<< 1) ||| s7.ushiftRight 31
    let hi7 := (s7 <<< 1).ushiftRight 1
    let c0 := top * 19#32
    let (r0, k1) := pfAddStepA a0 b0 c0
    let (r1, k2) := pfAddStepB a1 b1 k1
    let (r2, k3) := pfAddStepA a2 b2 k2
    let (r3, k4) := pfAddStepB a3 b3 k3
    let (r4, k5) := pfAddStepA a4 b4 k4
    let (r5, k6) := pfAddStepB a5 b5 k5
    let (r6, k7) := pfAddStepA a6 b6 k6
    [r0, r1, r2, r3, r4, r5, r6, hi7 + k7]
  | _, _ => []

private theorem pfAdd_top_arith (a7 b7 : BitVec 32) :
    let s7 := a7 + b7
    let c7 : BitVec 32 := if s7.ult b7 then 1#32 else 0#32
    let top := (c7 <<< 1) ||| s7.ushiftRight 31
    let hi7 := (s7 <<< 1).ushiftRight 1
    top.toNat ≤ 3 ∧ (top * 19#32).toNat = 19 * top.toNat ∧
    hi7.toNat < 2 ^ 31 ∧
    hi7.toNat + 2 ^ 31 * top.toNat = a7.toNat + b7.toNat := by
  dsimp only
  have hc := bv32_add_carry_eq a7 b7
  have hs7 := (a7 + b7).isLt
  have hsr : ((a7 + b7).ushiftRight 31).toNat = (a7 + b7).toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhi : (((a7 + b7) <<< 1).ushiftRight 1).toNat = (a7 + b7).toNat % 2 ^ 31 := by
    have h1 : ((a7 + b7) <<< 1).toNat = ((a7 + b7).toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : (((a7 + b7) <<< 1).ushiftRight 1).toNat = ((a7 + b7) <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]
    omega
  have hc7 : (if (a7 + b7).ult b7 then (1#32 : BitVec 32) else 0#32).toNat =
      if (a7 + b7).ult b7 then 1 else 0 := by split <;> rfl
  have htop : (((if (a7 + b7).ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) |||
      (a7 + b7).ushiftRight 31).toNat =
      2 * (if (a7 + b7).ult b7 then 1 else 0) + (a7 + b7).toNat / 2 ^ 31 := by
    rw [bv32_shl1_or_bit _ _ (by rw [hc7]; split <;> decide) (by rw [hsr]; omega), hc7, hsr]
  refine ⟨by rw [htop]; split <;> omega, ?_, by omega, ?_⟩
  · simp only [BitVec.toNat_mul, htop, show (19#32 : BitVec 32).toNat = 19 from rfl]
    split <;> omega
  · rw [hhi, htop]
    cases hu : (a7 + b7).ult b7 <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;> omega

theorem pfAdd8_mod {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (pfAdd8 a b).length = 8 ∧
    limbs32Val (pfAdd8 a b) % p25519 = (limbs32Val a + limbs32Val b) % p25519 := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hb
  unfold pfAdd8
  dsimp only
  have ⟨htLe, hmul19, hhiLt, htopEq⟩ := pfAdd_top_arith a7 b7
  generalize htopDef : (((if (a7 + b7).ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) |||
    (a7 + b7).ushiftRight 31) = top at htLe hmul19 htopEq ⊢
  generalize hhiDef : (((a7 + b7) <<< 1).ushiftRight 1) = hi7 at hhiLt htopEq ⊢
  have h0 := bv32_add3_step a0 b0 (top * 19#32)
  generalize hr0 : (pfAddStepA a0 b0 (top * 19#32)).1 = r0
  generalize hk1 : (pfAddStepA a0 b0 (top * 19#32)).2 = k1
  have h0' : r0.toNat + 2 ^ 32 * k1.toNat = a0.toNat + b0.toNat + 19 * top.toNat ∧ k1.toNat ≤
    2 := by
    rw [← hr0, ← hk1]
    exact ⟨by simpa [pfAddStepA, hmul19] using h0.2.2, by simpa [pfAddStepA] using h0.2.1⟩
  have h1 := bv32_add3_step_comm a1 b1 k1
  generalize hr1 : (pfAddStepB a1 b1 k1).1 = r1
  generalize hk2 : (pfAddStepB a1 b1 k1).2 = k2
  have h1' : r1.toNat + 2 ^ 32 * k2.toNat = a1.toNat + b1.toNat + k1.toNat ∧ k2.toNat ≤ 2 := by
    rw [← hr1, ← hk2]
    exact ⟨h1.2.2, h1.2.1⟩
  have h2 := bv32_add3_step a2 b2 k2
  generalize hr2 : (pfAddStepA a2 b2 k2).1 = r2
  generalize hk3 : (pfAddStepA a2 b2 k2).2 = k3
  have h2' : r2.toNat + 2 ^ 32 * k3.toNat = a2.toNat + b2.toNat + k2.toNat ∧ k3.toNat ≤ 2 := by
    rw [← hr2, ← hk3]
    exact ⟨h2.2.2, h2.2.1⟩
  have h3 := bv32_add3_step_comm a3 b3 k3
  generalize hr3 : (pfAddStepB a3 b3 k3).1 = r3
  generalize hk4 : (pfAddStepB a3 b3 k3).2 = k4
  have h3' : r3.toNat + 2 ^ 32 * k4.toNat = a3.toNat + b3.toNat + k3.toNat ∧ k4.toNat ≤ 2 := by
    rw [← hr3, ← hk4]
    exact ⟨h3.2.2, h3.2.1⟩
  have h4 := bv32_add3_step a4 b4 k4
  generalize hr4 : (pfAddStepA a4 b4 k4).1 = r4
  generalize hk5 : (pfAddStepA a4 b4 k4).2 = k5
  have h4' : r4.toNat + 2 ^ 32 * k5.toNat = a4.toNat + b4.toNat + k4.toNat ∧ k5.toNat ≤ 2 := by
    rw [← hr4, ← hk5]
    exact ⟨h4.2.2, h4.2.1⟩
  have h5 := bv32_add3_step_comm a5 b5 k5
  generalize hr5 : (pfAddStepB a5 b5 k5).1 = r5
  generalize hk6 : (pfAddStepB a5 b5 k5).2 = k6
  have h5' : r5.toNat + 2 ^ 32 * k6.toNat = a5.toNat + b5.toNat + k5.toNat ∧ k6.toNat ≤ 2 := by
    rw [← hr5, ← hk6]
    exact ⟨h5.2.2, h5.2.1⟩
  have h6 := bv32_add3_step a6 b6 k6
  generalize hr6 : (pfAddStepA a6 b6 k6).1 = r6
  generalize hk7 : (pfAddStepA a6 b6 k6).2 = k7
  have h6' : r6.toNat + 2 ^ 32 * k7.toNat = a6.toNat + b6.toNat + k6.toNat ∧ k7.toNat ≤ 2 := by
    rw [← hr6, ← hk7]
    exact ⟨h6.2.2, h6.2.1⟩
  have h7toNat : (hi7 + k7).toNat = hi7.toNat + k7.toNat := by
    simp only [BitVec.toNat_add]
    omega
  refine ⟨rfl, ?_⟩
  have heq : limbs32Val [r0, r1, r2, r3, r4, r5, r6, hi7 + k7] + p25519 * top.toNat =
      limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] + limbs32Val [b0, b1, b2, b3, b4, b5, b6,
        b7] := by
    simp only [limbs32Val, h7toNat, p25519]
    omega
  have hmod := congrArg (· % p25519) heq
  simpa [Nat.add_mul_mod_self_left] using hmod

def pfSubStep (a b bor : BitVec 32) : BitVec 32 × BitVec 32 :=
  let b1 : BitVec 32 := if a.ult bor then 1#32 else 0#32
  let d1 := a - bor
  let b2 : BitVec 32 := if d1.ult b then 1#32 else 0#32
  (d1 - b, b2 + b1)

/-- Exact BitVec model of `fe_sub`, `fe_sub_x17_a_push_x19`, `fe_sub_x18_b`, `fe_sub_x19_a`. -/
def pfSub8 (a b : List (BitVec 32)) : List (BitVec 32) :=
  match a, b with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    let br : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let k := (br <<< 1) - d7.ushiftRight 31 + 1#32
    let bor0 := k * 19#32
    let hi7 := 0x80000000#32 ||| d7
    let (r0, bor1) := pfSubStep a0 b0 bor0
    let (r1, bor2) := pfSubStep a1 b1 bor1
    let (r2, bor3) := pfSubStep a2 b2 bor2
    let (r3, bor4) := pfSubStep a3 b3 bor3
    let (r4, bor5) := pfSubStep a4 b4 bor4
    let (r5, bor6) := pfSubStep a5 b5 bor5
    let (r6, bor7) := pfSubStep a6 b6 bor6
    [r0, r1, r2, r3, r4, r5, r6, hi7 - bor7]
  | _, _ => []

private theorem pfSub_top_arith (a7 b7 : BitVec 32) :
    let br : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let k := (br <<< 1) - d7.ushiftRight 31 + 1#32
    let hi7 := 0x80000000#32 ||| d7
    k.toNat ≤ 3 ∧ (k * 19#32).toNat = 19 * k.toNat ∧
    2 ^ 31 ≤ hi7.toNat ∧
    (hi7.toNat : Int) = (a7.toNat : Int) - (b7.toNat : Int) + 2 ^ 31 * (k.toNat : Int) := by
  dsimp only
  have hsub := bv32_sub_borrow_eq a7 b7
  have hd7 := (a7 - b7).isLt
  have hsr : ((a7 - b7).ushiftRight 31).toNat = (a7 - b7).toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhi := bv32_or_msb (a7 - b7)
  have hk : (((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) -
      (a7 - b7).ushiftRight 31 + 1#32).toNat =
      2 * (if a7.ult b7 then 1 else 0) + 1 - (a7 - b7).toNat / 2 ^ 31 := by
    have hbit : (a7 - b7).toNat / 2 ^ 31 = 0 ∨ (a7 - b7).toNat / 2 ^ 31 = 1 := by omega
    cases hult : a7.ult b7 <;> rcases hbit with hb | hb
    all_goals
      have hsrEq : (a7 - b7).ushiftRight 31 = BitVec.ofNat 32 ((a7 - b7).toNat / 2 ^ 31) := by
        apply BitVec.eq_of_toNat_eq
        rw [hsr, BitVec.toNat_ofNat]
        omega
      rw [hsrEq, hb]
      decide
  refine ⟨by rw [hk]; split <;> omega, ?_, by rw [hhi]; omega, ?_⟩
  · simp only [BitVec.toNat_mul, hk, show (19#32 : BitVec 32).toNat = 19 from rfl]
    split <;> omega
  · rw [hhi, hk]
    cases hu : a7.ult b7 <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsub ⊢ <;> omega

theorem pfSub8_mod {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (pfSub8 a b).length = 8 ∧
    ((limbs32Val (pfSub8 a b) : Int) % (p25519 : Int)) =
      ((limbs32Val a : Int) - (limbs32Val b : Int)) % (p25519 : Int) := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hb
  unfold pfSub8
  dsimp only
  have ⟨hkLe, hmul19, hhiGe, htopEq⟩ := pfSub_top_arith a7 b7
  generalize hkDef : (((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) -
    (a7 - b7).ushiftRight 31 + 1#32) = k at hkLe hmul19 htopEq ⊢
  generalize hhiDef : (0x80000000#32 ||| (a7 - b7)) = hi7 at hhiGe htopEq ⊢
  have h0 := bv32_sub3_step a0 b0 (k * 19#32)
  generalize hr0 : (pfSubStep a0 b0 (k * 19#32)).1 = r0
  generalize hbor1 : (pfSubStep a0 b0 (k * 19#32)).2 = bor1
  have h0' : (r0.toNat : Int) - 2 ^ 32 * (bor1.toNat : Int) =
      (a0.toNat : Int) - (b0.toNat : Int) - 19 * (k.toNat : Int) ∧ bor1.toNat ≤ 2 := by
    rw [← hr0, ← hbor1]
    exact ⟨by simpa [pfSubStep, hmul19] using h0.2, by simpa [pfSubStep] using h0.1⟩
  have h1 := bv32_sub3_step a1 b1 bor1
  generalize hr1 : (pfSubStep a1 b1 bor1).1 = r1
  generalize hbor2 : (pfSubStep a1 b1 bor1).2 = bor2
  have h1' : (r1.toNat : Int) - 2 ^ 32 * (bor2.toNat : Int) =
      (a1.toNat : Int) - (b1.toNat : Int) - (bor1.toNat : Int) ∧ bor2.toNat ≤ 2 := by
    rw [← hr1, ← hbor2]
    exact ⟨h1.2, h1.1⟩
  have h2 := bv32_sub3_step a2 b2 bor2
  generalize hr2 : (pfSubStep a2 b2 bor2).1 = r2
  generalize hbor3 : (pfSubStep a2 b2 bor2).2 = bor3
  have h2' : (r2.toNat : Int) - 2 ^ 32 * (bor3.toNat : Int) =
      (a2.toNat : Int) - (b2.toNat : Int) - (bor2.toNat : Int) ∧ bor3.toNat ≤ 2 := by
    rw [← hr2, ← hbor3]
    exact ⟨h2.2, h2.1⟩
  have h3 := bv32_sub3_step a3 b3 bor3
  generalize hr3 : (pfSubStep a3 b3 bor3).1 = r3
  generalize hbor4 : (pfSubStep a3 b3 bor3).2 = bor4
  have h3' : (r3.toNat : Int) - 2 ^ 32 * (bor4.toNat : Int) =
      (a3.toNat : Int) - (b3.toNat : Int) - (bor3.toNat : Int) ∧ bor4.toNat ≤ 2 := by
    rw [← hr3, ← hbor4]
    exact ⟨h3.2, h3.1⟩
  have h4 := bv32_sub3_step a4 b4 bor4
  generalize hr4 : (pfSubStep a4 b4 bor4).1 = r4
  generalize hbor5 : (pfSubStep a4 b4 bor4).2 = bor5
  have h4' : (r4.toNat : Int) - 2 ^ 32 * (bor5.toNat : Int) =
      (a4.toNat : Int) - (b4.toNat : Int) - (bor4.toNat : Int) ∧ bor5.toNat ≤ 2 := by
    rw [← hr4, ← hbor5]
    exact ⟨h4.2, h4.1⟩
  have h5 := bv32_sub3_step a5 b5 bor5
  generalize hr5 : (pfSubStep a5 b5 bor5).1 = r5
  generalize hbor6 : (pfSubStep a5 b5 bor5).2 = bor6
  have h5' : (r5.toNat : Int) - 2 ^ 32 * (bor6.toNat : Int) =
      (a5.toNat : Int) - (b5.toNat : Int) - (bor5.toNat : Int) ∧ bor6.toNat ≤ 2 := by
    rw [← hr5, ← hbor6]
    exact ⟨h5.2, h5.1⟩
  have h6 := bv32_sub3_step a6 b6 bor6
  generalize hr6 : (pfSubStep a6 b6 bor6).1 = r6
  generalize hbor7 : (pfSubStep a6 b6 bor6).2 = bor7
  have h6' : (r6.toNat : Int) - 2 ^ 32 * (bor7.toNat : Int) =
      (a6.toNat : Int) - (b6.toNat : Int) - (bor6.toNat : Int) ∧ bor7.toNat ≤ 2 := by
    rw [← hr6, ← hbor7]
    exact ⟨h6.2, h6.1⟩
  have h7toNat : ((hi7 - bor7).toNat : Int) = (hi7.toNat : Int) - (bor7.toNat : Int) := by
    simp only [BitVec.toNat_sub]
    have := hi7.isLt
    omega
  refine ⟨rfl, ?_⟩
  have heq : (limbs32Val [r0, r1, r2, r3, r4, r5, r6, hi7 - bor7] : Int) =
      (limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] : Int) -
        (limbs32Val [b0, b1, b2, b3, b4, b5, b6, b7] : Int) + (p25519 : Int) * (k.toNat : Int) := by
    simp only [limbs32Val, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, h7toNat,
      p25519_eq_sub]
    omega
  rw [heq, Int.add_mul_emod_self_left]

/-! ## 3. Single-Pass Pre-Fold `fe_madd_a24` (`aa + 121665 * e mod p25519`) -/

def maddA24Step (ei aai cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s0 : BitVec 32 := 121665#32
  let pLo := ei * s0
  let pHi := bv32Mulhu ei s0
  let sum1 := aai + pLo
  let c1 : BitVec 32 := if sum1.ult pLo then 1#32 else 0#32
  let sum2 := sum1 + cin
  let c2 : BitVec 32 := if sum2.ult cin then 1#32 else 0#32
  (sum2, c2 + (pHi + c1))

/-- Exact BitVec model of C1's `fe_madd_a24` (`aa + 121665 * e mod p25519`). -/
def maddA24_8 (e aa : List (BitVec 32)) : List (BitVec 32) :=
  match e, aa with
  | [e0, e1, e2, e3, e4, e5, e6, e7], [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let s0 : BitVec 32 := 121665#32
    let pLo := e7 * s0
    let pHi := bv32Mulhu e7 s0
    let s7 := a7 + pLo
    let c7 : BitVec 32 := if s7.ult pLo then 1#32 else 0#32
    let top := ((pHi + c7) <<< 1) ||| s7.ushiftRight 31
    let gp := (s7 <<< 1).ushiftRight 1
    let c0 := top * 19#32
    let (r0, k1) := maddA24Step e0 a0 c0
    let (r1, k2) := maddA24Step e1 a1 k1
    let (r2, k3) := maddA24Step e2 a2 k2
    let (r3, k4) := maddA24Step e3 a3 k3
    let (r4, k5) := maddA24Step e4 a4 k4
    let (r5, k6) := maddA24Step e5 a5 k5
    let (r6, k7) := maddA24Step e6 a6 k6
    [r0, r1, r2, r3, r4, r5, r6, gp + k7]
  | _, _ => []

private theorem maddA24Step_exact (ei aai cin : BitVec 32) :
    (maddA24Step ei aai cin).2.toNat ≤ 121667 ∧
    (maddA24Step ei aai cin).1.toNat + 2 ^ 32 * (maddA24Step ei aai cin).2.toNat =
      aai.toNat + 121665 * ei.toNat + cin.toNat := by
  dsimp only [maddA24Step]
  have hm := bv32Mulhu_exact ei 121665#32
  rw [show (121665#32 : BitVec 32).toNat = 121665 from rfl] at hm
  have hei := ei.isLt
  have haai := aai.isLt
  have hpHi : (bv32Mulhu ei 121665#32).toNat < 121665 := by omega
  have h1 := bv32_add_carry_eq aai (ei * 121665#32)
  have h2 := bv32_add_carry_eq (aai + ei * 121665#32) cin
  have hb1 : (if (aai + ei * 121665#32).ult (ei *
    121665#32) then (1#32 : BitVec 32) else 0#32).toNat =
      if (aai + ei * 121665#32).ult (ei * 121665#32) then 1 else 0 := by split <;> rfl
  have hb2 : (if (aai + ei * 121665#32 + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if (aai + ei * 121665#32 + cin).ult cin then 1 else 0 := by split <;> rfl
  have hcout : ((if (aai + ei * 121665#32 + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      (bv32Mulhu ei 121665#32 +
        if (aai + ei * 121665#32).ult (ei * 121665#32) then 1#32 else 0#32)).toNat =
      (bv32Mulhu ei 121665#32).toNat +
        (if (aai + ei * 121665#32).ult (ei * 121665#32) then 1 else 0) +
        (if (aai + ei * 121665#32 + cin).ult cin then 1 else 0) := by
    simp only [BitVec.toNat_add, hb1, hb2]
    split <;> split <;> omega
  refine ⟨by rw [hcout]; split <;> split <;> omega, ?_⟩
  rw [hcout]
  omega

private theorem maddA24_top_arith (e7 a7 : BitVec 32) :
    let pLo := e7 * 121665#32
    let pHi := bv32Mulhu e7 121665#32
    let s7 := a7 + pLo
    let c7 : BitVec 32 := if s7.ult pLo then 1#32 else 0#32
    let top := ((pHi + c7) <<< 1) ||| s7.ushiftRight 31
    let gp := (s7 <<< 1).ushiftRight 1
    top.toNat ≤ 243331 ∧ (top * 19#32).toNat = 19 * top.toNat ∧
    gp.toNat < 2 ^ 31 ∧
    gp.toNat + 2 ^ 31 * top.toNat = a7.toNat + 121665 * e7.toNat := by
  dsimp only
  have hm := bv32Mulhu_exact e7 121665#32
  rw [show (121665#32 : BitVec 32).toNat = 121665 from rfl] at hm
  have hc := bv32_add_carry_eq a7 (e7 * 121665#32)
  have he7 := e7.isLt
  have hs7 := (a7 + e7 * 121665#32).isLt
  have hpHi : (bv32Mulhu e7 121665#32).toNat < 121665 := by omega
  have hb1 : (if (a7 + e7 * 121665#32).ult (e7 *
    121665#32) then (1#32 : BitVec 32) else 0#32).toNat =
      if (a7 + e7 * 121665#32).ult (e7 * 121665#32) then 1 else 0 := by split <;> rfl
  have hpc : (bv32Mulhu e7 121665#32 +
      if (a7 + e7 * 121665#32).ult (e7 * 121665#32) then 1#32 else 0#32).toNat =
      (bv32Mulhu e7 121665#32).toNat +
        (if (a7 + e7 * 121665#32).ult (e7 * 121665#32) then 1 else 0) := by
    rw [BitVec.toNat_add, hb1]
    split <;> omega
  have hsr : ((a7 + e7 * 121665#32).ushiftRight 31).toNat =
      (a7 + e7 * 121665#32).toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hgp : (((a7 + e7 * 121665#32) <<< 1).ushiftRight 1).toNat =
      (a7 + e7 * 121665#32).toNat % 2 ^ 31 := by
    have h1 : ((a7 + e7 * 121665#32) <<< 1).toNat = ((a7 + e7 * 121665#32).toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : (((a7 + e7 * 121665#32) <<< 1).ushiftRight 1).toNat =
        ((a7 + e7 * 121665#32) <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]
    omega
  have htop : (((bv32Mulhu e7 121665#32 +
      if (a7 + e7 * 121665#32).ult (e7 * 121665#32) then 1#32 else 0#32) <<< 1) |||
      (a7 + e7 * 121665#32).ushiftRight 31).toNat =
      2 * ((bv32Mulhu e7 121665#32).toNat +
        if (a7 + e7 * 121665#32).ult (e7 * 121665#32) then 1 else 0) +
        (a7 + e7 * 121665#32).toNat / 2 ^ 31 := by
    rw [bv32_shl1_or_bit _ _ (by rw [hpc]; cases (a7 + e7 * 121665#32).ult (e7 * 121665#32) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega) (by rw [hsr]; omega), hpc, hsr]
  refine ⟨by rw [htop]; split <;> omega, ?_, by omega, ?_⟩
  · simp only [BitVec.toNat_mul, htop, show (19#32 : BitVec 32).toNat = 19 from rfl]
    split <;> omega
  · rw [hgp, htop]
    cases hu : (a7 + e7 * 121665#32).ult (e7 * 121665#32) <;>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;> omega

theorem maddA24_8_mod {e aa : List (BitVec 32)} (he : e.length = 8) (haa : aa.length = 8) :
    (maddA24_8 e aa).length = 8 ∧
    limbs32Val (maddA24_8 e aa) % p25519 = (limbs32Val aa + 121665 * limbs32Val e) % p25519 := by
  rcases e with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, _ | ⟨e7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases he
  rcases aa with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases haa
  unfold maddA24_8
  dsimp only
  have ⟨htLe, hmul19, hgpLt, htopEq⟩ := maddA24_top_arith e7 a7
  generalize htopDef : (((bv32Mulhu e7 121665#32 +
    if (a7 + e7 * 121665#32).ult (e7 * 121665#32) then 1#32 else 0#32) <<< 1) |||
    (a7 + e7 * 121665#32).ushiftRight 31) = top at htLe hmul19 htopEq ⊢
  generalize hgpDef : (((a7 + e7 * 121665#32) <<< 1).ushiftRight 1) = gp at hgpLt htopEq ⊢
  have h0 := maddA24Step_exact e0 a0 (top * 19#32)
  generalize hr0 : (maddA24Step e0 a0 (top * 19#32)).1 = r0
  generalize hk1 : (maddA24Step e0 a0 (top * 19#32)).2 = k1
  rw [hr0, hk1, hmul19] at h0
  have h1 := maddA24Step_exact e1 a1 k1
  generalize hr1 : (maddA24Step e1 a1 k1).1 = r1
  generalize hk2 : (maddA24Step e1 a1 k1).2 = k2
  rw [hr1, hk2] at h1
  have h2 := maddA24Step_exact e2 a2 k2
  generalize hr2 : (maddA24Step e2 a2 k2).1 = r2
  generalize hk3 : (maddA24Step e2 a2 k2).2 = k3
  rw [hr2, hk3] at h2
  have h3 := maddA24Step_exact e3 a3 k3
  generalize hr3 : (maddA24Step e3 a3 k3).1 = r3
  generalize hk4 : (maddA24Step e3 a3 k3).2 = k4
  rw [hr3, hk4] at h3
  have h4 := maddA24Step_exact e4 a4 k4
  generalize hr4 : (maddA24Step e4 a4 k4).1 = r4
  generalize hk5 : (maddA24Step e4 a4 k4).2 = k5
  rw [hr4, hk5] at h4
  have h5 := maddA24Step_exact e5 a5 k5
  generalize hr5 : (maddA24Step e5 a5 k5).1 = r5
  generalize hk6 : (maddA24Step e5 a5 k5).2 = k6
  rw [hr5, hk6] at h5
  have h6 := maddA24Step_exact e6 a6 k6
  generalize hr6 : (maddA24Step e6 a6 k6).1 = r6
  generalize hk7 : (maddA24Step e6 a6 k6).2 = k7
  rw [hr6, hk7] at h6
  have h7toNat : (gp + k7).toNat = gp.toNat + k7.toNat := by
    simp only [BitVec.toNat_add]
    omega
  refine ⟨rfl, ?_⟩
  have heq : limbs32Val [r0, r1, r2, r3, r4, r5, r6, gp + k7] + p25519 * top.toNat =
      limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] +
        121665 * limbs32Val [e0, e1, e2, e3, e4, e5, e6, e7] := by
    simp only [limbs32Val, h7toNat, p25519]
    omega
  have hmod := congrArg (· % p25519) heq
  simpa [Nat.add_mul_mod_self_left] using hmod

/-! ## 4. Shared `.Lreduce512` (`reduce512_8`) -/

def red512Step (lo hi cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let pLo := hi * 38#32
  let pHi := bv32Mulhu hi 38#32
  let a5 := pLo + cin
  let c1 : BitVec 32 := if a5.ult cin then 1#32 else 0#32
  let a4 := lo + a5
  let c2 : BitVec 32 := if a4.ult a5 then 1#32 else 0#32
  (a4, c1 + pHi + c2)

/-- Exact BitVec model of `.Lreduce512` and `.Lred_stream_t` across all 4 cores. -/
def reduce512_8 (t : List (BitVec 32)) : List (BitVec 32) :=
  match t with
  | [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] =>
    let pLo := t15 * 38#32
    let pHi := bv32Mulhu t15 38#32
    let a4 := t7 + pLo
    let c0 : BitVec 32 := if a4.ult pLo then 1#32 else 0#32
    let top := ((pHi + c0) <<< 1) ||| a4.ushiftRight 31
    let a2 := (a4 <<< 1).ushiftRight 1
    let cin0 := top * 19#32
    let (r0, k1) := red512Step t0 t8 cin0
    let (r1, k2) := red512Step t1 t9 k1
    let (r2, k3) := red512Step t2 t10 k2
    let (r3, k4) := red512Step t3 t11 k3
    let (r4, k5) := red512Step t4 t12 k4
    let (r5, k6) := red512Step t5 t13 k5
    let (r6, k7) := red512Step t6 t14 k6
    [r0, r1, r2, r3, r4, r5, r6, a2 + k7]
  | _ => []

private theorem red512Step_exact (lo hi cin : BitVec 32) :
    (red512Step lo hi cin).2.toNat ≤ 39 ∧
    (red512Step lo hi cin).1.toNat + 2 ^ 32 * (red512Step lo hi cin).2.toNat =
      lo.toNat + 38 * hi.toNat + cin.toNat := by
  dsimp only [red512Step]
  have hm := bv32Mulhu_exact hi 38#32
  rw [show (38#32 : BitVec 32).toNat = 38 from rfl] at hm
  have hhi := hi.isLt
  have hpHi : (bv32Mulhu hi 38#32).toNat < 38 := by omega
  have h1 := bv32_add_carry_eq (hi * 38#32) cin
  have h2 := bv32_add_carry_eq lo (hi * 38#32 + cin)
  have hb1 : (if (hi * 38#32 + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if (hi * 38#32 + cin).ult cin then 1 else 0 := by split <;> rfl
  have hb2 : (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 +
    cin) then (1#32 : BitVec 32) else 0#32).toNat =
      if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then 1 else 0 := by split <;> rfl
  have hcout : ((if (hi * 38#32 + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      bv32Mulhu hi 38#32 +
      (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then 1#32 else 0#32)).toNat =
      (bv32Mulhu hi 38#32).toNat +
        (if (hi * 38#32 + cin).ult cin then 1 else 0) +
        (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then 1 else 0) := by
    simp only [BitVec.toNat_add, hb1, hb2]
    split <;> split <;> omega
  refine ⟨by rw [hcout]; split <;> split <;> omega, ?_⟩
  rw [hcout]
  omega

private theorem red512_top_arith (t7 t15 : BitVec 32) :
    let pLo := t15 * 38#32
    let pHi := bv32Mulhu t15 38#32
    let a4 := t7 + pLo
    let c0 : BitVec 32 := if a4.ult pLo then 1#32 else 0#32
    let top := ((pHi + c0) <<< 1) ||| a4.ushiftRight 31
    let a2 := (a4 <<< 1).ushiftRight 1
    top.toNat ≤ 77 ∧ (top * 19#32).toNat = 19 * top.toNat ∧
    a2.toNat < 2 ^ 31 ∧
    a2.toNat + 2 ^ 31 * top.toNat = t7.toNat + 38 * t15.toNat := by
  dsimp only
  have hm := bv32Mulhu_exact t15 38#32
  rw [show (38#32 : BitVec 32).toNat = 38 from rfl] at hm
  have hc := bv32_add_carry_eq t7 (t15 * 38#32)
  have ht15 := t15.isLt
  have ha4 := (t7 + t15 * 38#32).isLt
  have hpHi : (bv32Mulhu t15 38#32).toNat < 38 := by omega
  have hb1 : (if (t7 + t15 * 38#32).ult (t15 * 38#32) then (1#32 : BitVec 32) else 0#32).toNat =
      if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1 else 0 := by split <;> rfl
  have hpc : (bv32Mulhu t15 38#32 +
      if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32).toNat =
      (bv32Mulhu t15 38#32).toNat +
        (if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1 else 0) := by
    rw [BitVec.toNat_add, hb1]
    split <;> omega
  have hsr : ((t7 + t15 * 38#32).ushiftRight 31).toNat = (t7 + t15 * 38#32).toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have ha2 : (((t7 + t15 * 38#32) <<< 1).ushiftRight 1).toNat =
      (t7 + t15 * 38#32).toNat % 2 ^ 31 := by
    have h1 : ((t7 + t15 * 38#32) <<< 1).toNat = ((t7 + t15 * 38#32).toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : (((t7 + t15 * 38#32) <<< 1).ushiftRight 1).toNat =
        ((t7 + t15 * 38#32) <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]
    omega
  have htop : (((bv32Mulhu t15 38#32 +
      if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32) <<< 1) |||
      (t7 + t15 * 38#32).ushiftRight 31).toNat =
      2 * ((bv32Mulhu t15 38#32).toNat +
        if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1 else 0) +
        (t7 + t15 * 38#32).toNat / 2 ^ 31 := by
    rw [bv32_shl1_or_bit _ _ (by rw [hpc]; cases (t7 + t15 * 38#32).ult (t15 * 38#32) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega) (by rw [hsr]; omega), hpc, hsr]
  refine ⟨by rw [htop]; split <;> omega, ?_, by omega, ?_⟩
  · simp only [BitVec.toNat_mul, htop, show (19#32 : BitVec 32).toNat = 19 from rfl]
    split <;> omega
  · rw [ha2, htop]
    cases hu : (t7 + t15 * 38#32).ult (t15 * 38#32) <;>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;> omega

theorem reduce512_8_mod {t : List (BitVec 32)} (ht : t.length = 16) :
    (reduce512_8 t).length = 8 ∧
    limbs32Val (reduce512_8 t) % p25519 = limbs32Val t % p25519 := by
  rcases t with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7,
    _ | ⟨t8, _ | ⟨t9, _ | ⟨t10, _ | ⟨t11, _ | ⟨t12, _ | ⟨t13, _ | ⟨t14, _ | ⟨t15,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases ht
  unfold reduce512_8
  dsimp only
  have ⟨htLe, hmul19, ha2Lt, htopEq⟩ := red512_top_arith t7 t15
  generalize htopDef : (((bv32Mulhu t15 38#32 +
    if (t7 + t15 * 38#32).ult (t15 * 38#32) then 1#32 else 0#32) <<< 1) |||
    (t7 + t15 * 38#32).ushiftRight 31) = top at htLe hmul19 htopEq ⊢
  generalize ha2Def : (((t7 + t15 * 38#32) <<< 1).ushiftRight 1) = a2 at ha2Lt htopEq ⊢
  have h0 := red512Step_exact t0 t8 (top * 19#32)
  generalize hr0 : (red512Step t0 t8 (top * 19#32)).1 = r0
  generalize hk1 : (red512Step t0 t8 (top * 19#32)).2 = k1
  rw [hr0, hk1, hmul19] at h0
  have h1 := red512Step_exact t1 t9 k1
  generalize hr1 : (red512Step t1 t9 k1).1 = r1
  generalize hk2 : (red512Step t1 t9 k1).2 = k2
  rw [hr1, hk2] at h1
  have h2 := red512Step_exact t2 t10 k2
  generalize hr2 : (red512Step t2 t10 k2).1 = r2
  generalize hk3 : (red512Step t2 t10 k2).2 = k3
  rw [hr2, hk3] at h2
  have h3 := red512Step_exact t3 t11 k3
  generalize hr3 : (red512Step t3 t11 k3).1 = r3
  generalize hk4 : (red512Step t3 t11 k3).2 = k4
  rw [hr3, hk4] at h3
  have h4 := red512Step_exact t4 t12 k4
  generalize hr4 : (red512Step t4 t12 k4).1 = r4
  generalize hk5 : (red512Step t4 t12 k4).2 = k5
  rw [hr4, hk5] at h4
  have h5 := red512Step_exact t5 t13 k5
  generalize hr5 : (red512Step t5 t13 k5).1 = r5
  generalize hk6 : (red512Step t5 t13 k5).2 = k6
  rw [hr5, hk6] at h5
  have h6 := red512Step_exact t6 t14 k6
  generalize hr6 : (red512Step t6 t14 k6).1 = r6
  generalize hk7 : (red512Step t6 t14 k6).2 = k7
  rw [hr6, hk7] at h6
  have h7toNat : (a2 + k7).toNat = a2.toNat + k7.toNat := by
    simp only [BitVec.toNat_add]
    omega
  refine ⟨rfl, ?_⟩
  have hsplit : limbs32Val [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15] =
      limbs32Val [t0, t1, t2, t3, t4, t5, t6, t7] +
        2 ^ 256 * limbs32Val [t8, t9, t10, t11, t12, t13, t14, t15] := by
    simpa using limbs32Val_append [t0, t1, t2, t3, t4, t5, t6, t7]
      [t8, t9, t10, t11, t12, t13, t14, t15]
  have heq : limbs32Val [r0, r1, r2, r3, r4, r5, r6, a2 + k7] + p25519 * top.toNat =
      limbs32Val [t0, t1, t2, t3, t4, t5, t6, t7] +
        38 * limbs32Val [t8, t9, t10, t11, t12, t13, t14, t15] := by
    simp only [limbs32Val, h7toNat, p25519]
    omega
  rw [hsplit, Nat.add_mod, Nat.mul_mod (2 ^ 256), pow256_mod_p25519,
    show (38 : Nat) = 38 % p25519 by decide, ← Nat.mul_mod 38, ← Nat.add_mod, ← heq,
    Nat.add_mul_mod_self_left]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
