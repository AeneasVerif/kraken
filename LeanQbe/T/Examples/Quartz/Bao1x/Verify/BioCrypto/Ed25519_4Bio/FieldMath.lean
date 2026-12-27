/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.FeMulWin4Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SgUpdateDeMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath

/-!
# Shared Pure-BitVec Field & SafeGCD Arithmetic Foundations (`Ed25519_4Bio.FieldMath`)

Pure `BitVec 32` reference evaluators and exact mod-`p25519` / integer correctness proofs shared
across all 4 cores of `ed25519_4bio` (zero `Kraken` imports, zero `sorry`):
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

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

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
  rcases a with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  rcases b with _ | ⟨b0,
    _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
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
  have h0' : r0.toNat + 2 ^ 32 * k1.toNat = a0.toNat + b0.toNat + 19 * top.toNat ∧ k1.toNat ≤ 2 :=
    by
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
      limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] + limbs32Val [b0, b1, b2, b3, b4, b5, b6, b7] :=
        by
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
  rcases a with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  rcases b with _ | ⟨b0,
    _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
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
  have hb2 : (if (lo + (hi * 38#32 + cin)).ult (hi * 38#32 + cin) then (1#32 : BitVec 32)
    else 0#32).toNat =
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


/-! ## 1. 4-Limb Sliding-Window `win4Mul16` (All 4 Cores `fe_mul`) -/

def bv32WmacPP (ai bj wdst cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo0 := ai * bj
  let hi0 := bv32Mulhu ai bj
  let a3 := lo0 + cin
  let c1 : BitVec 32 := if a3.ult cin then 1#32 else 0#32
  let w' := wdst + a3
  let c2 : BitVec 32 := if w'.ult a3 then 1#32 else 0#32
  (w', hi0 + c1 + c2)

theorem bv32WmacPP_toNat (ai bj wdst cin : BitVec 32) :
    let (lo, cout) := bv32WmacPP ai bj wdst cin
    lo.toNat = (wmacPP ai.toNat bj.toNat wdst.toNat cin.toNat).1 ∧
    cout.toNat = (wmacPP ai.toNat bj.toNat wdst.toNat cin.toNat).2 := by
  have hm := bv32Mulhu_exact ai bj
  have h1 := bv32_add_carry_eq (ai * bj) cin
  have h2 := bv32_add_carry_eq wdst (ai * bj + cin)
  have hw := wmacPP_exact ai.toNat bj.toNat wdst.toNat cin.toNat ai.isLt bj.isLt wdst.isLt cin.isLt
  dsimp only [bv32WmacPP, wmacPP] at hw ⊢
  have hlo0 : (ai * bj).toNat = (ai.toNat * bj.toNat) % 2 ^ 32 := by simp [BitVec.toNat_mul]
  have hhi0 : (bv32Mulhu ai bj).toNat = (ai.toNat * bj.toNat) / 2 ^ 32 := by omega
  have ha3 : (ai * bj + cin).toNat = ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32 := by
    simp [BitVec.toNat_add, hlo0]
  have hc1 : ((ai * bj + cin).ult cin) =
      decide (((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32 < cin.toNat) := by
    simp [BitVec.ult, ha3]
  have hw' : (wdst + (ai * bj + cin)).toNat =
      (wdst.toNat + ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32) % 2 ^ 32 := by
    simp [BitVec.toNat_add, ha3]
  have hc2 : ((wdst + (ai * bj + cin)).ult (ai * bj + cin)) =
      decide ((wdst.toNat + ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32) % 2 ^ 32 <
        ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32) := by
    simp [BitVec.ult, hw', ha3]
  refine ⟨hw', ?_⟩
  have hb1 : (if (ai * bj + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32 < cin.toNat then 1 else 0 := by
    rw [hc1]
    split <;> simp_all
  have hb2 : (if (wdst + (ai * bj + cin)).ult (ai * bj + cin) then (1#32 : BitVec 32)
    else 0#32).toNat =
      if (wdst.toNat + ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32) % 2 ^ 32 <
        ((ai.toNat * bj.toNat) % 2 ^ 32 + cin.toNat) % 2 ^ 32 then 1 else 0 := by
    rw [hc2]
    split <;> simp_all
  rw [BitVec.toNat_add, BitVec.toNat_add, hhi0, hb1, hb2]
  have hlt := hw.2.1
  omega

theorem bv32WmacPP_exact (ai bj wdst cin : BitVec 32) :
    let (lo, cout) := bv32WmacPP ai bj wdst cin
    lo.toNat + 2 ^ 32 * cout.toNat = ai.toNat * bj.toNat + wdst.toNat + cin.toNat := by
  have ⟨h1, h2⟩ := bv32WmacPP_toNat ai bj wdst cin
  have hw := wmacPP_exact ai.toNat bj.toNat wdst.toNat cin.toNat ai.isLt bj.isLt wdst.isLt cin.isLt
  dsimp only [bv32WmacPP] at h1 h2 ⊢
  dsimp only at hw
  rw [h1, h2]
  exact hw.2.2

def bv32Win4Step (a0 a1 a2 a3 bj prev w0 w1 w2 w3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (out, c0) := bv32WmacPP a0 bj prev w0
  let (u0, c1) := bv32WmacPP a1 bj w1 c0
  let (u1, c2) := bv32WmacPP a2 bj w2 c1
  let (u2, u3) := bv32WmacPP a3 bj w3 c2
  (out, u0, u1, u2, u3)

def bv32Win4Pass (a0 a1 a2 a3 : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) →
    BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → List (BitVec 32)
  | [], _, w0, w1, w2, w3 => [w0, w1, w2, w3]
  | bj :: bs, prevs, w0, w1, w2, w3 =>
    let prev := prevs.headD 0#32
    let (out, u0, u1, u2, u3) := bv32Win4Step a0 a1 a2 a3 bj prev w0 w1 w2 w3
    out :: bv32Win4Pass a0 a1 a2 a3 bs prevs.tail u0 u1 u2 u3

/-- Exact BitVec model of `fe_mul` (`MUL_WIN4_B`, `MUL_WIN4_SH_PP`, `MUL_WIN4_B_FAST_J0_P2`). -/
def win4Mul16 (a b : List (BitVec 32)) : List (BitVec 32) :=
  match a with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let p1 := bv32Win4Pass a0 a1 a2 a3 b (List.replicate 8 0#32) 0#32 0#32 0#32 0#32
    let p2 := bv32Win4Pass a4 a5 a6 a7 b (p1.drop 4) 0#32 0#32 0#32 0#32
    p1.take 4 ++ p2
  | _ => []

private theorem evalLimbs32_map_toNat (xs : List (BitVec 32)) :
    evalLimbs32 (xs.map BitVec.toNat) = limbs32Val xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [evalLimbs32, limbs32Val, ih]

private theorem bv32Win4Pass_map_toNat (a0 a1 a2 a3 : BitVec 32) (bs prevs : List (BitVec 32))
    (w0 w1 w2 w3 : BitVec 32) :
    (bv32Win4Pass a0 a1 a2 a3 bs prevs w0 w1 w2 w3).map BitVec.toNat =
      win4Pass a0.toNat a1.toNat a2.toNat a3.toNat (bs.map BitVec.toNat) (prevs.map BitVec.toNat)
        w0.toNat w1.toNat w2.toNat w3.toNat := by
  induction bs generalizing prevs w0 w1 w2 w3 with
  | nil => rfl
  | cons bj bs ih =>
    have hprev : (prevs.headD 0#32).toNat = (prevs.map BitVec.toNat).headD 0 := by
      cases prevs <;> rfl
    have htail : prevs.tail.map BitVec.toNat = (prevs.map BitVec.toNat).tail := by
      cases prevs <;> rfl
    simp only [bv32Win4Pass, win4Pass, bv32Win4Step, win4Step, List.map_cons]
    have h0 := bv32WmacPP_toNat a0 bj (prevs.headD 0#32) w0
    rcases hp0 : bv32WmacPP a0 bj (prevs.headD 0#32) w0 with ⟨out, c0⟩
    rw [hp0] at h0
    have h1 := bv32WmacPP_toNat a1 bj w1 c0
    rcases hp1 : bv32WmacPP a1 bj w1 c0 with ⟨u0, c1⟩
    rw [hp1] at h1
    have h2 := bv32WmacPP_toNat a2 bj w2 c1
    rcases hp2 : bv32WmacPP a2 bj w2 c1 with ⟨u1, c2⟩
    rw [hp2] at h2
    have h3 := bv32WmacPP_toNat a3 bj w3 c2
    rcases hp3 : bv32WmacPP a3 bj w3 c2 with ⟨u2, u3⟩
    rw [hp3] at h3
    dsimp only at h0 h1 h2 h3 ⊢
    rw [← hprev, h0.1]
    congr 1
    rw [ih, htail, h1.1, h2.1, h3.1, h3.2, h2.2, h1.2, h0.2]

theorem win4Mul16_exact {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (win4Mul16 a b).length = 16 ∧
    limbs32Val (win4Mul16 a b) = limbs32Val a * limbs32Val b := by
  rcases a with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  have hm := feMulWin4Prod_correct ([a0, a1, a2, a3, a4, a5, a6, a7].map BitVec.toNat)
    (b.map BitVec.toNat) (by simp) (by simp [hb])
    (fun x hx => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact w.isLt)
    (fun x hx => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact w.isLt)
  have heq : (win4Mul16 [a0, a1, a2, a3, a4, a5, a6, a7] b).map BitVec.toNat =
      feMulWin4Prod ([a0, a1, a2, a3, a4, a5, a6, a7].map BitVec.toNat) (b.map BitVec.toNat) := by
    unfold win4Mul16 feMulWin4Prod
    simp only [List.map_append, List.map_take, List.map_drop, bv32Win4Pass_map_toNat]
    rfl
  refine ⟨by rw [← List.length_map BitVec.toNat, heq]; exact hm.1, ?_⟩
  rw [← evalLimbs32_map_toNat, heq, hm.2.2, evalLimbs32_map_toNat, evalLimbs32_map_toNat]

theorem feMul8_mod {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (reduce512_8 (win4Mul16 a b)).length = 8 ∧
    limbs32Val (reduce512_8 (win4Mul16 a b)) % p25519 =
      (limbs32Val a * limbs32Val b) % p25519 := by
  have ⟨hl, hv⟩ := win4Mul16_exact ha hb
  have ⟨hrl, hrv⟩ := reduce512_8_mod hl
  exact ⟨hrl, hrv.trans (by rw [hv])⟩

/-! ## 3. Canonical Field Reduction `feFreeze8` (C0 `fe_freeze`) & `cswap8` -/

def freezePass1 (xs : List (BitVec 32)) (cin : BitVec 32) : List (BitVec 32) × BitVec 32 :=
  match xs with
  | [] => ([], cin)
  | x :: rest =>
    let s := x + cin
    let c' : BitVec 32 := if s.ult cin then 1#32 else 0#32
    let (rs, cout) := freezePass1 rest c'
    (s :: rs, cout)

private theorem freezePass1_exact (xs : List (BitVec 32)) (cin : BitVec 32) :
    let (rs, cout) := freezePass1 xs cin
    rs.length = xs.length ∧ (xs ≠ [] → cout.toNat ≤ 1) ∧
    limbs32Val rs + 2 ^ (32 * xs.length) * cout.toNat = limbs32Val xs + cin.toNat := by
  induction xs generalizing cin with
  | nil => simp [freezePass1, limbs32Val]
  | cons x rest ih =>
    simp only [freezePass1]
    have h1 := bv32_add_carry_eq x cin
    have hc' : (if (x + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
        if (x + cin).ult cin then 1 else 0 := by split <;> rfl
    have hrec := ih (if (x + cin).ult cin then 1#32 else 0#32)
    rcases hfp : freezePass1 rest (if (x + cin).ult cin then 1#32 else 0#32) with ⟨rs, cout⟩
    rw [hfp] at hrec
    refine ⟨by simp [hrec.1], fun _ => ?_, ?_⟩
    · cases rest with
      | nil =>
        simp only [freezePass1, Prod.mk.injEq] at hfp
        rw [← hfp.2, hc']
        split <;> omega
      | cons _ _ => exact hrec.2.1 (by simp)
    · simp only [limbs32Val, List.length_cons]
      rw [show 32 * (rest.length + 1) = 32 + 32 * rest.length by omega, Nat.pow_add, Nat.mul_assoc]
      have := hrec.2.2
      rw [hc'] at this
      grind

/-- Exact BitVec model of C0's `fe_freeze`. -/
def feFreeze8 (a : List (BitVec 32)) : List (BitVec 32) :=
  match a with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let top := a7.ushiftRight 31
    let hi7 := (a7 <<< 1).ushiftRight 1
    let (p1lo, c1) := freezePass1 [a0, a1, a2, a3, a4, a5, a6] (top * 19#32)
    let p1 := p1lo ++ [hi7 + c1]
    let (p2raw, _) := freezePass1 p1 19#32
    let last := p2raw.getD 7 0#32
    let mask := last.sshiftRight 31
    let p2 := p2raw.take 7 ++ [(last <<< 1).ushiftRight 1]
    List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& mask)) p1 p2
  | _ => []

private theorem bv32_srai31_mask (x : BitVec 32) :
    x.sshiftRight 31 = if x.toNat < 2 ^ 31 then 0#32 else 0xffffffff#32 := by
  have hx := x.isLt
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, Int.shiftRight_eq_div_pow]
  split
  · have hlt : x.toNat < 2 ^ 31 := by omega
    simp only [hlt, ↓reduceIte, show (0#32 : BitVec 32).toInt = 0 from rfl]
    omega
  · have hge : ¬(x.toNat < 2 ^ 31) := by omega
    simp only [hge, ↓reduceIte, show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl]
    omega

private theorem zipWith_cmov_eq (xs ys : List (BitVec 32)) (hlen : xs.length = ys.length)
    (m : BitVec 32) (hm : m = 0#32 ∨ m = 0xffffffff#32) :
    List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& m)) xs ys =
      if m = 0#32 then xs else ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hhd : x ^^^ ((y ^^^ x) &&& m) = if m = 0#32 then x else y := by
        rcases hm with rfl | rfl <;> grind
      have htl := ih ys (by simpa using hlen)
      simp only [List.zipWith_cons_cons, hhd, htl]
      rcases hm with rfl | rfl <;> simp

theorem feFreeze8_exact {a : List (BitVec 32)} (ha : a.length = 8) :
    (feFreeze8 a).length = 8 ∧
    limbs32Val (feFreeze8 a) = limbs32Val a % p25519 := by
  rcases a with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  unfold feFreeze8
  dsimp only
  have ha7 := a7.isLt
  have htop : (a7.ushiftRight 31).toNat = a7.toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhi : ((a7 <<< 1).ushiftRight 1).toNat = a7.toNat % 2 ^ 31 := by
    have h1 : (a7 <<< 1).toNat = (a7.toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : ((a7 <<< 1).ushiftRight 1).toNat = (a7 <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]
    omega
  have hmul19 : (a7.ushiftRight 31 * 19#32).toNat = 19 * (a7.toNat / 2 ^ 31) := by
    rw [BitVec.toNat_mul, htop, show (19#32 : BitVec 32).toNat = 19 from rfl]
    omega
  have hp1 := freezePass1_exact [a0, a1, a2, a3, a4, a5, a6] (a7.ushiftRight 31 * 19#32)
  rcases hfp1 : freezePass1 [a0, a1, a2, a3, a4, a5, a6] (a7.ushiftRight 31 * 19#32) with ⟨p1lo, c1⟩
  rw [hfp1] at hp1
  dsimp only at hp1
  have hp1loLen : p1lo.length = 7 := by simpa using hp1.1
  have hc1 : c1.toNat ≤ 1 := hp1.2.1 (by simp)
  have h7p1 : (((a7 <<< 1).ushiftRight 1) + c1).toNat = a7.toNat % 2 ^ 31 + c1.toNat := by
    rw [BitVec.toNat_add, hhi]
    omega
  let p1 := p1lo ++ [(a7 <<< 1).ushiftRight 1 + c1]
  have hp1Len : p1.length = 8 := by simp [p1, hp1loLen]
  have hp1Val : limbs32Val p1 + p25519 * (a7.toNat / 2 ^ 31) =
      limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] := by
    have haSplit : limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] =
        limbs32Val [a0, a1, a2, a3, a4, a5, a6] + 2 ^ 224 * a7.toNat := by
      simp [limbs32Val]
      omega
    have hp1Split : limbs32Val p1 =
      limbs32Val p1lo + 2 ^ 224 * (((a7 <<< 1).ushiftRight 1) + c1).toNat := by
      rw [limbs32Val_append, hp1loLen]
      simp [limbs32Val]
    rw [hp1Split, haSplit, h7p1]
    have hloEq := hp1.2.2
    simp only [List.length_cons, List.length_nil] at hloEq
    rw [hmul19] at hloEq
    unfold p25519
    omega
  have hp1Bound : limbs32Val p1 < 2 ^ 255 + 2 ^ 224 := by
    have hloLt := X25519_1Bio.limbs32Val_lt_pow p1lo
    rw [hp1loLen] at hloLt
    have hp1Split : limbs32Val p1 =
      limbs32Val p1lo + 2 ^ 224 * (((a7 <<< 1).ushiftRight 1) + c1).toNat := by
      rw [limbs32Val_append, hp1loLen]
      simp [limbs32Val]
    rw [hp1Split, h7p1]
    omega
  have hp2 := freezePass1_exact p1 19#32
  rcases hfp2 : freezePass1 p1 19#32 with ⟨p2raw, c2⟩
  rw [hfp2] at hp2
  dsimp only at hp2
  have hp2RawLen : p2raw.length = 8 := by rw [hp2.1, hp1Len]
  have hc2zero : c2.toNat = 0 := by
    have h2eq := hp2.2.2
    rw [hp1Len, show (19#32 : BitVec 32).toNat = 19 from rfl] at h2eq
    change limbs32Val p2raw + 2 ^ 256 * c2.toNat = limbs32Val p1 + 19 at h2eq
    omega
  have hp2RawVal : limbs32Val p2raw = limbs32Val p1 + 19 := by
    have h2eq := hp2.2.2
    rw [hp1Len, hc2zero, show (19#32 : BitVec 32).toNat = 19 from rfl] at h2eq
    omega
  have hp2Split : p2raw = p2raw.take 7 ++ [p2raw.getD 7 0#32] := by
    rcases p2raw with _ | ⟨x0,
      _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try cases hp2RawLen
    rfl
  let last := p2raw.getD 7 0#32
  have hp2RawSplit : limbs32Val p2raw = limbs32Val (p2raw.take 7) + 2 ^ 224 * last.toNat := by
    conv => lhs; rw [hp2Split]
    rw [limbs32Val_append, List.length_take, hp2RawLen]
    simp [limbs32Val, last]
  have hlastLt : (p2raw.take 7).length = 7 := by simp [hp2RawLen]
  have htakeLt : limbs32Val (p2raw.take 7) < 2 ^ 224 := by
    simpa [hlastLt] using X25519_1Bio.limbs32Val_lt_pow (p2raw.take 7)
  have hlastStrip : ((last <<< 1).ushiftRight 1).toNat = last.toNat % 2 ^ 31 := by
    have h1 : (last <<< 1).toNat = (last.toNat * 2) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : ((last <<< 1).ushiftRight 1).toNat = (last <<< 1).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]
    have := last.isLt
    omega
  let p2 := p2raw.take 7 ++ [(last <<< 1).ushiftRight 1]
  have hp2Len : p2.length = 8 := by simp [p2, hlastLt]
  have hp2Val : limbs32Val p2 = limbs32Val (p2raw.take 7) + 2 ^ 224 * (last.toNat % 2 ^ 31) := by
    rw [limbs32Val_append, hlastLt]
    simp only [limbs32Val, Nat.mul_zero, Nat.add_zero, hlastStrip]
  have hmaskEq := bv32_srai31_mask last
  have hmaskOr : last.sshiftRight 31 = 0#32 ∨ last.sshiftRight 31 = 0xffffffff#32 := by
    rw [hmaskEq]
    split <;> simp
  have hzip := zipWith_cmov_eq p1 p2 (hp1Len.trans hp2Len.symm) (last.sshiftRight 31) hmaskOr
  change (List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& last.sshiftRight 31)) p1 p2).length = 8 ∧
    limbs32Val (List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& last.sshiftRight 31)) p1 p2) =
      limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] % p25519
  rw [hzip, hmaskEq]
  have hp1Mod : limbs32Val p1 % p25519 = limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] % p25519 := by
    rw [← hp1Val, Nat.add_mul_mod_self_left]
  by_cases hlt : last.toNat < 2 ^ 31
  · simp only [hlt, ↓reduceIte]
    have hp1LtP : limbs32Val p1 < p25519 := by
      unfold p25519
      omega
    exact ⟨hp1Len, (Nat.mod_eq_of_lt hp1LtP).symm.trans hp1Mod⟩
  · have hne : ¬((0xffffffff#32 : BitVec 32) = 0#32) := by decide
    simp only [hlt, ↓reduceIte, hne]
    have hp2Eq : limbs32Val p2 + p25519 = limbs32Val p1 := by
      have := last.isLt
      unfold p25519
      omega
    have hp2LtP : limbs32Val p2 < p25519 := by
      unfold p25519
      omega
    refine ⟨hp2Len, ?_⟩
    rw [← hp1Mod, ← hp2Eq, Nat.add_mod_right, Nat.mod_eq_of_lt hp2LtP]

/-- Constant-time 8-word conditional swap helper. -/
def cswap8 (mask : BitVec 32) (a b : List (BitVec 32)) : List (BitVec 32) :=
  List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& mask)) a b

theorem cswap8_eq {a b : List (BitVec 32)} (h : a.length = b.length) {mask : BitVec 32}
    (hm : mask = 0#32 ∨ mask = 0xffffffff#32) :
    cswap8 mask a b = if mask = 0#32 then a else b :=
  zipWith_cmov_eq a b h mask hm

/-! ## 5. Parallel 65-Cycle SafeGCD Limb-0 (`sgLimb0`, C1 & C2) -/

/-- Exact BitVec model of inline `sg_limb0` on C1 (`f_new[0]`) and C2 (`g_new[0]`). -/
def sgLimb0 (u v f0 f1 g0 g1 : BitVec 32) : BitVec 32 :=
  let a5a := u * f0
  let gpa := bv32Mulhsu u f0
  let a3a := v * g0
  let tpa := bv32Mulhsu v g0
  let a5b := a5a + a3a
  let gpb := gpa + tpa
  let c : BitVec 32 := if a5b.ult a3a then 1#32 else 0#32
  let lo := a5b.ushiftRight 30
  let gpc := gpb + c
  let hi := u * f1 + v * g1 + gpc
  (hi <<< 2) ||| lo

theorem bv32Mulhsu_exact (a b : BitVec 32) :
    ((a * b).toNat : Int) + 2 ^ 32 * (bv32Mulhsu a b).toInt = a.toInt * (b.toNat : Int) := by
  have ha := a.le_toInt
  have ha' := a.toInt_lt
  have hb := b.isLt
  have hmul : ((a.signExtend 64 * b.zeroExtend 64) : BitVec 64).toInt = a.toInt * (b.toNat : Int) :=
    by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
    have hz : (b.zeroExtend 64).toInt = (b.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
      split <;> omega
    rw [hz]
    have h1 : -(2 ^ 63 : Int) ≤ a.toInt * (b.toNat : Int) := by
      have h1a := Int.mul_le_mul_of_nonneg_right (by omega : -(2 ^ 31 : Int) ≤ a.toInt)
        (by omega : (0 : Int) ≤ (b.toNat : Int))
      have h1b := Int.mul_le_mul_of_nonneg_left (by omega : (b.toNat : Int) ≤ 2 ^ 32 - 1)
        (by decide : (0 : Int) ≤ (2 ^ 31 : Int))
      rw [Int.neg_mul] at h1a
      exact Int.le_trans (by omega : -(2 ^ 63 : Int) ≤ -((2 ^ 31 : Int) * (b.toNat : Int))) h1a
    have h2 : a.toInt * (b.toNat : Int) < (2 ^ 63 : Int) := by
      have h2a := Int.mul_le_mul_of_nonneg_right (by omega : a.toInt ≤ 2 ^ 31 - 1)
        (by omega : (0 : Int) ≤ (b.toNat : Int))
      have h2b := Int.mul_le_mul_of_nonneg_left (by omega : (b.toNat : Int) ≤ 2 ^ 32 - 1)
        (by decide : (0 : Int) ≤ (2 ^ 31 - 1 : Int))
      exact Int.lt_of_le_of_lt (Int.le_trans h2a h2b) (by decide)
    exact Int.bmod_eq_of_le h1 h2
  have hsplit : ∀ p : BitVec 64,
      ((p.toNat % 2 ^ 32 : Nat) : Int) + 2 ^ 32 * (p.extractLsb' 32 32).toInt = p.toInt := by
    intro p
    have hp := p.isLt
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : p.toNat / 2 ^ 32 < 2 ^ 32)]
    split <;> split <;> omega
  have hlo : (a * b).toNat = (a.signExtend 64 * b.zeroExtend 64).toNat % 2 ^ 32 := by
    have hse : (a.signExtend 64).toNat % 2 ^ 32 = a.toNat := by
      have h1 : (a.signExtend 64).setWidth 32 = a := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
        simp [hi, show i < 64 by omega]
      have h2 := congrArg BitVec.toNat h1
      simpa [BitVec.toNat_setWidth] using h2
    simp only [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩,
      Nat.mul_mod (a.signExtend 64).toNat _ (2 ^ 32), hse,
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hb,
      Nat.mul_mod a.toNat b.toNat (2 ^ 32), Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt hb]
  unfold bv32Mulhsu
  rw [hlo, hsplit, hmul]

private theorem sgLimb0_hS {u v f0 f1 g0 g1 p1 p2 h1 h2 lo c : Int}
    (hm1 : p1 + 2 ^ 32 * h1 = u * f0) (hm2 : p2 + 2 ^ 32 * h2 = v * g0)
    (hc : p1 + p2 = lo + 2 ^ 32 * c) :
    u * (f0 + 2 ^ 32 * f1) + v * (g0 + 2 ^ 32 * g1) =
      lo + 2 ^ 32 * (u * f1 + v * g1 + h1 + h2 + c) := by grind

private theorem sgLimb0_div62 {lo H : Int} (hlo0 : 0 ≤ lo) (hloLt : lo < 2 ^ 32)
    (hmod : lo % (2 ^ 30 : Int) = 0) :
    (lo + 2 ^ 32 * H) % (2 ^ 62 : Int) =
      (2 ^ 30 : Int) * (lo / (2 ^ 30 : Int) + 4 * (H % (2 ^ 30 : Int))) := by
  have hlo : lo = 2 ^ 30 * (lo / 2 ^ 30) := by
    have := Int.mul_ediv_add_emod lo (2 ^ 30); omega
  have hH : H = 2 ^ 30 * (H / 2 ^ 30) + H % 2 ^ 30 := (Int.mul_ediv_add_emod H (2 ^ 30)).symm
  have hrew : lo + 2 ^ 32 * H =
      2 ^ 30 * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30)) + 2 ^ 62 * (H / 2 ^ 30) := by
    conv => lhs; rw [hlo, hH]
    rw [Int.mul_add, ← Int.mul_assoc, show (2 ^ 32 : Int) * 2 ^ 30 = 2 ^ 62 by decide,
      show (2 ^ 32 : Int) = 2 ^ 30 * 4 by decide, Int.mul_assoc (2 ^ 30 : Int) 4,
      Int.add_comm (2 ^ 62 * _), ← Int.add_assoc, ← Int.mul_add]
  rw [hrew, Int.add_mul_emod_self_left]
  have h1 : 0 ≤ H % (2 ^ 30 : Int) := Int.emod_nonneg H (by decide)
  have h2 : H % (2 ^ 30 : Int) < 2 ^ 30 := Int.emod_lt_of_pos H (by decide)
  have h3 : 0 ≤ lo / (2 ^ 30 : Int) := Int.ediv_nonneg hlo0 (by decide)
  have h4 : lo / (2 ^ 30 : Int) < 4 := by
    have : 2 ^ 30 * (lo / 2 ^ 30) < 2 ^ 30 * 4 := by rw [← hlo]; exact hloLt
    exact Int.lt_of_mul_lt_mul_left this (by decide)
  have hb1 : 0 ≤ (2 ^ 30 : Int) * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30)) :=
    Int.mul_nonneg (by decide) (by omega)
  have hb2 : (2 ^ 30 : Int) * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30)) < 2 ^ 62 := by
    have : lo / (2 ^ 30 : Int) + 4 * (H % (2 ^ 30 : Int)) < 2 ^ 32 := by omega
    calc (2 ^ 30 : Int) * (lo / 2 ^ 30 + 4 * (H % 2 ^ 30))
        < 2 ^ 30 * 2 ^ 32 := Int.mul_lt_mul_of_pos_left this (by decide)
      _ = 2 ^ 62 := by decide
  exact Int.emod_eq_of_lt hb1 hb2

private theorem sgLimb0_mul_emod (q : Int) :
    ((2 ^ 30 : Int) * q) % (2 ^ 62 : Int) = (2 ^ 30 : Int) * (q % (2 ^ 32 : Int)) := by
  have hq : q = 2 ^ 32 * (q / 2 ^ 32) + q % 2 ^ 32 := (Int.mul_ediv_add_emod q (2 ^ 32)).symm
  have hrew : (2 ^ 30 : Int) * q = 2 ^ 30 * (q % 2 ^ 32) + 2 ^ 62 * (q / 2 ^ 32) := by
    conv => lhs; rw [hq]
    rw [Int.mul_add, ← Int.mul_assoc, show (2 ^ 30 : Int) * 2 ^ 32 = 2 ^ 62 by decide, Int.add_comm]
  rw [hrew, Int.add_mul_emod_self_left]
  have h1 : 0 ≤ q % (2 ^ 32 : Int) := Int.emod_nonneg q (by decide)
  have h2 : q % (2 ^ 32 : Int) < 2 ^ 32 := Int.emod_lt_of_pos q (by decide)
  have hb1 : 0 ≤ (2 ^ 30 : Int) * (q % 2 ^ 32) := Int.mul_nonneg (by decide) h1
  have hb2 : (2 ^ 30 : Int) * (q % 2 ^ 32) < 2 ^ 62 :=
    calc (2 ^ 30 : Int) * (q % 2 ^ 32)
        < 2 ^ 30 * 2 ^ 32 := Int.mul_lt_mul_of_pos_left h2 (by decide)
      _ = 2 ^ 62 := by decide
  exact Int.emod_eq_of_lt hb1 hb2

private theorem bv32_splice_lo4 (hi lo : BitVec 32) (hlo : lo.toNat < 4) :
    ((hi <<< 2) ||| lo).toNat = (hi.toNat % 2 ^ 30) * 4 + lo.toNat := by
  have hand : (hi <<< 2) &&& lo = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h2 : i < 2
    · simp [h2]
    · have hpow : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ i); omega
      have hdiv0 : lo.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h0 : lo.getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv0]; rfl
      rw [h0]; simp
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have hhiLt := hi.isLt
  omega

/-- Exact mod-`2^32` correctness of `sgLimb0`: matches `((u*f + v*g) / 2^30) % 2^32` whenever
`f ≡ f0 + 2^32*f1 (mod 2^64)`, `g ≡ g0 + 2^32*g1 (mod 2^64)`, and `2^30 ∣ u*f + v*g`. -/
theorem sgLimb0_exact (u v f0 f1 g0 g1 : BitVec 32) (f g : Int)
    (hf : f % (2 ^ 62 : Int) = ((f0.toNat + 2 ^ 32 * f1.toNat : Nat) : Int) % (2 ^ 62 : Int))
    (hg : g % (2 ^ 62 : Int) = ((g0.toNat + 2 ^ 32 * g1.toNat : Nat) : Int) % (2 ^ 62 : Int))
    (hdvd : (2 ^ 30 : Int) ∣ (u.toInt * f + v.toInt * g)) :
    ((sgLimb0 u v f0 f1 g0 g1).toNat : Int) =
      ((u.toInt * f + v.toInt * g) / (2 ^ 30 : Int)) % (2 ^ 32 : Int) := by
  unfold sgLimb0
  dsimp only
  have hm1 := bv32Mulhsu_exact u f0
  have hm2 := bv32Mulhsu_exact v g0
  have hc := bv32_add_carry_eq (u * f0) (v * g0)
  have hloN : ((u * f0 + v * g0).ushiftRight 30).toNat = (u * f0 + v * g0).toNat / 2 ^ 30 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hloLt : ((u * f0 + v * g0).ushiftRight 30).toNat < 4 := by
    rw [hloN]; have := (u * f0 + v * g0).isLt; omega
  rw [bv32_splice_lo4 _ _ hloLt, hloN]
  have hmod62 : (u.toInt * f + v.toInt * g) % (2 ^ 62 : Int) =
      (u.toInt * (f0.toNat + 2 ^ 32 * f1.toNat : Int) +
        v.toInt * (g0.toNat + 2 ^ 32 * g1.toNat : Int)) % (2 ^ 62 : Int) := by
    rw [Int.add_emod, Int.mul_emod u.toInt f, hf, ← Int.mul_emod u.toInt,
      Int.mul_emod v.toInt g, hg, ← Int.mul_emod v.toInt, ← Int.add_emod]
    simp [Int.natCast_add, Int.natCast_mul]
  have hhiMod : ((u * f1 + v * g1 + (bv32Mulhsu u f0 + bv32Mulhsu v g0 +
      if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)).toNat : Int) % (2 ^ 30 : Int) =
      (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
        (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int) := by
    have hbv : ∀ x : BitVec 32, (x.toNat : Int) % (2 ^ 30 : Int) = x.toInt % (2 ^ 30 : Int) := by
      intro x
      rw [BitVec.toInt_eq_toNat_cond]
      split
      · rfl
      · have : (x.toNat : Int) - (2 ^ 32 : Int) = (x.toNat : Int) + (2 ^ 30 : Int) * (-4) := by
          omega
        rw [show ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) from rfl, this, Int.add_mul_emod_self_left]
    have hmulMod : ∀ x y : BitVec 32,
        ((x * y).toNat : Int) % (2 ^ 30 : Int) = (x.toInt * (y.toNat : Int)) % (2 ^ 30 : Int) := by
      intro x y
      have h1 : ((x * y).toNat : Int) % (2 ^ 30 : Int) =
          ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 30 : Int) := by
        simp only [BitVec.toNat_mul, Int.natCast_emod]
        exact Int.emod_emod_of_dvd _ ⟨4, by decide⟩
      rw [h1, Int.natCast_mul, Int.mul_emod, hbv x, ← Int.mul_emod]
    have haddMod : ∀ x y : BitVec 32,
        ((x + y).toNat : Int) % (2 ^ 30 : Int) =
          ((x.toNat : Int) + (y.toNat : Int)) % (2 ^ 30 : Int) := by
      intro x y
      simp only [BitVec.toNat_add, Int.natCast_emod, Int.natCast_add]
      exact Int.emod_emod_of_dvd _ ⟨4, by decide⟩
    have hcMod : ((if (u * f0 + v * g0).ult (v * g0) then (1#32 : BitVec 32)
      else 0#32).toNat : Int) =
        if (u * f0 + v * g0).ult (v * g0) then 1 else 0 := by split <;> rfl
    have hstep1 := haddMod (u * f1 + v * g1) (bv32Mulhsu u f0 + bv32Mulhsu v g0 +
      if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)
    have hstep2 := haddMod (u * f1) (v * g1)
    have hstep3 := haddMod (bv32Mulhsu u f0 + bv32Mulhsu v g0)
      (if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)
    have hstep4 := haddMod (bv32Mulhsu u f0) (bv32Mulhsu v g0)
    have hm1' := hmulMod u f1
    have hm2' := hmulMod v g1
    have hbv1 := hbv (bv32Mulhsu u f0)
    have hbv2 := hbv (bv32Mulhsu v g0)
    have hpart1 : ((u * f1 + v * g1).toNat : Int) % (2 ^ 30 : Int) =
        (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int)) % (2 ^ 30 : Int) := by
      rw [hstep2, Int.add_emod, hm1', hm2', ← Int.add_emod]
    have hpart2 : ((bv32Mulhsu u f0 + bv32Mulhsu v g0).toNat : Int) % (2 ^ 30 : Int) =
        ((bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt) % (2 ^ 30 : Int) := by
      rw [hstep4, Int.add_emod, hbv1, hbv2, ← Int.add_emod]
    have hpart3 : ((bv32Mulhsu u f0 + bv32Mulhsu v g0 +
        if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32).toNat : Int) % (2 ^ 30 : Int) =
        ((bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
          (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int) := by
      rw [hstep3, Int.add_emod, hpart2, hcMod, ← Int.add_emod]
    rw [hstep1, Int.add_emod, hpart1, hpart3, ← Int.add_emod]
    congr 1
    rw [← Int.add_assoc, ← Int.add_assoc]
  have hS : u.toInt * (f0.toNat + 2 ^ 32 * f1.toNat : Int) +
      v.toInt * (g0.toNat + 2 ^ 32 * g1.toNat : Int) =
      ((u * f0 + v * g0).toNat : Int) +
      2 ^ 32 * (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
        (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) := by
    have hcarry : ((u * f0).toNat : Int) + ((v * g0).toNat : Int) =
        ((u * f0 + v * g0).toNat : Int) +
          2 ^ 32 * (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int) := by
      have hc' := congrArg Int.ofNat hc.symm
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hc'
      by_cases hult : (u * f0 + v * g0).ult (v * g0) = true <;>
        simpa only [hult, ↓reduceIte, Bool.false_eq_true, Int.natCast_pow,
          show ((2 : Nat) : Int) = 2 from rfl, Int.natCast_one, Int.natCast_zero] using hc'
    exact sgLimb0_hS hm1 hm2 hcarry
  rcases hdvd with ⟨q, hq⟩
  have hdiv : (u.toInt * f + v.toInt * g) / (2 ^ 30 : Int) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hdiv]
  have hqMod := sgLimb0_mul_emod q
  rw [hq, hqMod, hS] at hmod62
  have hmod30 : ((u * f0 + v * g0).toNat : Int) % (2 ^ 30 : Int) = 0 := by
    have h1 := congrArg (· % (2 ^ 30 : Int)) hmod62
    rw [Int.mul_emod_right, Int.emod_emod_of_dvd _ ⟨2 ^ 32, by decide⟩] at h1
    rw [Int.add_emod, show (2 ^ 32 : Int) = 2 ^ 30 * 4 by decide, Int.mul_assoc,
      Int.mul_emod_right, Int.add_zero, Int.emod_emod] at h1
    exact h1.symm
  have hhiQ : (((u * f1 + v * g1 + (bv32Mulhsu u f0 + bv32Mulhsu v g0 +
      if (u * f0 + v * g0).ult (v * g0) then 1#32 else 0#32)).toNat % 2 ^ 30 : Nat) : Int) =
      (u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
        (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
        (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int) := by
    simpa [Int.natCast_emod] using hhiMod
  have hdiv62 := sgLimb0_div62
    (lo := ((u * f0 + v * g0).toNat : Int))
    (H := u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
      (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
      (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int))
    (Int.natCast_nonneg _) (by exact_mod_cast (u * f0 + v * g0).isLt) hmod30
  rw [hdiv62] at hmod62
  have hcancel : q % (2 ^ 32 : Int) =
      ((u * f0 + v * g0).toNat : Int) / (2 ^ 30 : Int) +
        4 * ((u.toInt * (f1.toNat : Int) + v.toInt * (g1.toNat : Int) +
          (bv32Mulhsu u f0).toInt + (bv32Mulhsu v g0).toInt +
          (if (u * f0 + v * g0).ult (v * g0) then 1 else 0 : Int)) % (2 ^ 30 : Int)) :=
    Int.eq_of_mul_eq_mul_left (by decide : (2 ^ 30 : Int) ≠ 0) hmod62
  have hdivNat : ((u * f0 + v * g0).toNat : Int) / (2 ^ 30 : Int) =
      (((u * f0 + v * g0).toNat / 2 ^ 30 : Nat) : Int) := by
    rw [show (2 ^ 30 : Int) = ((2 ^ 30 : Nat) : Int) from rfl, Int.natCast_ediv]
  rw [hcancel, hdivNat, ← hhiQ]
  simp only [Int.natCast_add, Int.natCast_mul, show ((4 : Nat) : Int) = 4 from rfl]
  rw [Int.add_comm, Int.mul_comm]



/-! ## 6. Single-Pass Pre-Fold Doubling (`pfDbl8`, C2 `fe_dbl`) -/

def pfDblStep (a cin : BitVec 32) : BitVec 32 × BitVec 32 :=
  let hi := a.ushiftRight 31
  let lo := a <<< 1
  let s := lo + cin
  let c : BitVec 32 := if s.ult cin then 1#32 else 0#32
  (s, c + hi)

/-- Exact BitVec model of C2's single-pass pre-fold `fe_dbl` (`2 * a mod p25519`). -/
def pfDbl8 (a : List (BitVec 32)) : List (BitVec 32) :=
  match a with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
    let top := a7.ushiftRight 30
    let c0 := top * 19#32
    let hi7 := (a7 <<< 2).ushiftRight 1
    let (r0, k1) := pfDblStep a0 c0
    let (r1, k2) := pfDblStep a1 k1
    let (r2, k3) := pfDblStep a2 k2
    let (r3, k4) := pfDblStep a3 k3
    let (r4, k5) := pfDblStep a4 k4
    let (r5, k6) := pfDblStep a5 k5
    let (r6, k7) := pfDblStep a6 k6
    [r0, r1, r2, r3, r4, r5, r6, hi7 + k7]
  | _ => []

private theorem pfDblStep_exact (a cin : BitVec 32) :
    (pfDblStep a cin).2.toNat ≤ 2 ∧
    (pfDblStep a cin).1.toNat + 2 ^ 32 * (pfDblStep a cin).2.toNat =
      2 * a.toNat + cin.toNat := by
  dsimp only [pfDblStep]
  have ha := a.isLt
  have hhi : (a.ushiftRight 31).toNat = a.toNat / 2 ^ 31 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlo : (a <<< 1).toNat = (2 * a.toNat) % 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hc := bv32_add_carry_eq (a <<< 1) cin
  have hb : (if (a <<< 1 + cin).ult cin then (1#32 : BitVec 32) else 0#32).toNat =
      if (a <<< 1 + cin).ult cin then 1 else 0 := by split <;> rfl
  have hcout : ((if (a <<< 1 + cin).ult cin then (1#32 : BitVec 32) else 0#32) +
      a.ushiftRight 31).toNat =
      (if (a <<< 1 + cin).ult cin then 1 else 0) + a.toNat / 2 ^ 31 := by
    rw [BitVec.toNat_add, hb, hhi]
    split <;> omega
  refine ⟨by rw [hcout]; split <;> omega, ?_⟩
  rw [hcout]
  cases hu : (a <<< 1 + cin).ult cin <;>
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;> omega

theorem pfDbl8_mod {a : List (BitVec 32)} (ha : a.length = 8) :
    (pfDbl8 a).length = 8 ∧
    limbs32Val (pfDbl8 a) % p25519 = (2 * limbs32Val a) % p25519 := by
  rcases a with _ | ⟨a0,
    _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  unfold pfDbl8
  dsimp only
  have ha7 := a7.isLt
  have htop : (a7.ushiftRight 30).toNat = a7.toNat / 2 ^ 30 := by
    simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
  have hmul19 : (a7.ushiftRight 30 * 19#32).toNat = 19 * (a7.toNat / 2 ^ 30) := by
    rw [BitVec.toNat_mul, htop, show (19#32 : BitVec 32).toNat = 19 from rfl]
    omega
  have hhi7 : ((a7 <<< 2).ushiftRight 1).toNat = 2 * (a7.toNat % 2 ^ 30) := by
    have h1 : (a7 <<< 2).toNat = (a7.toNat * 4) % 2 ^ 32 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : ((a7 <<< 2).ushiftRight 1).toNat = (a7 <<< 2).toNat / 2 := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [h2, h1]
    omega
  have h0 := pfDblStep_exact a0 (a7.ushiftRight 30 * 19#32)
  generalize hr0 : (pfDblStep a0 (a7.ushiftRight 30 * 19#32)).1 = r0
  generalize hk1 : (pfDblStep a0 (a7.ushiftRight 30 * 19#32)).2 = k1
  rw [hr0, hk1, hmul19] at h0
  have h1 := pfDblStep_exact a1 k1
  generalize hr1 : (pfDblStep a1 k1).1 = r1
  generalize hk2 : (pfDblStep a1 k1).2 = k2
  rw [hr1, hk2] at h1
  have h2 := pfDblStep_exact a2 k2
  generalize hr2 : (pfDblStep a2 k2).1 = r2
  generalize hk3 : (pfDblStep a2 k2).2 = k3
  rw [hr2, hk3] at h2
  have h3 := pfDblStep_exact a3 k3
  generalize hr3 : (pfDblStep a3 k3).1 = r3
  generalize hk4 : (pfDblStep a3 k3).2 = k4
  rw [hr3, hk4] at h3
  have h4 := pfDblStep_exact a4 k4
  generalize hr4 : (pfDblStep a4 k4).1 = r4
  generalize hk5 : (pfDblStep a4 k4).2 = k5
  rw [hr4, hk5] at h4
  have h5 := pfDblStep_exact a5 k5
  generalize hr5 : (pfDblStep a5 k5).1 = r5
  generalize hk6 : (pfDblStep a5 k5).2 = k6
  rw [hr5, hk6] at h5
  have h6 := pfDblStep_exact a6 k6
  generalize hr6 : (pfDblStep a6 k6).1 = r6
  generalize hk7 : (pfDblStep a6 k6).2 = k7
  rw [hr6, hk7] at h6
  have h7toNat : (((a7 <<< 2).ushiftRight 1) + k7).toNat = 2 * (a7.toNat % 2 ^ 30) + k7.toNat := by
    rw [BitVec.toNat_add, hhi7]
    omega
  refine ⟨rfl, ?_⟩
  have heq : limbs32Val [r0, r1, r2, r3, r4, r5, r6, ((a7 <<< 2).ushiftRight 1) + k7] +
      p25519 * (a7.toNat / 2 ^ 30) =
      2 * limbs32Val [a0, a1, a2, a3, a4, a5, a6, a7] := by
    simp only [limbs32Val, h7toNat, p25519]
    omega
  have hmod := congrArg (· % p25519) heq
  simpa [Nat.add_mul_mod_self_left] using hmod

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
