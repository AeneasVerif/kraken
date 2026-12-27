/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.RodataCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1EdwardsMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.Core1SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract

/-!
# 3-Core Field Arithmetic, Twisted-Edwards `2×6`-Comb & SafeGCD Math (`Ed25519_3Bio.EdwardsMath`)

Pure `BitVec 32` field reference models and twisted-Edwards curve / SafeGCD mathematical proofs
(`<= std3`, zero Kraken, zero hypotheses) shared across all 3 cores of `ed25519_3bio`:
1. Pure `BitVec 32` multiply-high & carry/borrow helpers (`bv32Mulhu`, `bv32Mulhsu`, `bv32Mulh`).
2. Single-pass pre-fold field addition (`pfAdd8`), subtraction (`pfSub8`), and doubling (`pfDbl8`).
3. Canonical reduction (`feFreeze8`) and constant-time conditional select (`cswap8`).
4. 3-core `pt_dbl` (`ed3Dbl_valid_equiv`, `ed3DblNeg_valid_equiv`) and algebraic sign-trick `madd`
   (`ed3Madd_valid_equiv`).
5. Full-256-bit `2×6`-comb scalar reconstruction (`ed3Comb2x6_reconstruct_all256`).
6. Unconditional 590-step SafeGCD convergence & bounds for all `g0 < 2^255`
   (`divstep2_590_lt_pow255`).
7. Phase 5 affine point packing equivalence (`ed3Phase5_encode_eq_spec`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
  (edPointAdd_valid edPointDouble_valid edPointNeg_valid extPointEquiv_refl extPointEquiv_symm
   extPointEquiv_trans extPointEquiv_iff_aff edPointAdd_congr edPointNeg_congr aff_edPointAdd
   edNMul edZMul edNMul_valid edZMul_valid aff_edNMul_add edScalarmult_equiv_edNMul
   edPointEncode_congr p25519_prime)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
  (edScalarmultBaseSpecWords words32ToBytes bytesToWords32 bytesToWords32_words32ToBytes)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
  (edCombInit_valid_equiv edDbl4S4M_eq_edPointDouble edExtMadd_valid_equiv
   edPointNeg_eq_boot0 edBasePow2 edBasePow2_valid_equiv edZMul_add_pub edZMul_neg_pub
   edZMul_double_pub edScalarmult_edL_equiv_neutral edSignedTooth iabs divstep2_round_limb_bound)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (bv32_add_carry_eq bv32_add_carry_left_eq bv32_sub_borrow_eq limbs32Val_append)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val divstep2Iter safeGcdSteps590)

private abbrev ModP (x y : Int) : Prop := x % (p25519 : Int) = y % (p25519 : Int)

private theorem modP_add {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) :
    ModP (a + c) (b + d) := by
  dsimp only [ModP] at *
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem modP_sub {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) :
    ModP (a - c) (b - d) := by
  dsimp only [ModP] at *
  rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

private theorem modP_neg {a b : Int} (h : ModP a b) : ModP (-a) (-b) := by
  simpa using modP_sub (a := 0) (b := 0) rfl h

private theorem modP_mul {a b c d : Int} (h1 : ModP a b) (h2 : ModP c d) :
    ModP (a * c) (b * d) := by
  dsimp only [ModP] at *
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem modP_of_natMod {a b : Nat} (h : a % p25519 = b % p25519) :
    ModP (a : Int) (b : Int) := by
  dsimp only [ModP]
  rw [← Int.natCast_emod, ← Int.natCast_emod, h]

private theorem natMod_of_modP {a b : Nat} (h : ModP (a : Int) (b : Int)) :
    a % p25519 = b % p25519 := by
  dsimp only [ModP] at h
  rw [← Int.natCast_emod, ← Int.natCast_emod] at h
  exact Int.ofNat.inj h

private theorem modP_feAdd (a b : Nat) : ModP ((feAdd a b : Nat) : Int) ((a : Int) + (b : Int)) :=
  by
  dsimp only [ModP, feAdd]
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add]

private theorem modP_feSub (a b : Nat) : ModP ((feSub a b : Nat) : Int) ((a : Int) - (b : Int)) :=
  by
  dsimp only [ModP, feSub]
  rw [Int.natCast_emod, Int.emod_emod]
  have hle : b % p25519 ≤ a + p25519 :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt b p25519_pos)) (Nat.le_add_left _ _)
  rw [Int.natCast_sub hle, Int.natCast_add, Int.natCast_emod]
  have hbm : (b : Int) % (p25519 : Int) =
      (b : Int) - (p25519 : Int) * ((b / p25519 : Nat) : Int) := by
    have := congrArg Int.ofNat (Nat.div_add_mod b p25519)
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_emod] at this
    omega
  have hdiff : ((a : Int) + (p25519 : Int) - (b : Int) % (p25519 : Int)) =
      ((a : Int) - (b : Int)) + (p25519 : Int) * (1 + ((b / p25519 : Nat) : Int)) := by
    rw [hbm, Int.mul_add, Int.mul_one]
    omega
  rw [hdiff, Int.add_mul_emod_self_left]

private theorem modP_feMul (a b : Nat) : ModP ((feMul a b : Nat) : Int) ((a : Int) * (b : Int)) :=
  by
  dsimp only [ModP, feMul]
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]

private theorem modP_feNeg (a : Nat) : ModP ((feNeg a : Nat) : Int) (-(a : Int)) := by
  simpa [feNeg] using modP_feSub 0 a

private theorem feAdd_lt' (a b : Nat) : feAdd a b < p25519 := Nat.mod_lt _ p25519_pos
private theorem feSub_lt' (a b : Nat) : feSub a b < p25519 := Nat.mod_lt _ p25519_pos
private theorem feMul_lt' (a b : Nat) : feMul a b < p25519 := Nat.mod_lt _ p25519_pos
private theorem feNeg_lt' (a : Nat) : feNeg a < p25519 := Nat.mod_lt _ p25519_pos

private theorem edPointBase_valid' : edPointBase.Valid := (edBasePow2_valid_equiv 0).1

private theorem p25519_eq_sub : (p25519 : Int) = (2 ^ 255 : Int) - 19 := by
  unfold p25519
  decide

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
    exact Nat.mod_eq_of_lt (by omega)
  rw [hlo, hhi]
  omega

theorem bv32_ult_toNat (a b : BitVec 32) :
    (if a.ult b then (1#32 : BitVec 32) else 0#32).toNat =
      if a.toNat < b.toNat then 1 else 0 := by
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
  refine ⟨hsum, by
    rw [hsum]
    split <;> split <;> omega, ?_⟩
  rw [hsum]
  omega

/-- Commuted variant of `bv32_add3_step` (`a + c` then `+ b`, matching `ADD_FIFO_STEP_B`). -/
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
  refine ⟨hsum, by
    rw [hsum]
    split <;> split <;> omega, ?_⟩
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
  refine ⟨(by
    rw [hsum]
    split <;> split <;> omega), ?_⟩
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

/-! ## 2. Single-Pass Pre-Fold Addition (`pfAdd8`), Subtraction (`pfSub8`), & Doubling (`pfDbl8`) -/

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

/-- Exact BitVec model of `fe_add_fifo` (C0 & C1). -/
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
    rw [bv32_shl1_or_bit _ _ (by
      rw [hc7]
      split <;> decide) (by
      rw [hsr]
      omega), hc7, hsr]
  refine ⟨(by
    rw [htop]
    split <;> omega), ?_, by omega, ?_⟩
  · simp only [BitVec.toNat_mul, htop, show (19#32 : BitVec 32).toNat = 19 from rfl]
    split <;> omega
  · rw [hhi, htop]
    cases hu : (a7 + b7).ult b7 <;>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;> omega

theorem pfAdd8_mod {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (pfAdd8 a b).length = 8 ∧
    limbs32Val (pfAdd8 a b) % p25519 = (limbs32Val a + limbs32Val b) % p25519 := by
  rcases a with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  rcases b with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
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

def pfSubStepE (a b bor : BitVec 32) : BitVec 32 × BitVec 32 :=
  let b1 : BitVec 32 := if a.ult bor then 1#32 else 0#32
  let d1 := a - bor
  let b2 : BitVec 32 := if d1.ult b then 1#32 else 0#32
  (d1 - b, b2 + b1)

/-- Exact BitVec model of `fe_sub_ba_fifo` (C0 & C1) and `fe_sub_s_fifo` (C0). -/
def pfSub8 (a b : List (BitVec 32)) : List (BitVec 32) :=
  match a, b with
  | [a0, a1, a2, a3, a4, a5, a6, a7], [b0, b1, b2, b3, b4, b5, b6, b7] =>
    let br : BitVec 32 := if a7.ult b7 then 1#32 else 0#32
    let d7 := a7 - b7
    let k := (br <<< 1) - d7.ushiftRight 31 + 1#32
    let bor0 := k * 19#32
    let hi7 := 0x80000000#32 ||| d7
    let (r0, bor1) := pfSubStepE a0 b0 bor0
    let (r1, bor2) := pfSubStepE a1 b1 bor1
    let (r2, bor3) := pfSubStepE a2 b2 bor2
    let (r3, bor4) := pfSubStepE a3 b3 bor3
    let (r4, bor5) := pfSubStepE a4 b4 bor4
    let (r5, bor6) := pfSubStepE a5 b5 bor5
    let (r6, bor7) := pfSubStepE a6 b6 bor6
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
  refine ⟨(by
    rw [hk]
    split <;> omega), ?_, (by
    rw [hhi]
    omega), ?_⟩
  · simp only [BitVec.toNat_mul, hk, show (19#32 : BitVec 32).toNat = 19 from rfl]
    split <;> omega
  · rw [hhi, hk]
    cases hu : a7.ult b7 <;>
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsub ⊢ <;> omega

theorem pfSub8_mod {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8) :
    (pfSub8 a b).length = 8 ∧
    ((limbs32Val (pfSub8 a b) : Int) % (p25519 : Int)) =
      ((limbs32Val a : Int) - (limbs32Val b : Int)) % (p25519 : Int) := by
  rcases a with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases ha
  rcases b with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hb
  unfold pfSub8
  dsimp only
  have ⟨hkLe, hmul19, hhiGe, htopEq⟩ := pfSub_top_arith a7 b7
  generalize hkDef : (((if a7.ult b7 then (1#32 : BitVec 32) else 0#32) <<< 1) -
    (a7 - b7).ushiftRight 31 + 1#32) = k at hkLe hmul19 htopEq ⊢
  generalize hhiDef : (0x80000000#32 ||| (a7 - b7)) = hi7 at hhiGe htopEq ⊢
  have h0 := bv32_sub3_step a0 b0 (k * 19#32)
  generalize hr0 : (pfSubStepE a0 b0 (k * 19#32)).1 = r0
  generalize hbor1 : (pfSubStepE a0 b0 (k * 19#32)).2 = bor1
  have h0' : (r0.toNat : Int) - 2 ^ 32 * (bor1.toNat : Int) =
      (a0.toNat : Int) - (b0.toNat : Int) - 19 * (k.toNat : Int) ∧ bor1.toNat ≤ 2 := by
    rw [← hr0, ← hbor1]
    exact ⟨by simpa [pfSubStepE, hmul19] using h0.2, by simpa [pfSubStepE] using h0.1⟩
  have h1 := bv32_sub3_step a1 b1 bor1
  generalize hr1 : (pfSubStepE a1 b1 bor1).1 = r1
  generalize hbor2 : (pfSubStepE a1 b1 bor1).2 = bor2
  have h1' : (r1.toNat : Int) - 2 ^ 32 * (bor2.toNat : Int) =
      (a1.toNat : Int) - (b1.toNat : Int) - (bor1.toNat : Int) ∧ bor2.toNat ≤ 2 := by
    rw [← hr1, ← hbor2]
    exact ⟨h1.2, h1.1⟩
  have h2 := bv32_sub3_step a2 b2 bor2
  generalize hr2 : (pfSubStepE a2 b2 bor2).1 = r2
  generalize hbor3 : (pfSubStepE a2 b2 bor2).2 = bor3
  have h2' : (r2.toNat : Int) - 2 ^ 32 * (bor3.toNat : Int) =
      (a2.toNat : Int) - (b2.toNat : Int) - (bor2.toNat : Int) ∧ bor3.toNat ≤ 2 := by
    rw [← hr2, ← hbor3]
    exact ⟨h2.2, h2.1⟩
  have h3 := bv32_sub3_step a3 b3 bor3
  generalize hr3 : (pfSubStepE a3 b3 bor3).1 = r3
  generalize hbor4 : (pfSubStepE a3 b3 bor3).2 = bor4
  have h3' : (r3.toNat : Int) - 2 ^ 32 * (bor4.toNat : Int) =
      (a3.toNat : Int) - (b3.toNat : Int) - (bor3.toNat : Int) ∧ bor4.toNat ≤ 2 := by
    rw [← hr3, ← hbor4]
    exact ⟨h3.2, h3.1⟩
  have h4 := bv32_sub3_step a4 b4 bor4
  generalize hr4 : (pfSubStepE a4 b4 bor4).1 = r4
  generalize hbor5 : (pfSubStepE a4 b4 bor4).2 = bor5
  have h4' : (r4.toNat : Int) - 2 ^ 32 * (bor5.toNat : Int) =
      (a4.toNat : Int) - (b4.toNat : Int) - (bor4.toNat : Int) ∧ bor5.toNat ≤ 2 := by
    rw [← hr4, ← hbor5]
    exact ⟨h4.2, h4.1⟩
  have h5 := bv32_sub3_step a5 b5 bor5
  generalize hr5 : (pfSubStepE a5 b5 bor5).1 = r5
  generalize hbor6 : (pfSubStepE a5 b5 bor5).2 = bor6
  have h5' : (r5.toNat : Int) - 2 ^ 32 * (bor6.toNat : Int) =
      (a5.toNat : Int) - (b5.toNat : Int) - (bor5.toNat : Int) ∧ bor6.toNat ≤ 2 := by
    rw [← hr5, ← hbor6]
    exact ⟨h5.2, h5.1⟩
  have h6 := bv32_sub3_step a6 b6 bor6
  generalize hr6 : (pfSubStepE a6 b6 bor6).1 = r6
  generalize hbor7 : (pfSubStepE a6 b6 bor6).2 = bor7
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
        (limbs32Val [b0, b1, b2, b3, b4, b5, b6, b7] : Int) +
        (p25519 : Int) * (k.toNat : Int) := by
    simp only [limbs32Val, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, h7toNat,
      p25519_eq_sub]
    omega
  rw [heq, Int.add_mul_emod_self_left]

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
  refine ⟨(by
    rw [hcout]
    split <;> omega), ?_⟩
  rw [hcout]
  cases hu : (a <<< 1 + cin).ult cin <;>
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at hc ⊢ <;> omega

theorem pfDbl8_mod {a : List (BitVec 32)} (ha : a.length = 8) :
    (pfDbl8 a).length = 8 ∧
    limbs32Val (pfDbl8 a) % p25519 = (2 * limbs32Val a) % p25519 := by
  rcases a with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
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
  rcases a with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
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
    rcases p2raw with
      _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try cases hp2RawLen
    rfl
  let last := p2raw.getD 7 0#32
  have hp2RawSplit : limbs32Val p2raw = limbs32Val (p2raw.take 7) + 2 ^ 224 * last.toNat := by
    conv =>
      lhs
      rw [hp2Split]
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

/-- Constant-time 8-word conditional select helper. -/
def cswap8 (mask : BitVec 32) (a b : List (BitVec 32)) : List (BitVec 32) :=
  List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& mask)) a b

theorem cswap8_eq {a b : List (BitVec 32)} (h : a.length = b.length) {mask : BitVec 32}
    (hm : mask = 0#32 ∨ mask = 0xffffffff#32) :
    cswap8 mask a b = if mask = 0#32 then a else b :=
  zipWith_cmov_eq a b h mask hm

/-! ## 4. 3-Core `pt_dbl` & Algebraic Sign-Trick `madd` -/

/-- Projective negation `(-X, -Y, -Z, -T) mod p` preserves `ExtPoint.Valid` and `ExtPoint.Equiv`. -/
theorem extPoint_projNeg_valid_equiv {P : ExtPoint} (hP : P.Valid) :
    let Q : ExtPoint := ⟨feNeg P.X, feNeg P.Y, feNeg P.Z, feNeg P.T⟩
    Q.Valid ∧ Q.Equiv P := by
  have hZne : feNeg P.Z ≠ 0 := by
    intro h0
    have hm := modP_feNeg P.Z
    rw [h0] at hm
    have hZ0 : P.Z % p25519 = 0 := by
      have hneg := modP_neg hm
      rw [Int.neg_neg] at hneg
      have h0' : (-((0 : Nat) : Int)) = ((0 : Nat) : Int) := rfl
      rw [h0'] at hneg
      exact natMod_of_modP hneg.symm
    rw [Nat.mod_eq_of_lt hP.1.2.2.1] at hZ0
    exact hP.2 hZ0
  have hmul : ∀ a b : Nat, ModP ((feNeg a : Int) * (feNeg b : Int)) ((a : Int) * (b : Int)) :=
    fun a b => by
      have h1 := modP_mul (modP_feNeg a) (modP_feNeg b)
      rwa [Int.neg_mul_neg] at h1
  refine ⟨⟨⟨Nat.mod_lt _ p25519_pos, Nat.mod_lt _ p25519_pos, Nat.mod_lt _ p25519_pos,
    Nat.mod_lt _ p25519_pos, ?_, ?_⟩, hZne⟩, ?_⟩
  · apply natMod_of_modP
    simp only [Int.natCast_add, Int.natCast_mul]
    have hPc : ModP ((P.Y : Int) * (P.Y : Int))
        ((P.X : Int) * (P.X : Int) + (P.Z : Int) * (P.Z : Int) +
          (edD : Int) * ((P.T : Int) * (P.T : Int))) := by
      simpa only [Int.natCast_add, Int.natCast_mul] using modP_of_natMod hP.1.2.2.2.2.1
    exact (hmul P.Y P.Y).trans (hPc.trans (modP_add (modP_add (hmul P.X P.X) (hmul P.Z P.Z))
      (modP_mul rfl (hmul P.T P.T))).symm)
  · apply natMod_of_modP
    simp only [Int.natCast_mul]
    have hPxy : ModP ((P.X : Int) * (P.Y : Int)) ((P.Z : Int) * (P.T : Int)) := by
      simpa only [Int.natCast_mul] using modP_of_natMod hP.1.2.2.2.2.2
    exact (hmul P.X P.Y).trans (hPxy.trans (hmul P.Z P.T).symm)
  · constructor
    · apply natMod_of_modP
      simp only [Int.natCast_mul]
      have h1 := modP_mul (modP_feNeg P.X) (rfl : ModP (P.Z : Int) (P.Z : Int))
      have h2 := modP_mul (rfl : ModP (P.X : Int) (P.X : Int)) (modP_feNeg P.Z)
      rw [Int.neg_mul] at h1
      rw [Int.mul_neg] at h2
      exact h1.trans h2.symm
    · apply natMod_of_modP
      simp only [Int.natCast_mul]
      have h1 := modP_mul (modP_feNeg P.Y) (rfl : ModP (P.Z : Int) (P.Z : Int))
      have h2 := modP_mul (rfl : ModP (P.Y : Int) (P.Y : Int)) (modP_feNeg P.Z)
      rw [Int.neg_mul] at h1
      rw [Int.mul_neg] at h2
      exact h1.trans h2.symm

/-- **3-Core Standard 4S+4M `pt_dbl` Equivalence (`ed3Dbl_valid_equiv`):**
Matches `ed25519_3core`'s exact formulas (`H' = A + B`, `G' = A - B`, `E' = H' - S`,
`F' = G' + 2*Z^2`, `(X3, Y3, Z3, T3) = (E'*F', G'*H', F'*G', E'*H')`) to `edPointDouble P`. -/
theorem ed3Dbl_valid_equiv {P : ExtPoint} (hP : P.Valid)
    {A B C S H' G' F' E' X3 Y3 Z3 T3 : Nat}
    (hA : A % p25519 = feSqr P.X)
    (hB : B % p25519 = feSqr P.Y)
    (hC : C % p25519 = feAdd (feSqr P.Z) (feSqr P.Z))
    (hS : S % p25519 = feSqr (feAdd P.X P.Y))
    (hH' : H' % p25519 = feAdd A B)
    (hG' : G' % p25519 = feSub A B)
    (hE' : E' % p25519 = feSub H' S)
    (hF' : F' % p25519 = feAdd G' C)
    (hX3 : X3 % p25519 = feMul E' F')
    (hY3 : Y3 % p25519 = feMul G' H')
    (hZ3 : Z3 % p25519 = feMul F' G')
    (hT3 : T3 % p25519 = feMul E' H') :
    let R : ExtPoint := ⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩
    R.Valid ∧ R.Equiv (edPointDouble P) := by
  have heq := edDbl4S4M_eq_edPointDouble P hS hA hB hC hH' hG' hE' hF' hX3 hY3 hZ3 hT3
  dsimp only
  rw [heq]
  exact ⟨edPointDouble_valid hP, extPointEquiv_refl _⟩

/-- **Projective-Negation `pt_dbl` Equivalence (`ed3DblNeg_valid_equiv`):**
Matches sign-flipped `pt_dbl` (`G_neg = B - A`, `H' = B + A`, `F' = C - G_neg`, `E_neg = S -
H'`). -/
theorem ed3DblNeg_valid_equiv {P : ExtPoint} (hP : P.Valid)
    {A B C S H' Gneg F' Eneg X3 Y3 Z3 T3 : Nat}
    (hA : A % p25519 = feSqr P.X)
    (hB : B % p25519 = feSqr P.Y)
    (hC : C % p25519 = feAdd (feSqr P.Z) (feSqr P.Z))
    (hS : S % p25519 = feSqr (feAdd P.X P.Y))
    (hH' : H' % p25519 = feAdd B A)
    (hGneg : Gneg % p25519 = feSub B A)
    (hF' : F' % p25519 = feSub C Gneg)
    (hEneg : Eneg % p25519 = feSub S H')
    (hX3 : X3 % p25519 = feMul Eneg F')
    (hY3 : Y3 % p25519 = feMul Gneg H')
    (hZ3 : Z3 % p25519 = feMul F' Gneg)
    (hT3 : T3 % p25519 = feMul Eneg H') :
    let R : ExtPoint := ⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩
    R.Valid ∧ R.Equiv (edPointDouble P) := by
  let G' := feSub A B
  let E' := feSub H' S
  let F0 := feAdd G' C
  let Q : ExtPoint :=
    ⟨feMul E' F0, feMul G' H', feMul F0 G', feMul E' H'⟩
  have hQeq : Q = edPointDouble P := by
    have hHba : H' % p25519 = feAdd A B := by
      rw [hH']
      unfold feAdd
      rw [Nat.add_comm]
    have hd := edDbl4S4M_eq_edPointDouble P hS hA hB hC hHba
      (G' := G') (E' := E') (F' := F0)
      (X3 := feMul E' F0) (Y3 := feMul G' H') (Z3 := feMul F0 G') (T3 := feMul E' H')
      (Nat.mod_eq_of_lt (feSub_lt' _ _))
      (Nat.mod_eq_of_lt (feSub_lt' _ _))
      (Nat.mod_eq_of_lt (feAdd_lt' _ _))
      (Nat.mod_eq_of_lt (feMul_lt' _ _))
      (Nat.mod_eq_of_lt (feMul_lt' _ _))
      (Nat.mod_eq_of_lt (feMul_lt' _ _))
      (Nat.mod_eq_of_lt (feMul_lt' _ _))
    simpa only [Q, Nat.mod_eq_of_lt (feMul_lt' _ _)] using hd
  have hmG : ModP (Gneg : Int) (-(G' : Int)) := by
    have h1 := (modP_of_natMod
      (hGneg.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)).symm)).trans
      (modP_feSub B A)
    have h2 := modP_neg (modP_feSub A B)
    have h3 : -((A : Int) - (B : Int)) = (B : Int) - (A : Int) := by omega
    rw [h3] at h2
    exact h1.trans h2.symm
  have hmE : ModP (Eneg : Int) (-(E' : Int)) := by
    have h1 := (modP_of_natMod
      (hEneg.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)).symm)).trans
      (modP_feSub S H')
    have h2 := modP_neg (modP_feSub H' S)
    have h3 : -((H' : Int) - (S : Int)) = (S : Int) - (H' : Int) := by omega
    rw [h3] at h2
    exact h1.trans h2.symm
  have hmF : ModP (F' : Int) (F0 : Int) := by
    have h1 := (modP_of_natMod (hF'.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)).symm)).trans
      (modP_feSub C Gneg)
    have h2 := modP_sub (rfl : ModP (C : Int) (C : Int)) hmG
    have h3 : (C : Int) - -(G' : Int) = (G' : Int) + (C : Int) := by omega
    rw [h3] at h2
    exact h1.trans (h2.trans (modP_feAdd G' C).symm)
  have hmulNegL : ∀ a b c d : Nat, ModP (a : Int) (-(c : Int)) → ModP (b : Int) (d : Int) →
      feMul a b = feNeg (feMul c d) := by
    intro a b c d ha hb
    have h1 := (modP_feMul a b).trans (modP_mul ha hb)
    rw [Int.neg_mul] at h1
    have h2 := (modP_feNeg (feMul c d)).trans (modP_neg (modP_feMul c d))
    have h3 := natMod_of_modP (h1.trans h2.symm)
    rwa [Nat.mod_eq_of_lt (feMul_lt' a b), Nat.mod_eq_of_lt (feNeg_lt' _)] at h3
  have hmulNegR : ∀ a b c d : Nat, ModP (a : Int) (c : Int) → ModP (b : Int) (-(d : Int)) →
      feMul a b = feNeg (feMul c d) := by
    intro a b c d ha hb
    have h1 := (modP_feMul a b).trans (modP_mul ha hb)
    rw [Int.mul_neg] at h1
    have h2 := (modP_feNeg (feMul c d)).trans (modP_neg (modP_feMul c d))
    have h3 := natMod_of_modP (h1.trans h2.symm)
    rwa [Nat.mod_eq_of_lt (feMul_lt' a b), Nat.mod_eq_of_lt (feNeg_lt' _)] at h3
  have hReq : (⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩ : ExtPoint) =
      ⟨feNeg Q.X, feNeg Q.Y, feNeg Q.Z, feNeg Q.T⟩ := by
    dsimp only [Q]
    rw [hX3, hY3, hZ3, hT3,
      hmulNegL Eneg F' E' F0 hmE hmF,
      hmulNegL Gneg H' G' H' hmG rfl,
      hmulNegR F' Gneg F0 G' hmF hmG,
      hmulNegL Eneg H' E' H' hmE rfl]
  rw [hReq, hQeq]
  exact extPoint_projNeg_valid_equiv (edPointDouble_valid hP)

/-- **3-Core Algebraic Sign-Trick `madd` Equivalence (`ed3Madd_valid_equiv`):**
Matches `ed25519_3core`'s exact formulas (C0 `U0, M0, E`; C1 `U1, M1, H`; C2 `D, C, Feff, Geff`)
for both `neg = false` and `neg = true`. -/
theorem ed3Madd_valid_equiv {P Q : ExtPoint} (hP : P.Valid) (hQ : Q.Valid)
    {ymx ypx dxy : Nat}
    (hYmx : (ymx * Q.Z) % p25519 = feSub Q.Y Q.X)
    (hYpx : (ypx * Q.Z) % p25519 = feAdd Q.Y Q.X)
    (hDxy : (dxy * (Q.Z * Q.Z)) % p25519 = (ed2D * Q.X * Q.Y) % p25519)
    (neg : Bool)
    {U0 U1 M0 M1 E H C D Feff Geff X3 Y3 Z3 T3 : Nat}
    (hU0 : U0 % p25519 = if neg then feAdd P.Y P.X else feSub P.Y P.X)
    (hU1 : U1 % p25519 = if neg then feSub P.X P.Y else feAdd P.Y P.X)
    (hM0 : M0 % p25519 = feMul U0 ymx)
    (hM1 : M1 % p25519 = feMul U1 ypx)
    (hE : E % p25519 = if neg then feAdd M0 M1 else feSub M1 M0)
    (hH : H % p25519 = if neg then feSub M0 M1 else feAdd M1 M0)
    (hC : C % p25519 = feMul P.T dxy)
    (hD : D % p25519 = feAdd P.Z P.Z)
    (hFeff : Feff % p25519 = if neg then feAdd D C else feSub D C)
    (hGeff : Geff % p25519 = if neg then feSub D C else feAdd D C)
    (hX3 : X3 % p25519 = feMul Feff E)
    (hY3 : Y3 % p25519 = feMul Geff H)
    (hZ3 : Z3 % p25519 = feMul Feff Geff)
    (hT3 : T3 % p25519 = feMul H E) :
    let Q' := if neg then Boot0.edPointNeg Q else Q
    let R : ExtPoint := ⟨X3 % p25519, Y3 % p25519, Z3 % p25519, T3 % p25519⟩
    R.Valid ∧ R.Equiv (edPointAdd P Q') := by
  have hmulComm : ∀ a b : Nat, feMul a b = feMul b a := fun a b => by
    unfold feMul
    rw [Nat.mul_comm]
  have hmulModL : ∀ a b c : Nat, a % p25519 = b → feMul a c = feMul b c := fun a b c h => by
    unfold feMul
    have hlt : b < p25519 := by
      rw [← h]
      exact Nat.mod_lt a p25519_pos
    rw [Nat.mul_mod a c p25519, h, Nat.mul_mod b c p25519, Nat.mod_eq_of_lt hlt]
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte] at *
    exact edExtMadd_valid_equiv hP hQ hYmx hYpx hDxy false
      (A := M0) (B := M1) (C := C) (D := D) (H := H) (E := E) (F0 := Feff) (G0 := Geff)
      (X3 := X3) (Y3 := Y3) (Z3 := Z3) (T3 := T3)
      (by
        rw [hM0]
        exact hmulModL U0 _ ymx hU0)
      (by
        rw [hM1]
        exact hmulModL U1 _ ypx hU1)
      hC hD hH hE hFeff hGeff
      (by
        rw [hX3, hmulComm]
        rfl)
      (by
        rw [hY3, hmulComm]
        rfl)
      hZ3
      (by rw [hT3, hmulComm])
  · simp only [↓reduceIte] at *
    let A := feMul (feSub P.Y P.X) ypx
    let B := M0
    have hmM1 : ModP (M1 : Int) (-(A : Int)) := by
      have h1 := (modP_of_natMod (hM1.trans (Nat.mod_eq_of_lt (feMul_lt' _ _)).symm)).trans
        (modP_feMul U1 ypx)
      have hU : ModP (U1 : Int) (-((feSub P.Y P.X : Nat) : Int)) := by
        have h2 := (modP_of_natMod (hU1.trans (Nat.mod_eq_of_lt (feSub_lt' _ _)).symm)).trans
          (modP_feSub P.X P.Y)
        have h3 := modP_neg (modP_feSub P.Y P.X)
        have h4 : -((P.Y : Int) - (P.X : Int)) = (P.X : Int) - (P.Y : Int) := by omega
        rw [h4] at h3
        exact h2.trans h3.symm
      have h2 := modP_mul hU (rfl : ModP (ypx : Int) (ypx : Int))
      rw [Int.neg_mul] at h2
      have h3 := modP_neg (modP_feMul (feSub P.Y P.X) ypx)
      exact h1.trans (h2.trans h3.symm)
    have hE' : E % p25519 = feSub B A := by
      rw [hE]
      have h1 := (modP_feAdd M0 M1).trans (modP_add rfl hmM1)
      have h2 : (M0 : Int) + -(A : Int) = (M0 : Int) - (A : Int) := by omega
      rw [h2] at h1
      have h3 := natMod_of_modP (h1.trans (modP_feSub M0 A).symm)
      rwa [Nat.mod_eq_of_lt (feAdd_lt' _ _), Nat.mod_eq_of_lt (feSub_lt' _ _)] at h3
    have hH' : H % p25519 = feAdd B A := by
      rw [hH]
      have h1 := (modP_feSub M0 M1).trans (modP_sub rfl hmM1)
      have h2 : (M0 : Int) - -(A : Int) = (M0 : Int) + (A : Int) := by omega
      rw [h2] at h1
      have h3 := natMod_of_modP (h1.trans (modP_feAdd M0 A).symm)
      rwa [Nat.mod_eq_of_lt (feSub_lt' _ _), Nat.mod_eq_of_lt (feAdd_lt' _ _)] at h3
    exact edExtMadd_valid_equiv hP hQ hYmx hYpx hDxy true
      (A := A) (B := B) (C := C) (D := D) (H := H) (E := E) (F0 := Geff) (G0 := Feff)
      (X3 := X3) (Y3 := Y3) (Z3 := Z3) (T3 := T3)
      (Nat.mod_eq_of_lt (feMul_lt' _ _))
      (by
        rw [hM0]
        exact hmulModL U0 _ ymx hU0)
      hC hD hH' hE' hGeff hFeff
      (by
        rw [hX3, hmulComm]
        rfl)
      (by
        rw [hY3, hmulComm]
        rfl)
      (by rw [hZ3, hmulComm])
      (by rw [hT3, hmulComm])

/-! ## 5. Full-256-Bit `2×6`-Comb Scalar Reconstruction (`0 ≤ r < 2^256`) -/

theorem ed3Comb2x6_reconstruct_all256 (r : Nat) (hr : r < 2 ^ 256) :
    let k := oddAdjustL r
    combHorner 6 22 (combBits 264 k) = (k : Int) ∧
    (combDecodeCmd 6 (combExtractBits 6 22 (combBits 264 k) 1 21)).1 = false :=
  ⟨comb2_reconstruct 6 22 (oddAdjustL r) (by omega) (by omega) (oddAdjustL_odd r)
      (oddAdjustL_lt_pow264 hr),
   comb2_init_nonneg 6 22 (oddAdjustL r) (by omega) (by omega) (oddAdjustL_lt_pow264 hr)⟩

/-! ## 6. Unconditional 590-Step SafeGCD Convergence & Bounds for All `g0 < 2^255` -/

private def divstep2StepOnly (d f g : Int) : Int × Int × Int :=
  if 0 < d ∧ g % 2 = 1 then (2 - d, g, (g - f) / 2)
  else if g % 2 = 1 then (2 + d, f, (g + f) / 2)
  else (2 + d, f, g / 2)

private def divstep2OnlyIter : Nat → Int → Int → Int → Int × Int × Int
  | 0, d, f, g => (d, f, g)
  | n + 1, d, f, g =>
    let (d', f', g') := divstep2StepOnly d f g
    divstep2OnlyIter n d' f' g'

private theorem divstep2OnlyIter_add (m n : Nat) (d f g : Int) :
    divstep2OnlyIter (m + n) d f g =
      let (d1, f1, g1) := divstep2OnlyIter m d f g
      divstep2OnlyIter n d1 f1 g1 := by
  induction m generalizing d f g with
  | zero => simp [divstep2OnlyIter]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [divstep2OnlyIter]
    exact ih ..

private theorem divstep2OnlyIter_eq (n : Nat) (d f g : Int) :
    let (d1, f1, g1, _) := divstep2Iter n d f g
    (d1, f1, g1) = divstep2OnlyIter n d f g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 = k + 1 from rfl, divstep2OnlyIter_add k 1]
    simp only [divstep2Iter]
    rcases hIt : divstep2Iter k d f g with ⟨d1, f1, g1, m1⟩
    rw [hIt] at ih
    rw [← ih]
    simp only [divstep2OnlyIter, divstep2StepOnly,
      LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.divstep2Spec]
    by_cases hd : 0 < d1 <;> by_cases hg : g1 % 2 = 1
    · simp only [hd, hg, and_self, ↓reduceIte]
    · have hg0 : g1 % 2 = 0 := by omega
      simp only [hd, hg0, show (0 : Int) = 1 ↔ False by decide, and_false, ↓reduceIte,
        Int.zero_mul, Int.add_zero]
      exact congrArg (·, f1, g1 / 2) (Int.add_comm d1 2)
    · simp only [hd, hg, false_and, ↓reduceIte, Int.one_mul]
      exact congrArg (·, f1, (g1 + f1) / 2) (Int.add_comm d1 2)
    · have hg0 : g1 % 2 = 0 := by omega
      simp only [hd, hg0, show (0 : Int) = 1 ↔ False by decide, false_and, ↓reduceIte,
        Int.zero_mul, Int.add_zero]
      exact congrArg (·, f1, g1 / 2) (Int.add_comm d1 2)

private def checkOverP18Go : Nat → Nat → Int → Int → Int → Bool
  | 0, _, _, f, g => (f == 1 || f == -1) && (g == 0)
  | rem + 1, k, d, f, g =>
    let t1 := min ((19 - k) / 2 + 2) 8
    let lim : Int := 2 ^ (32 * (t1 + 1) - 1)
    let ok := decide (iabs f < lim) && decide (iabs g < lim)
    let steps := if k < 19 then 30 else 20
    let (d', f', g') := divstep2OnlyIter steps d f g
    ok && checkOverP18Go rem (k + 1) d' f' g'

private def checkOverP18Round (r : Nat) : Bool :=
  checkOverP18Go 20 0 1 (p25519 : Int) ((p25519 + r : Nat) : Int)

private theorem checkOverP18_all :
    (List.range 18).all (fun k => checkOverP18Round (k + 1)) = true := by
  decide +kernel

private theorem checkOverP18Round_sound (r : Nat) (hok : checkOverP18Round r = true)
    (N : Nat) (hN : N = 590) :
    (∀ i, i < 20 →
      let t1 := min ((19 - i) / 2 + 2) 8
      let res := divstep2OnlyIter (30 * i) 1 (p25519 : Int) ((p25519 + r : Nat) : Int)
      iabs res.2.1 < 2 ^ (32 * (t1 + 1) - 1) ∧ iabs res.2.2 < 2 ^ (32 * (t1 + 1) - 1)) ∧
    (let res := divstep2OnlyIter N 1 (p25519 : Int) ((p25519 + r : Nat) : Int)
     (res.2.1 = 1 ∨ res.2.1 = -1) ∧ res.2.2 = 0) := by
  have hadd' : ∀ m n d f g,
      divstep2OnlyIter (m + n) d f g =
        divstep2OnlyIter n (divstep2OnlyIter m d f g).1 (divstep2OnlyIter m d f g).2.1
          (divstep2OnlyIter m d f g).2.2 := fun m n d f g => divstep2OnlyIter_add m n d f g
  have hgo : ∀ (rem k : Nat) (hsum : k + rem = 20) (d f g : Int),
      checkOverP18Go rem k d f g = true →
      (∀ j, k ≤ j → j < 20 →
        let t1 := min ((19 - j) / 2 + 2) 8
        let res := divstep2OnlyIter (30 * (j - k)) d f g
        iabs res.2.1 < 2 ^ (32 * (t1 + 1) - 1) ∧ iabs res.2.2 < 2 ^ (32 * (t1 + 1) - 1)) ∧
      (let total := if k < 20 then 30 * (19 - k) + 20 else 0
       let res := divstep2OnlyIter total d f g
       (res.2.1 = 1 ∨ res.2.1 = -1) ∧ res.2.2 = 0) := by
    intro rem
    induction rem with
    | zero =>
      intro k hsum d f g h
      obtain rfl : k = 20 := by omega
      simp only [checkOverP18Go, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      refine ⟨fun j hj1 hj2 => by omega, ?_⟩
      simp only [show ¬(20 < 20) by omega, ↓reduceIte, divstep2OnlyIter]
      exact h
    | succ m ih =>
      intro k hsum d f g h
      have hk20 : k < 20 := by omega
      simp only [checkOverP18Go, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hf, hg⟩, hnext⟩
      generalize hst : divstep2OnlyIter (if k < 19 then 30 else 20) d f g = nxt at hnext
      rcases nxt with ⟨d', f', g'⟩
      have hrec := ih (k + 1) (by omega) d' f' g' hnext
      constructor
      · intro j hj1 hj2
        by_cases hje : j = k
        · subst hje
          simp only [Nat.sub_self, Nat.mul_zero, divstep2OnlyIter]
          exact ⟨hf, hg⟩
        · have h19 : k < 19 := by omega
          simp only [h19, ↓reduceIte] at hst
          have hrj := hrec.1 j (by omega) hj2
          dsimp only at hrj ⊢
          rw [show 30 * (j - k) = 30 + 30 * (j - (k + 1)) by omega, hadd', hst]
          exact hrj
      · by_cases h19 : k < 19
        · simp only [h19, ↓reduceIte] at hst
          have hlt' : k + 1 < 20 := by omega
          have hr2 := hrec.2
          simp only [hk20, hlt', ↓reduceIte] at hr2 ⊢
          rw [show 30 * (19 - k) + 20 = 30 + (30 * (19 - (k + 1)) + 20) by omega, hadd', hst]
          exact hr2
        · obtain rfl : k = 19 := by omega
          simp only [show ¬(19 < 19) by omega, ↓reduceIte] at hst
          have hr2 := hrec.2
          simp only [show ¬(20 < 20) by omega, show 19 < 20 by omega, ↓reduceIte] at hr2 ⊢
          rw [show 30 * (19 - 19) + 20 = 20 from rfl, hst]
          exact hr2
  have h0 := hgo 20 0 rfl 1 (p25519 : Int) ((p25519 + r : Nat) : Int) hok
  refine ⟨fun i hi => ?_, ?_⟩
  · have := h0.1 i (Nat.zero_le _) hi
    simpa only [Nat.sub_zero] using this
  · have h2 := h0.2
    simp only [show (0 : Nat) < 20 by decide, ↓reduceIte] at h2
    have hEqN : 30 * (19 - 0) + 20 = N := by omega
    generalize hG : 30 * (19 - 0) + 20 = M at h2 hEqN
    exact hEqN ▸ h2

/-- **Unconditional 590-Step SafeGCD Convergence & 20-Round Limb Bounds for All `g0 < 2^255`:**
Covers `Z_folded` directly (`Z_folded < 2^255`, `Z_folded % p25519 ≠ 0`) without requiring a full
`fe_freeze` before Phase 4! -/
theorem divstep2_590_lt_pow255 {g0 : Nat} (hlt : g0 < 2 ^ 255) (hnz : g0 % p25519 ≠ 0) :
    (∀ i, i < 20 →
      let t1 := min ((19 - i) / 2 + 2) 8
      let (_, fi, gi, _) := divstep2Iter (30 * i) 1 (p25519 : Int) (g0 : Int)
      iabs fi < 2 ^ (32 * (t1 + 1) - 1) ∧ iabs gi < 2 ^ (32 * (t1 + 1) - 1)) ∧
    (let (_, f590, g590, _) := divstep2Iter safeGcdSteps590 1 (p25519 : Int) (g0 : Int)
     (f590 = 1 ∨ f590 = -1) ∧ g590 = 0) := by
  have hpeq : LeanQbe.T.Examples.Bignum.p25519 = p25519 := rfl
  by_cases hltP : g0 < p25519
  · have hmod : g0 % p25519 = g0 := Nat.mod_eq_of_lt hltP
    refine ⟨fun i hi => ?_, ?_⟩
    · have hb := divstep2_round_limb_bound safeGcd590Assumptions_proved (hpeq.symm ▸ hnz) i hi
      simpa only [hpeq, hmod] using hb
    · rcases hIt : divstep2Iter safeGcdSteps590 1 (p25519 : Int) (g0 : Int) with ⟨dk, fk, gk, mat⟩
      exact divstep2_590_converges g0 (hpeq.symm ▸ hnz) dk fk gk mat
        (by simpa only [hpeq, hmod] using hIt)
  · have hrGe : 1 ≤ g0 - p25519 := by
      by_cases heq : g0 = p25519
      · rw [heq, Nat.mod_self] at hnz
        exact absurd rfl hnz
      · omega
    have hrLt : g0 - p25519 - 1 < 18 := by
      have hp : p25519 = 2 ^ 255 - 19 := rfl
      omega
    have hall := checkOverP18_all
    simp only [List.all_eq_true, List.mem_range] at hall
    have hok := hall (g0 - p25519 - 1) hrLt
    have hg0 : p25519 + (g0 - p25519 - 1 + 1) = g0 := by omega
    have hN : safeGcdSteps590 = 590 := rfl
    generalize safeGcdSteps590 = N at hN ⊢
    have hsd := checkOverP18Round_sound (g0 - p25519 - 1 + 1) hok N hN
    rw [hg0] at hsd
    refine ⟨fun i hi => ?_, ?_⟩
    · have heq := divstep2OnlyIter_eq (30 * i) 1 (p25519 : Int) (g0 : Int)
      have hb := hsd.1 i hi
      rcases h1 : divstep2Iter (30 * i) 1 (p25519 : Int) (g0 : Int) with ⟨d1, f1, g1, m1⟩
      rw [h1] at heq
      dsimp only at heq hb
      rw [← heq] at hb
      exact hb
    · have hb := hsd.2
      have heq := divstep2OnlyIter_eq N 1 (p25519 : Int) (g0 : Int)
      rcases h1 : divstep2Iter N 1 (p25519 : Int) (g0 : Int) with ⟨d1, f1, g1, m1⟩
      rw [h1] at heq
      dsimp only at heq hb ⊢
      rw [← heq] at hb
      exact hb

/-! ## 7. Phase 5 Affine Point Packing Equals `edScalarmultBaseSpecWords` -/

theorem ed3Phase5_encode_eq_spec (rWords outWords : List (BitVec 32))
    {P : ExtPoint} (hP : P.Valid) (hEq : P.Equiv (edScalarmultBase (limbs32Val rWords)))
    {zInv x y : Nat}
    (hzInv : (zInv * P.Z) % p25519 = 1)
    (hx : x = (P.X * zInv) % p25519)
    (hy : y = (P.Y * zInv) % p25519)
    (houtLen : outWords.length = 8)
    (houtVal : limbs32Val outWords = y + (x % 2) * 2 ^ 255) :
    outWords = edScalarmultBaseSpecWords rWords := by
  have hrBytes : leBytesToNat (words32ToBytes rWords) = limbs32Val rWords := by
    have goR : ∀ ws : List (BitVec 32), leBytesToNat (words32ToBytes ws) = limbs32Val ws := by
      intro ws
      induction ws with
      | nil => rfl
      | cons w rest ih =>
        simp only [words32ToBytes, VexPerspective.u32ToLEBytes, limbs32Val, leBytesToNat,
          List.cons_append, List.nil_append]
        rw [ih]
        have hw : w.toNat =
            (w.extractLsb' 0 8).toNat + 256 * ((w.extractLsb' 8 8).toNat +
              256 * ((w.extractLsb' 16 8).toNat + 256 * (w.extractLsb' 24 8).toNat)) := by
          have hlt := w.isLt
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          omega
        simp only [UInt8.toNat_ofBitVec]
        omega
    exact goR rWords
  have hZinvEq : zInv % p25519 = feInv P.Z % p25519 := by
    have hPinv : (P.Z * feInv P.Z) % p25519 = 1 :=
      Boot0.feMul_feInv (by
        rw [Nat.mod_eq_of_lt hP.1.2.2.1]
        exact hP.2)
    have hm1 : ModP ((zInv : Int) * (P.Z : Int)) ((1 : Nat) : Int) := by
      simpa only [Int.natCast_mul] using
        modP_of_natMod (hzInv.trans (Nat.mod_eq_of_lt (by decide)).symm)
    have hm2 : ModP ((P.Z : Int) * (feInv P.Z : Int)) ((1 : Nat) : Int) := by
      simpa only [Int.natCast_mul] using
        modP_of_natMod (hPinv.trans (Nat.mod_eq_of_lt (by decide)).symm)
    have hstep := modP_mul hm1 (rfl : ModP (feInv P.Z : Int) (feInv P.Z : Int))
    rw [Int.natCast_one, Int.one_mul, Int.mul_assoc] at hstep
    have hstep2 := modP_mul (rfl : ModP (zInv : Int) (zInv : Int)) hm2
    rw [Int.natCast_one, Int.mul_one] at hstep2
    exact natMod_of_modP (hstep2.symm.trans hstep)
  have hxEq : x = feMul P.X (feInv P.Z) := by
    rw [hx]
    unfold feMul
    rw [Nat.mul_mod, hZinvEq, ← Nat.mul_mod]
  have hyEq : y = feMul P.Y (feInv P.Z) := by
    rw [hy]
    unfold feMul
    rw [Nat.mul_mod, hZinvEq, ← Nat.mul_mod]
  have hEnc : edPointEncode P = edPointEncode (edScalarmultBase (limbs32Val rWords)) :=
    edPointEncode_congr hP (Boot0.edScalarmult_valid edPointBase_valid' _) hEq
  have hBytes : words32ToBytes outWords = natToLEBytes 32 (limbs32Val outWords) := by
    have go : ∀ (ws : List (BitVec 32)),
        words32ToBytes ws = natToLEBytes (4 * ws.length) (limbs32Val ws) := by
      intro ws
      induction ws with
      | nil => rfl
      | cons w rest ih =>
        simp only [words32ToBytes, VexPerspective.u32ToLEBytes, limbs32Val, List.length_cons,
          show 4 * (rest.length + 1) = 4 * rest.length + 4 by omega, natToLEBytes, ih,
          List.cons_append, List.nil_append]
        have hw : w.toNat < 2 ^ 32 := w.isLt
        have h0 : (w.toNat + 2 ^ 32 * limbs32Val rest) % 256 = w.toNat % 256 := by omega
        have h1 : (w.toNat + 2 ^ 32 * limbs32Val rest) / 256 % 256 = w.toNat / 256 % 256 := by omega
        have h2 : (w.toNat + 2 ^ 32 * limbs32Val rest) / 256 / 256 % 256 =
            w.toNat / 65536 % 256 := by omega
        have h3 : (w.toNat + 2 ^ 32 * limbs32Val rest) / 256 / 256 / 256 % 256 =
            w.toNat / 16777216 % 256 := by omega
        have h4 : (w.toNat + 2 ^ 32 * limbs32Val rest) / 256 / 256 / 256 / 256 =
            limbs32Val rest := by omega
        rw [h0, h1, h2, h3, h4]
        have hb : ∀ (k d : Nat), d = 2 ^ k →
            UInt8.ofBitVec (w.extractLsb' k 8) = UInt8.ofNat (w.toNat / d % 256) := by
          intro k d hd
          subst hd
          apply UInt8.eq_of_toBitVec_eq
          apply BitVec.eq_of_toNat_eq
          simp only [UInt8.ofNat, UInt8.toBitVec_ofBitVec, BitVec.extractLsb',
            BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          omega
        rw [hb 0 1 rfl, hb 8 256 rfl, hb 16 65536 rfl, hb 24 16777216 rfl]
        simp only [Nat.div_one]
    rw [go outWords, houtLen]
  rw [← bytesToWords32_words32ToBytes outWords, hBytes, houtVal, hxEq, hyEq]
  unfold edScalarmultBaseSpecWords edScalarmultBaseSpec
  rw [hrBytes, ← hEnc]
  unfold edPointEncode
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
