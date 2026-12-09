/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv

@[expose] public section

/-!
# RV32I/M/A Datapath Reference Specifications & Algebraic Kernels
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef`)

Pure-Lean reference specifications and algebraic equivalence theorems (`<= std3`, `0` `sorry`,
`0` `native_decide`) for canonical `Lsu` and `MulDiv` datapath kernels.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.MulDiv

/-- Evaluates the 3-stage `MulDiv` pipeline (`mulStage1Next` → `mulStage2Next` → `qMulWbResult`)
    on unstalled inputs `(op, a, b)`. -/
def mul3StageEval (op : MulOp) (a b : BitVec 32) : BitVec 32 :=
  let s1 := (mulStage1Next (var := QType.interp) (fn := QType.interpFn)
              (.const 0#1) (.const op.toQ) (.const a) (.const b)
              (.const MulStage1State.qtype.default)).interp
  let s2 := (mulStage2Next (var := QType.interp) (fn := QType.interpFn)
              (.const 0#1) (.const s1) (.const MulWbState.qtype.default)).interp
  qMulWbResult.eval (op.toQ, s2.1, s2.2.1, ())

/-- Evaluates the accumulator output of live `MulDiv.divStep`. -/
def divStepAccEval (rs2 acc : BitVec 32) (msb : BitVec 1) : BitVec 32 :=
  (divStep (var := QType.interp) (fn := QType.interpFn)
    (.const rs2) (.const acc) (.const msb)).interp.1

/-! ## 0. Shared BitVec & Exhaustive-Check Helpers -/

private def checkPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | d + 1, lo => checkPow2 p d lo && checkPow2 p d (lo + (1 <<< d))

private theorem checkPow2_sound (p : Nat → Bool) :
    ∀ d lo, checkPow2 p d lo = true → ∀ k, lo ≤ k → k < lo + (1 <<< d) → p k = true
  | 0, lo, h, k, hlo, hhi => by
    simp only [Nat.shiftLeft_zero] at hhi
    have hk : k = lo := by omega
    subst hk; exact h
  | d + 1, lo, h, k, hlo, hhi => by
    simp only [checkPow2, Bool.and_eq_true] at h
    have hpow : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two]
    by_cases hlt : k < lo + (1 <<< d)
    · exact checkPow2_sound p d lo h.1 k hlo hlt
    · exact checkPow2_sound p d (lo + (1 <<< d)) h.2 k (by omega) (by omega)

private theorem bv1_cases (v : BitVec 1) : v = 0#1 ∨ v = 1#1 := by
  have h := v.isLt; by_cases h0 : v.toNat = 0
  · exact .inl (BitVec.eq_of_toNat_eq h0)
  · exact .inr (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat]; omega))

private theorem bv2_cases (v : BitVec 2) : v = 0#2 ∨ v = 1#2 ∨ v = 2#2 ∨ v = 3#2 := by
  have h := v.isLt
  rcases show v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 by omega with
    h0 | h1 | h2 | h3
  · exact .inl (BitVec.eq_of_toNat_eq h0)
  · exact .inr (.inl (BitVec.eq_of_toNat_eq h1))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h2)))
  · exact .inr (.inr (.inr (BitVec.eq_of_toNat_eq h3)))

private theorem bv3_cases (v : BitVec 3) :
    v = 0#3 ∨ v = 1#3 ∨ v = 2#3 ∨ v = 3#3 ∨ v = 4#3 ∨ v = 5#3 ∨ v = 6#3 ∨ v = 7#3 := by
  have h := v.isLt
  rcases show v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 ∨
              v.toNat = 4 ∨ v.toNat = 5 ∨ v.toNat = 6 ∨ v.toNat = 7 by omega with
    h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact .inl (BitVec.eq_of_toNat_eq h0)
  · exact .inr (.inl (BitVec.eq_of_toNat_eq h1))
  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h2)))
  · exact .inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h3))))
  · exact .inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h4)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h5))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h6)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (BitVec.eq_of_toNat_eq h7)))))))

private theorem extractLsb'_one_eq {w : Nat} (k : Nat) (x : BitVec w) :
    x.extractLsb' k 1 = BitVec.ofBool (x.getLsbD k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0; simp

private theorem extractLsb'_one_ne0 {w : Nat} (k : Nat) (x : BitVec w) :
    (x.extractLsb' k 1 != 0#1) = x.getLsbD k := by
  rw [extractLsb'_one_eq]; cases x.getLsbD k <;> decide

private theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) {k : Nat} (hk : w ≤ k) :
    x.getLsbD k = false := by
  change x.toNat.testBit k = false
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hk))

private theorem bv1_one_and (x : BitVec 1) : 1#1 &&& x = x := by revert x; decide

private theorem bv_toInt_cast {m n : Nat} (h : m = n) (x : BitVec m) :
    (x.cast h).toInt = x.toInt := by
  subst h; rfl

/-- Plain-Lean 4-way byte selector `w[8*bs +: 8]`. -/
def selectByte32Fn (bs : BitVec 2) (w : BitVec 32) : BitVec 8 :=
  if bs.getLsbD 1 then
    if bs.getLsbD 0 then w.extractLsb' 24 8 else w.extractLsb' 16 8
  else
    if bs.getLsbD 0 then w.extractLsb' 8 8 else w.extractLsb' 0 8


/-! ## 3. LSU Pure Combinational Kernels (`Lsu.lean`) -/

def rv32ByteMaskSpec (vaLo2 size : BitVec 2) : BitVec 4 :=
  let base : BitVec 4 :=
    if size == 0#2 then 0x1#4
    else if size == 1#2 then 0x3#4
    else 0xF#4
  base <<< vaLo2.toNat

def rv32IsMisalignedSpec (vaLo2 size : BitVec 2) : Bool :=
  (size == 2#2 && vaLo2 != 0#2) || (size == 1#2 && vaLo2.getLsbD 0)

def rv32StoreAlignSpec (size : BitVec 2) (rs2 : BitVec 32) : BitVec 32 :=
  let b0 := rs2.extractLsb' 0 8
  let h0 := rs2.extractLsb' 0 16
  if size == 0#2 then ((b0 ++ b0) ++ (b0 ++ b0)).cast (by decide)
  else if size == 1#2 then (h0 ++ h0).cast (by decide)
  else rs2

def rv32LoadFormatSpec (memWord : BitVec 32) (vaLo2 : BitVec 2) (funct3 : BitVec 3) : BitVec 32 :=
  let b := selectByte32Fn vaLo2 memWord
  let h : BitVec 16 :=
    if vaLo2.getLsbD 1 then memWord.extractLsb' 16 16 else memWord.extractLsb' 0 16
  match funct3 with
  | 0#3 => b.signExtend 32   -- LB
  | 1#3 => h.signExtend 32   -- LH
  | 2#3 => memWord           -- LW
  | 4#3 => b.setWidth 32     -- LBU
  | 5#3 => h.setWidth 32     -- LHU
  | _   => memWord

def rv32aAmoSpec (storeData memData : BitVec 32) (amoSwap : BitVec 1) (amoAlu : BitVec 3)
  : BitVec 32 :=
  if amoSwap != 0#1 then storeData
  else match amoAlu with
  | 0#3 => storeData + memData
  | 1#3 => storeData ^^^ memData
  | 2#3 => storeData ||| memData
  | 3#3 => storeData &&& memData
  | 4#3 => if storeData.slt memData then storeData else memData
  | 5#3 => if storeData.slt memData then memData else storeData
  | 6#3 => if storeData.ult memData then storeData else memData
  | _   => if storeData.ult memData then memData else storeData

theorem lsuByteMask_spec (vaLo2 size : BitVec 2) :
    lsuByteMaskMod.eval (vaLo2, size, ()) = rv32ByteMaskSpec vaLo2 size := by
  revert vaLo2 size; decide

theorem lsuIsMisaligned_spec (vaLo2 size : BitVec 2) :
    (lsuIsMisalignedMod.eval (vaLo2, size, ()) != 0#1) = rv32IsMisalignedSpec vaLo2 size := by
  revert vaLo2 size; decide

theorem lsuStoreAlign_spec (size : BitVec 2) (rs2 : BitVec 32) :
    lsuStoreAlignMod.eval (size, rs2, ()) = rv32StoreAlignSpec size rs2 := by
  rcases bv2_cases size with rfl | rfl | rfl | rfl
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [QCombModule.eval, lsuStoreAlignMod, lsuStoreAlignFn, lsuStoreAlignBody,
      rv32StoreAlignSpec, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp,
      QPath.get, QType.structGetAt]
    simp only [
      show ((0#2 : BitVec 2).extractLsb' 1 1 != 0#1) = false by decide,
      show ((1#2 : BitVec 2).extractLsb' 1 1 != 0#1) = false by decide,
      show ((2#2 : BitVec 2).extractLsb' 1 1 != 0#1) = true  by decide,
      show ((3#2 : BitVec 2).extractLsb' 1 1 != 0#1) = true  by decide,
      show ((0#2 : BitVec 2).extractLsb' 1 1 ||| (0#2 : BitVec 2).extractLsb' 0 1) != 0#1 ↔
        False by decide,
      show ((1#2 : BitVec 2).extractLsb' 1 1 ||| (1#2 : BitVec 2).extractLsb' 0 1) != 0#1 ↔
        True  by decide,
      show ((2#2 : BitVec 2).extractLsb' 1 1 ||| (2#2 : BitVec 2).extractLsb' 0 1) != 0#1 ↔
        True  by decide,
      show ((3#2 : BitVec 2).extractLsb' 1 1 ||| (3#2 : BitVec 2).extractLsb' 0 1) != 0#1 ↔
        True  by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (1#2 == 0#2) = false by decide, show (2#2 == 0#2) = false by decide,
      show (2#2 == 1#2) = false by decide, show (3#2 == 0#2) = false by decide,
      show (3#2 == 1#2) = false by decide,
      BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    try (rcases show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) by omega with
      h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
      <;> first
      | simp [h0, show i < 16 by omega]
      | simp [show ¬(i < 8) by omega, h1b, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
      | simp [show ¬(i < 16) by omega, show i - 16 < 8 by omega, show i - 16 < 16 by omega,
        show 16 + (i - 16) = i by omega]
      | simp [show ¬(i < 16) by omega, show ¬(i - 16 < 8) by omega, show i - 16 < 16 by omega,
              show i - 16 - 8 < 8 by omega, show 8 + (i - 16 - 8) = i - 16 by omega,
              show 24 + (i - 16 - 8) = i by omega])

private theorem bv1_signExtend_getLsbD {w : Nat} (b : BitVec 1) {i : Nat} (hi : i < w) :
    (b.signExtend w).getLsbD i = b.getLsbD 0 := by
  rw [BitVec.getLsbD_signExtend]
  simp only [hi, decide_true, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i < 1
  · have : i = 0 := by omega
    subst this; simp
  · simp [h0]

theorem lsuLoadFormat_spec (memWord : BitVec 32) (vaLo2 : BitVec 2) (funct3 : BitVec 3)
    (hLegal : funct3 = 0#3 ∨ funct3 = 1#3 ∨ funct3 = 2#3 ∨ funct3 = 4#3 ∨ funct3 = 5#3)
    (hAligned : rv32IsMisalignedSpec vaLo2 (funct3.extractLsb' 0 2) = false) :
    lsuLoadFormatMod.eval (memWord, vaLo2, funct3,
      ()) = rv32LoadFormatSpec memWord vaLo2 funct3 := by
  rcases hLegal with rfl | rfl | rfl | rfl | rfl <;>
  rcases bv2_cases vaLo2 with rfl | rfl | rfl | rfl <;>
  (try (simp [rv32IsMisalignedSpec] at hAligned; done))
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [QCombModule.eval, lsuLoadFormatMod, lsuLoadFormatFn, lsuLoadFormatBody, qMux4,
      rv32LoadFormatSpec, selectByte32Fn, QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp,
      QBinop.interp, QPath.get, QType.structGetAt]
    simp only [
      extractLsb'_one_ne0,
      show (0#2 : BitVec 2).getLsbD 0 = false by decide,
      show (0#2 : BitVec 2).getLsbD 1 = false by decide,
      show (1#2 : BitVec 2).getLsbD 0 = true  by decide,
      show (1#2 : BitVec 2).getLsbD 1 = false by decide,
      show (2#2 : BitVec 2).getLsbD 0 = false by decide,
      show (2#2 : BitVec 2).getLsbD 1 = true  by decide,
      show (3#2 : BitVec 2).getLsbD 0 = true  by decide,
      show (3#2 : BitVec 2).getLsbD 1 = true  by decide,
      show (0#3 : BitVec 3).getLsbD 1 = false by decide,
      show (1#3 : BitVec 3).getLsbD 1 = false by decide,
      show (2#3 : BitVec 3).getLsbD 1 = true  by decide,
      show (4#3 : BitVec 3).getLsbD 1 = false by decide,
      show (5#3 : BitVec 3).getLsbD 1 = false by decide,
      show ((0#3 : BitVec 3).extractLsb' 0 2 == 0#2) = true  by decide,
      show ((1#3 : BitVec 3).extractLsb' 0 2 == 0#2) = false by decide,
      show ((2#3 : BitVec 3).extractLsb' 0 2 == 0#2) = false by decide,
      show ((4#3 : BitVec 3).extractLsb' 0 2 == 0#2) = true  by decide,
      show ((5#3 : BitVec 3).extractLsb' 0 2 == 0#2) = false by decide,
      show BitVec.ofBool true = 1#1 by decide, show BitVec.ofBool false = 0#1 by decide,
      show (1#1 != 0#1) = true by decide, show (0#1 != 0#1) = false by decide,
      show ((0#3 : BitVec 3).extractLsb' 2 1) = 0#1 by decide,
      show ((1#3 : BitVec 3).extractLsb' 2 1) = 0#1 by decide,
      show ((4#3 : BitVec 3).extractLsb' 2 1) = 1#1 by decide,
      show ((5#3 : BitVec 3).extractLsb' 2 1) = 1#1 by decide,
      beq_self_eq_true, show ((1#1 : BitVec 1) == 0#1) = false by decide,
      Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, bv1_one_and,
      BitVec.getLsbD_cast, BitVec.getLsbD_append]
    rcases show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 32) by omega with
      h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
    · simp only [h0, show i < 16 by omega, ↓reduceIte, BitVec.getLsbD_signExtend,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
        Nat.zero_add]
    · simp only [show ¬(i < 8) by omega, h1b, ↓reduceIte,
        bv1_signExtend_getLsbD _ (show i - 8 < 8 by omega),
        BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
        show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, show 24 + (i - 8) = 16 + i by omega,
        show (7 : Nat) < 8 by decide, Nat.zero_add]
      try exact (bv_getLsbD_of_ge (memWord.extractLsb' _ 8) (k := i) (by omega)).symm
      try rfl
    · simp only [show ¬(i < 16) by omega, show ¬(i < 8) by omega, ↓reduceIte,
        bv1_signExtend_getLsbD _ (show i - 16 < 16 by omega),
        BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and,
        show i - 16 < 16 by omega, show 16 + (i - 16) = i by omega,
        show (7 : Nat) < 8 by decide, Nat.zero_add]
      try exact (bv_getLsbD_of_ge (memWord.extractLsb' _ 8) (k := i) (by omega)).symm
      try exact (bv_getLsbD_of_ge (memWord.extractLsb' _ 16) (k := i) (by omega)).symm
      try rfl

/-- **Theorem (`amoAlu_spec`):** `amoAluMod.eval` matches exact RV32A `AMOSWAP`/`ADD`/`XOR`/`OR`/
`AND`/`MIN`/`MAX`/`MINU`/`MAXU` for all `storeData`, `memData`, `amoSwap`, `amoAlu`. -/
theorem amoAlu_spec (storeData memData : BitVec 32) (amoSwap : BitVec 1) (amoAlu : BitVec 3) :
    amoAluMod.eval (storeData, memData, amoSwap, amoAlu, ()) =
      rv32aAmoSpec storeData memData amoSwap amoAlu := by
  rcases bv1_cases amoSwap with rfl | rfl <;>
  rcases bv3_cases amoAlu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hSlt : storeData.slt memData <;>
    cases hUlt : storeData.ult memData <;>
    (dsimp only [QCombModule.eval, amoAluMod, amoAluFn, amoAluBody, rv32aAmoSpec,
      QFns.interp, QEExpr.interp, QExpr.interp, QUnop.interp, QBinop.interp, QPath.get,
      QType.structGetAt];
     simp [hSlt, hUlt])


/-! ## 4. RV32M 3-Stage Multiplier (`MulDiv.lean`): Exact 64-Bit Algebraic Spec -/

/-- Plain-Lean RV32M multiplier specification (`MUL`, `MULH`, `MULHSU`, `MULHU`). -/
def rv32mMulSpec (op : MulOp) (a b : BitVec 32) : BitVec 32 :=
  let a64 : BitVec 64 := match op with
    | .mulh | .mulhsu => a.signExtend 64
    | .mul  | .mulhu  => a.setWidth 64
  let b64 : BitVec 64 := match op with
    | .mulh => b.signExtend 64
    | _     => b.setWidth 64
  let prod64 := a64 * b64
  match op with
  | .mul => prod64.extractLsb' 0 32
  | _    => prod64.extractLsb' 32 32

private theorem int_mul_le_of_nonneg {a b A B : Int}
    (ha0 : 0 ≤ a) (ha : a ≤ A) (hb0 : 0 ≤ b) (hb : b ≤ B) : a * b ≤ A * B := by
  have h1 : a * b ≤ a * B := Int.mul_le_mul_of_nonneg_left hb ha0
  have h2 : a * B ≤ A * B := Int.mul_le_mul_of_nonneg_right ha (by omega)
  omega

private theorem int_mul_signed_bounds {u s : Int}
    (hu0 : 0 ≤ u) (hu : u < 2 ^ 16) (hs0 : -(2 ^ 15 : Int) ≤ s) (hs : s < 2 ^ 16) :
    -(2 ^ 31 : Int) ≤ u * s ∧ u * s < 2 ^ 32 := by
  constructor
  · by_cases hpos : 0 ≤ s
    · have := Int.mul_nonneg hu0 hpos; omega
    · have h1 := int_mul_le_of_nonneg hu0 (show u ≤ 2 ^ 16 - 1 by omega)
        (show 0 ≤ -s by omega) (show -s ≤ 2 ^ 15 by omega)
      rw [Int.mul_neg] at h1; omega
  · by_cases hpos : 0 ≤ s
    · have h1 := int_mul_le_of_nonneg hu0 (show u ≤ 2 ^ 16 - 1 by omega)
        hpos (show s ≤ 2 ^ 16 - 1 by omega)
      omega
    · have h1 := Int.mul_nonneg hu0 (show 0 ≤ -s by omega)
      rw [Int.mul_neg] at h1; omega

private theorem bv32_split_zext (x : BitVec 32) :
    (x.setWidth 64).toInt =
      ((x.extractLsb' 16 16).setWidth 64).toInt * 2 ^ 16 +
        ((x.extractLsb' 0 16).setWidth 64).toInt := by
  have hx := x.isLt
  have h1 : (x.setWidth 64).toInt = x.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
    omega
  have hhi : ((x.extractLsb' 16 16).setWidth 64).toInt = (x.toNat / 2 ^ 16) := by
    have hlt : x.toNat / 2 ^ 16 < 2 ^ 16 := by omega
    rw [BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : x.toNat / 2 ^ 16 < 2 ^ 64)]
    omega
  have hlo : ((x.extractLsb' 0 16).setWidth 64).toInt = (x.toNat % 2 ^ 16) := by
    have hlt : x.toNat % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    rw [BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.mod_eq_of_lt (by omega : x.toNat % 2 ^ 16 < 2 ^ 64)]
    omega
  rw [h1, hhi, hlo]; omega

private theorem bv32_split_sext (x : BitVec 32) :
    (x.signExtend 64).toInt =
      ((x.extractLsb' 16 16).signExtend 64).toInt * 2 ^ 16 +
        ((x.extractLsb' 0 16).setWidth 64).toInt := by
  have hx := x.isLt
  rw [BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
      BitVec.toInt_signExtend_of_le (by decide : 16 ≤ 64)]
  have hlo : ((x.extractLsb' 0 16).setWidth 64).toInt = (x.toNat % 2 ^ 16) := by
    have hlt : x.toNat % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    rw [BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.mod_eq_of_lt (by omega : x.toNat % 2 ^ 16 < 2 ^ 64)]
    omega
  rw [hlo, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have hhi_nat : (x.extractLsb' 16 16).toNat = x.toNat / 2 ^ 16 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  rw [hhi_nat]
  by_cases hneg : 2 * x.toNat < 2 ^ 32
  · have hneg16 : 2 * (x.toNat / 2 ^ 16) < 2 ^ 16 := by omega
    simp only [hneg, hneg16, ↓reduceIte]; omega
  · have hneg16 : ¬(2 * (x.toNat / 2 ^ 16) < 2 ^ 16) := by omega
    simp only [hneg, hneg16, ↓reduceIte]; omega

private theorem bv16_zext64_bounds (v : BitVec 16) :
    0 ≤ (v.setWidth 64).toInt ∧ (v.setWidth 64).toInt < 2 ^ 16 := by
  have hv := v.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]
  have hlt : 2 * v.toNat < 2 ^ 64 := by omega
  simp only [hlt, ↓reduceIte]; omega

private theorem bv16_sext64_bounds (v : BitVec 16) :
    -(2 ^ 15 : Int) ≤ (v.signExtend 64).toInt ∧ (v.signExtend 64).toInt < 2 ^ 16 := by
  have hv := v.isLt
  rw [BitVec.toInt_signExtend_of_le (by decide : 16 ≤ 64), BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * v.toNat < 2 ^ 16
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

private theorem ext17_false_eq (hi16 : BitVec 16) :
    ((0#1 ++ hi16).cast (by decide : 1 + 16 = 17)).signExtend 64 = hi16.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases h16 : i < 16
  · simp [h16, show i < 17 by omega]
  · simp only [h16, show ¬(16 < 16) by omega, ↓reduceIte, Nat.sub_self, BitVec.getLsbD_zero]
    by_cases h17 : i < 17
    · have : i = 16 := by omega
      subst this; simp
    · simp [h17, bv_getLsbD_of_ge hi16 (k := i) (by omega)]

private theorem ext17_true_eq (hi16 : BitVec 16) :
    ((hi16.extractLsb' 15 1 ++ hi16).cast (by decide : 1 + 16 = 17)).signExtend 64 =
      hi16.signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  by_cases h16 : i < 16
  · simp [h16, show i < 17 by omega]
  · by_cases h17 : i < 17
    · have : i = 16 := by omega
      subst this; simp
    · simp [h16, h17]

private theorem int_bmod_eq_of_emod_eq {n : Nat} {a b : Int}
    (h : a % (n : Int) = b % (n : Int)) : a.bmod n = b.bmod n := by
  unfold Int.bmod; rw [h]

private theorem bmod_emod_pow2 (k : Nat) (x : Int) :
    (x.bmod (2 ^ k)) % (2 ^ k : Int) = x % (2 ^ k : Int) := by
  have h := @Int.bmod_emod x (2 ^ k); simpa using h

private theorem bv64_toInt_setWidth (x : BitVec 64) {w : Nat} (hw : w ≤ 64) :
    (x.setWidth w).toInt = x.toInt.bmod (2 ^ w) := by
  rw [BitVec.toInt_setWidth]
  apply int_bmod_eq_of_emod_eq
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : 2 * x.toNat < 2 ^ 64
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have hdiv : ((2 ^ w : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) :=
      Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hw)
    rcases hdiv with ⟨q, hq⟩
    rw [hq, Int.sub_mul_emod_self_left]

private theorem bv_ofNat_mul_eq {m n w : Nat} (x : BitVec m) (y : BitVec n) :
    BitVec.ofNat w (x.toNat * y.toNat) = x.setWidth w * y.setWidth w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mul_mod]

private theorem mul_karatsuba_64 (aHi bHi aLo bLo : BitVec 64)
    (haLo : 0 ≤ aLo.toInt ∧ aLo.toInt < 2 ^ 16)
    (hbLo : 0 ≤ bLo.toInt ∧ bLo.toInt < 2 ^ 16)
    (haHi : -(2 ^ 15 : Int) ≤ aHi.toInt ∧ aHi.toInt < 2 ^ 16)
    (hbHi : -(2 ^ 15 : Int) ≤ bHi.toInt ∧ bHi.toInt < 2 ^ 16) :
    let ll : BitVec 32 := (aLo * bLo).setWidth 32
    let lh : BitVec 34 := (aLo * bHi).setWidth 34
    let hl : BitVec 34 := (aHi * bLo).setWidth 34
    let hh : BitVec 32 := (aHi * bHi).setWidth 32
    let low52 : BitVec 52 :=
      ll.setWidth 52 + ((lh ++ 0#16).cast (by decide : 34 + 16 = 50)).signExtend 52 +
        ((hl ++ 0#16).cast (by decide : 34 + 16 = 50)).signExtend 52
    low52.signExtend 64 + ((hh ++ 0#32).cast (by decide : 32 + 32 = 64)) =
      (aHi * (2 ^ 16 : BitVec 64) + aLo) * (bHi * (2 ^ 16 : BitVec 64) + bLo) := by
  intro ll lh hl hh low52
  apply BitVec.eq_of_toInt_eq
  have hll_prod : 0 ≤ aLo.toInt * bLo.toInt ∧ aLo.toInt * bLo.toInt < 2 ^ 32 :=
    ⟨Int.mul_nonneg haLo.1 hbLo.1,
     by have := int_mul_le_of_nonneg haLo.1 (show aLo.toInt ≤ 2 ^ 16 - 1 by omega)
          hbLo.1 (show bLo.toInt ≤ 2 ^ 16 - 1 by omega); omega⟩
  have hlh_prod : -(2 ^ 31 : Int) ≤ aLo.toInt * bHi.toInt ∧ aLo.toInt * bHi.toInt < 2 ^ 32 :=
    int_mul_signed_bounds haLo.1 haLo.2 hbHi.1 hbHi.2
  have hhl_prod : -(2 ^ 31 : Int) ≤ aHi.toInt * bLo.toInt ∧ aHi.toInt * bLo.toInt < 2 ^ 32 := by
    rw [Int.mul_comm]; exact int_mul_signed_bounds hbLo.1 hbLo.2 haHi.1 haHi.2
  have hll_val : (ll.setWidth 52).toInt = aLo.toInt * bLo.toInt := by
    have hmul : (aLo * bLo).toNat = (aLo.toInt * bLo.toInt).toNat := by
      have : (aLo * bLo).toInt = aLo.toInt * bLo.toInt := by
        rw [BitVec.toInt_mul]; exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [BitVec.toInt_eq_toNat_cond] at this
      have hlt : 2 * (aLo * bLo).toNat < 2 ^ 64 := by omega
      simp only [hlt, ↓reduceIte] at this; omega
    have hll_nat : ll.toNat = (aLo.toInt * bLo.toInt).toNat := by
      simp only [ll, BitVec.toNat_setWidth, hmul,
        Nat.mod_eq_of_lt (by omega : (aLo.toInt * bLo.toInt).toNat < 2 ^ 32)]
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, hll_nat,
        Nat.mod_eq_of_lt (by omega : (aLo.toInt * bLo.toInt).toNat < 2 ^ 52)]
    have hlt52 : 2 * (aLo.toInt * bLo.toInt).toNat < 2 ^ 52 := by omega
    simp only [hlt52, ↓reduceIte]; omega
  have hlh_val : (((lh ++ 0#16).cast (by decide : 34 + 16 = 50)).signExtend 52).toInt =
      aLo.toInt * bHi.toInt * 2 ^ 16 := by
    have hlh_int : lh.toInt = aLo.toInt * bHi.toInt := by
      have h64 : (aLo * bHi).toInt = aLo.toInt * bHi.toInt := by
        rw [BitVec.toInt_mul]; exact Int.bmod_eq_of_le (by omega) (by omega)
      dsimp only [lh]; rw [bv64_toInt_setWidth _ (by decide), h64]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [BitVec.toInt_signExtend_of_le (by decide : 50 ≤ 52), bv_toInt_cast]
    have hsh : (lh ++ 0#16).toInt = lh.toInt * 2 ^ 16 := by
      rw [BitVec.toInt_append]; simp
      omega
    rw [hsh, hlh_int]
  have hhl_val : (((hl ++ 0#16).cast (by decide : 34 + 16 = 50)).signExtend 52).toInt =
      aHi.toInt * bLo.toInt * 2 ^ 16 := by
    have hhl_int : hl.toInt = aHi.toInt * bLo.toInt := by
      have h64 : (aHi * bLo).toInt = aHi.toInt * bLo.toInt := by
        rw [BitVec.toInt_mul]; exact Int.bmod_eq_of_le (by omega) (by omega)
      dsimp only [hl]; rw [bv64_toInt_setWidth _ (by decide), h64]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [BitVec.toInt_signExtend_of_le (by decide : 50 ≤ 52), bv_toInt_cast]
    have hsh : (hl ++ 0#16).toInt = hl.toInt * 2 ^ 16 := by
      rw [BitVec.toInt_append]; simp
      omega
    rw [hsh, hhl_int]
  have hlow52 : low52.toInt =
      aLo.toInt * bLo.toInt + aLo.toInt * bHi.toInt * 2 ^ 16 + aHi.toInt * bLo.toInt * 2 ^ 16 := by
    simp only [low52, BitVec.toInt_add, hll_val, hlh_val, hhl_val]
    have hInner : (aLo.toInt * bLo.toInt + aLo.toInt * bHi.toInt * 2 ^ 16).bmod (2 ^ 52) =
        aLo.toInt * bLo.toInt + aLo.toInt * bHi.toInt * 2 ^ 16 :=
      Int.bmod_eq_of_le (by omega) (by omega)
    rw [hInner]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hhh_mod : (((hh ++ 0#32).cast (by decide : 32 + 32 = 64))).toInt % (2 ^ 64 : Int) =
      (aHi.toInt * bHi.toInt * 2 ^ 32) % (2 ^ 64 : Int) := by
    rw [bv_toInt_cast, BitVec.toInt_append]
    simp only [show (32 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_zero,
      Int.ofNat_zero, Int.add_zero, Int.mul_comm (2 ^ 32 : Int) hh.toInt]
    have hhh_int : hh.toInt % (2 ^ 32 : Int) = (aHi.toInt * bHi.toInt) % (2 ^ 32 : Int) := by
      dsimp only [hh]; rw [bv64_toInt_setWidth _ (by decide), BitVec.toInt_mul]
      rw [bmod_emod_pow2 32]
      have hdiv : (2 ^ 32 : Int) ∣ (2 ^ 64 : Int) := by decide
      rw [← Int.emod_emod_of_dvd _ hdiv, bmod_emod_pow2 64, Int.emod_emod_of_dvd _ hdiv]
    have hMul32 : ∀ z : Int,
      (z * 2 ^ 32) % (2 ^ 64 : Int) = (z % (2 ^ 32 : Int)) * 2 ^ 32 := fun z => by
      have := Int.mul_emod_mul_of_pos (a := (2 ^ 32 : Int)) (b := z) (c :=
        (2 ^ 32 : Int)) (by decide)
      have h64 : (2 ^ 32 : Int) * (2 ^ 32 : Int) = (2 ^ 64 : Int) := by decide
      rw [Int.mul_comm z, Int.mul_comm (z % _), ← h64]; exact this
    rw [hMul32 hh.toInt, hMul32 (aHi.toInt * bHi.toInt), hhh_int]
  rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by decide : 52 ≤ 64), hlow52]
  rw [BitVec.toInt_mul, BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_mul, BitVec.toInt_mul]
  have h216 : (2 ^ 16 : BitVec 64).toInt = 2 ^ 16 := by decide
  rw [h216]
  apply int_bmod_eq_of_emod_eq
  have hAlg : (aHi.toInt * 2 ^ 16 + aLo.toInt) * (bHi.toInt * 2 ^ 16 + bLo.toInt) =
      (aLo.toInt * bLo.toInt + aLo.toInt * bHi.toInt * 2 ^ 16 + aHi.toInt * bLo.toInt * 2 ^ 16) +
      aHi.toInt * bHi.toInt * 2 ^ 32 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : aHi.toInt * 2 ^ 16 * (bHi.toInt * 2 ^ 16) = aHi.toInt * bHi.toInt * 2 ^ 32 := by
      calc aHi.toInt * 2 ^ 16 * (bHi.toInt * 2 ^ 16)
          = aHi.toInt * (2 ^ 16 * bHi.toInt * 2 ^ 16) := by rw [Int.mul_assoc, Int.mul_assoc]
        _ = aHi.toInt * (bHi.toInt * (2 ^ 16 * 2 ^ 16)) := by rw [Int.mul_comm (2 ^ 16) bHi.toInt,
          Int.mul_assoc]
        _ = aHi.toInt * bHi.toInt * 2 ^ 32 := by rw [← Int.mul_assoc]; rfl
    have h2 : aHi.toInt * 2 ^ 16 * bLo.toInt = aHi.toInt * bLo.toInt * 2 ^ 16 := by
      rw [Int.mul_assoc, Int.mul_comm (2 ^ 16) bLo.toInt, ← Int.mul_assoc]
    have h3 : aLo.toInt * (bHi.toInt * 2 ^ 16) = aLo.toInt * bHi.toInt * 2 ^ 16 := by
      rw [← Int.mul_assoc]
    rw [h1, h2, h3]; omega
  have hMod : ((aLo.toInt * bLo.toInt + aLo.toInt * bHi.toInt * 2 ^ 16 +
    aHi.toInt * bLo.toInt * 2 ^ 16) +
      ((hh ++ 0#32).cast (by decide : 32 + 32 = 64)).toInt) % (2 ^ 64 : Int) =
      ((aHi.toInt * 2 ^ 16 + aLo.toInt) * (bHi.toInt * 2 ^ 16 + bLo.toInt)) % (2 ^ 64 : Int) := by
    rw [hAlg, Int.add_emod, hhh_mod, ← Int.add_emod]
  have hRhs : (((aHi.toInt * 2 ^ 16).bmod (2 ^ 64) + aLo.toInt).bmod (2 ^ 64) *
      ((bHi.toInt * 2 ^ 16).bmod (2 ^ 64) + bLo.toInt).bmod (2 ^ 64)) % (2 ^ 64 : Int) =
      ((aHi.toInt * 2 ^ 16 + aLo.toInt) * (bHi.toInt * 2 ^ 16 + bLo.toInt)) % (2 ^ 64 : Int) := by
    rw [Int.mul_emod, bmod_emod_pow2, bmod_emod_pow2]
    have hA : ((aHi.toInt * 2 ^ 16).bmod (2 ^ 64) + aLo.toInt) % (2 ^ 64 : Int) =
        (aHi.toInt * 2 ^ 16 + aLo.toInt) % (2 ^ 64 : Int) := by
      rw [Int.add_emod, bmod_emod_pow2, ← Int.add_emod]
    have hB : ((bHi.toInt * 2 ^ 16).bmod (2 ^ 64) + bLo.toInt) % (2 ^ 64 : Int) =
        (bHi.toInt * 2 ^ 16 + bLo.toInt) % (2 ^ 64 : Int) := by
      rw [Int.add_emod, bmod_emod_pow2, ← Int.add_emod]
    rw [hA, hB, ← Int.mul_emod]
  exact hMod.trans hRhs.symm

private theorem mul_setWidth_trunc {w : Nat} (hw : w ≤ 64) (x y : BitVec 64) :
    x.setWidth w * y.setWidth w = (x * y).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_mul]
  have hdiv : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  rw [Nat.mod_mod_of_dvd _ hdiv, ← Nat.mul_mod]

private theorem bv_sext_setWidth_of_le {w m n : Nat} (_hwm : w ≤ m) (hmn : m ≤ n) (x : BitVec w) :
    (x.signExtend n).setWidth m = x.signExtend m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    show i < n by omega]

private theorem bv_zext_setWidth_of_le {w m n : Nat} (_hwm : w ≤ m) (hmn : m ≤ n) (x : BitVec w) :
    (x.setWidth n).setWidth m = x.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, show i < n by omega]

private theorem bv32_zext64_eq_split (x : BitVec 32) :
    (x.extractLsb' 16 16).setWidth 64 * (2 ^ 16 : BitVec 64) + (x.extractLsb' 0 16).setWidth 64 =
      x.setWidth 64 := by
  apply BitVec.eq_of_toInt_eq
  rw [bv32_split_zext, BitVec.toInt_add, BitVec.toInt_mul]
  have h216 : (2 ^ 16 : BitVec 64).toInt = 2 ^ 16 := by decide
  rw [h216]
  have hhi := bv16_zext64_bounds (x.extractLsb' 16 16)
  have hlo := bv16_zext64_bounds (x.extractLsb' 0 16)
  have hMul : (((x.extractLsb' 16 16).setWidth 64).toInt * 2 ^ 16).bmod (2 ^ 64) =
      ((x.extractLsb' 16 16).setWidth 64).toInt * 2 ^ 16 := Int.bmod_eq_of_le (by omega) (by omega)
  rw [hMul]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv32_sext64_eq_split (x : BitVec 32) :
    (x.extractLsb' 16 16).signExtend 64 * (2 ^ 16 : BitVec 64) + (x.extractLsb' 0 16).setWidth 64 =
      x.signExtend 64 := by
  apply BitVec.eq_of_toInt_eq
  rw [bv32_split_sext, BitVec.toInt_add, BitVec.toInt_mul]
  have h216 : (2 ^ 16 : BitVec 64).toInt = 2 ^ 16 := by decide
  rw [h216]
  have hhi := bv16_sext64_bounds (x.extractLsb' 16 16)
  have hlo := bv16_zext64_bounds (x.extractLsb' 0 16)
  have hMul : (((x.extractLsb' 16 16).signExtend 64).toInt * 2 ^ 16).bmod (2 ^ 64) =
      ((x.extractLsb' 16 16).signExtend 64).toInt * 2 ^ 16 :=
        Int.bmod_eq_of_le (by omega) (by omega)
  rw [hMul]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- **Theorem (`mul_3stage_spec`):** The 3-stage `16×16` Karatsuba multiplier `qRv32mMul3Stage`
equals the exact full 64-bit RV32M `MUL`/`MULH`/`MULHSU`/`MULHU` specification for **all**
`op : MulOp` and `a b : BitVec 32`. -/
theorem mul_3stage_spec (op : MulOp) (a b : BitVec 32) :
    mul3StageEval op a b = rv32mMulSpec op a b := by
  have hMulLL : (a.extractLsb' 0 16).setWidth 32 * (b.extractLsb' 0 16).setWidth 32 =
      ((a.extractLsb' 0 16).setWidth 64 * (b.extractLsb' 0 16).setWidth 64).setWidth 32 := by
    rw [← mul_setWidth_trunc (by decide : 32 ≤ 64),
        bv_zext_setWidth_of_le (by decide) (by decide),
        bv_zext_setWidth_of_le (by decide) (by decide)]
  have hMulHL : ∀ (a17 : BitVec 17),
      (a17.signExtend 34).setWidth 34 * ((b.extractLsb' 0 16).setWidth 34).setWidth 34 =
        (a17.signExtend 64 * (b.extractLsb' 0 16).setWidth 64).setWidth 34 := fun a17 => by
    simp only [BitVec.setWidth_eq]
    rw [← mul_setWidth_trunc (by decide : 34 ≤ 64),
        bv_sext_setWidth_of_le (by decide) (by decide),
        bv_zext_setWidth_of_le (by decide) (by decide)]
  have hMulLH : ∀ (b17 : BitVec 17),
      ((a.extractLsb' 0 16).setWidth 34).setWidth 34 * (b17.signExtend 34).setWidth 34 =
        ((a.extractLsb' 0 16).setWidth 64 * b17.signExtend 64).setWidth 34 := fun b17 => by
    simp only [BitVec.setWidth_eq]
    rw [← mul_setWidth_trunc (by decide : 34 ≤ 64),
        bv_zext_setWidth_of_le (by decide) (by decide),
        bv_sext_setWidth_of_le (by decide) (by decide)]
  have hMulHH : ∀ (a17 b17 : BitVec 17),
      (a17.signExtend 32).setWidth 32 * (b17.signExtend 32).setWidth 32 =
        (a17.signExtend 64 * b17.signExtend 64).setWidth 32 := fun a17 b17 => by
    simp only [BitVec.setWidth_eq]
    rw [← mul_setWidth_trunc (by decide : 32 ≤ 64),
        bv_sext_setWidth_of_le (by decide) (by decide),
        bv_sext_setWidth_of_le (by decide) (by decide)]
  have hEval : ∀ (sA sB : Bool) (hi : Bool),
      (let a17 : BitVec 17 := BitVec.cast (by decide : 1 + 16 = 17)
         ((if sA then (a.extractLsb' 16 16).extractLsb' 15 1 else 0#1) ++ a.extractLsb' 16 16)
       let b17 : BitVec 17 := BitVec.cast (by decide : 1 + 16 = 17)
         ((if sB then (b.extractLsb' 16 16).extractLsb' 15 1 else 0#1) ++ b.extractLsb' 16 16)
       let ll : BitVec 32 :=
         BitVec.ofNat 32 ((a.extractLsb' 0 16).toNat * (b.extractLsb' 0 16).toNat)
       let lh : BitVec 34 :=
         BitVec.ofNat 34 (((a.extractLsb' 0 16).setWidth 34).toNat * (b17.signExtend 34).toNat)
       let hl : BitVec 34 :=
         BitVec.ofNat 34 ((a17.signExtend 34).toNat * ((b.extractLsb' 0 16).setWidth 34).toNat)
       let hh : BitVec 32 := BitVec.ofNat 32 ((a17.signExtend 32).toNat * (b17.signExtend 32).toNat)
       let low52 : BitVec 52 :=
         ll.setWidth 52 + ((lh ++ 0#16).cast (by decide : 34 + 16 = 50)).signExtend 52 +
           ((hl ++ 0#16).cast (by decide : 34 + 16 = 50)).signExtend 52
       let full64 : BitVec 64 := low52.signExtend 64 + (hh ++ 0#32).cast (by decide : 32 + 32 = 64)
       if hi then full64.extractLsb' 32 32 else full64.extractLsb' 0 32) =
      (let a64 := if sA then a.signExtend 64 else a.setWidth 64
       let b64 := if sB then b.signExtend 64 else b.setWidth 64
       if hi then (a64 * b64).extractLsb' 32 32 else (a64 * b64).extractLsb' 0 32) := by
    intro sA sB hi
    cases sA <;> cases sB <;> cases hi <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, bv_ofNat_mul_eq, hMulLL, hMulHL, hMulLH, hMulHH,
      ext17_false_eq, ext17_true_eq];
     congr 1;
     first
     | (rw [mul_karatsuba_64 _ _ _ _ (bv16_zext64_bounds _) (bv16_zext64_bounds _)
            (by have := bv16_zext64_bounds (a.extractLsb' 16 16); omega)
            (by have := bv16_zext64_bounds (b.extractLsb' 16 16); omega),
            bv32_zext64_eq_split, bv32_zext64_eq_split])
     | (rw [mul_karatsuba_64 _ _ _ _ (bv16_zext64_bounds _) (bv16_zext64_bounds _)
            (bv16_sext64_bounds _) (bv16_sext64_bounds _),
            bv32_sext64_eq_split, bv32_sext64_eq_split])
     | (rw [mul_karatsuba_64 _ _ _ _ (bv16_zext64_bounds _) (bv16_zext64_bounds _)
            (bv16_sext64_bounds _)
            (by have := bv16_zext64_bounds (b.extractLsb' 16 16); omega),
            bv32_sext64_eq_split, bv32_zext64_eq_split])
     | (rw [mul_karatsuba_64 _ _ _ _ (bv16_zext64_bounds _) (bv16_zext64_bounds _)
            (by have := bv16_zext64_bounds (a.extractLsb' 16 16); omega)
            (bv16_sext64_bounds _),
            bv32_zext64_eq_split, bv32_sext64_eq_split]))
  have hSignA : ∀ o : MulOp,
      (mulSignA (var := QType.interp) (fn := QType.interpFn) (.var o.toQ)).interp =
        match o with | .mulh | .mulhsu => 1#1 | _ => 0#1 := fun o => by cases o <;> decide
  have hSignB : ∀ o : MulOp,
      (mulSignB (var := QType.interp) (fn := QType.interpFn) (.var o.toQ)).interp =
        match o with | .mulh => 1#1 | _ => 0#1 := fun o => by cases o <;> decide
  have hBody : ∀ (o : MulOp),
      mul3StageEval o a b =
        (let sA := (mulSignA (var := QType.interp) (fn := QType.interpFn) (.var o.toQ)).interp
         let sB := (mulSignB (var := QType.interp) (fn := QType.interpFn) (.var o.toQ)).interp
         let a17 : BitVec 17 := BitVec.cast (by decide : 1 + 16 = 17)
           ((sA &&& (a.extractLsb' 16 16).extractLsb' 15 1) ++ a.extractLsb' 16 16)
         let b17 : BitVec 17 := BitVec.cast (by decide : 1 + 16 = 17)
           ((sB &&& (b.extractLsb' 16 16).extractLsb' 15 1) ++ b.extractLsb' 16 16)
         let ll : BitVec 32 :=
           BitVec.ofNat 32 ((a.extractLsb' 0 16).toNat * (b.extractLsb' 0 16).toNat)
         let lh : BitVec 34 :=
           BitVec.ofNat 34 (((a.extractLsb' 0 16).setWidth 34).toNat * (b17.signExtend 34).toNat)
         let hl : BitVec 34 :=
           BitVec.ofNat 34 ((a17.signExtend 34).toNat * ((b.extractLsb' 0 16).setWidth 34).toNat)
         let hh : BitVec 32 :=
           BitVec.ofNat 32 ((a17.signExtend 32).toNat * (b17.signExtend 32).toNat)
         let low52 : BitVec 52 :=
           ll.setWidth 52 + ((lh ++ 0#16).cast (by decide : 34 + 16 = 50)).signExtend 52 +
             ((hl ++ 0#16).cast (by decide : 34 + 16 = 50)).signExtend 52
         let full64 : BitVec 64 :=
           low52.signExtend 64 + (hh ++ 0#32).cast (by decide : 32 + 32 = 64)
         if BitVec.ofBool (@BEq.beq (BitVec 2) _ o.toQ 0#2) !=
           0#1 then full64.extractLsb' 0 32 else full64.extractLsb' 32 32) := by
    intro o
    cases o <;> rfl
  rw [hBody op, hSignA op, hSignB op]
  cases op with
  | mul =>
    dsimp only [rv32mMulSpec]
    simp only [show (BitVec.ofBool (@BEq.beq (BitVec 2) _ MulOp.mul.toQ 0#2) !=
      0#1) = true by decide, ↓reduceIte, BitVec.zero_and]
    have h := hEval false false false; dsimp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
  | mulh =>
    dsimp only [rv32mMulSpec]
    simp only [show (BitVec.ofBool (@BEq.beq (BitVec 2) _ MulOp.mulh.toQ 0#2) !=
      0#1) = false by decide, Bool.false_eq_true, ↓reduceIte, bv1_one_and]
    have h := hEval true true true; dsimp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
  | mulhsu =>
    dsimp only [rv32mMulSpec]
    simp only [show (BitVec.ofBool (@BEq.beq (BitVec 2) _ MulOp.mulhsu.toQ 0#2) !=
      0#1) = false by decide, Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, bv1_one_and]
    have h := hEval true false true; dsimp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
  | mulhu =>
    dsimp only [rv32mMulSpec]
    simp only [show (BitVec.ofBool (@BEq.beq (BitVec 2) _ MulOp.mulhu.toQ 0#2) !=
      0#1) = false by decide, Bool.false_eq_true, ↓reduceIte, BitVec.zero_and]
    have h := hEval false false true; dsimp only [Bool.false_eq_true, ↓reduceIte] at h; exact h


/-! ## 5. RV32M Iterative Divider (`MulDiv.lean`): Step Invariant (Fixed `1 ≤ counter ≤ 32` Guard)
-/

/-- Plain-Lean 1-bit restoring division step `(rs2, acc, msb) ↦ (acc', qbit)`. -/
def divStepFn (rs2 acc : BitVec 32) (msb : Bool) : BitVec 32 × Bool :=
  let remSh : BitVec 33 := BitVec.ofNat 33 (2 * acc.toNat + if msb then 1 else 0)
  let diff  : BitVec 33 := remSh - rs2.setWidth 33
  let borrow := diff.getLsbD 32
  (if borrow then remSh.setWidth 32 else diff.setWidth 32, !borrow)

private theorem testBit_top_lt_pow {k : Nat} (n : Nat) (hn : n < 2 ^ (k + 1)) :
    n.testBit k = decide (2 ^ k ≤ n) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hdiv : n / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  by_cases h : 2 ^ k ≤ n
  · have : n / 2 ^ k = 1 := by
      have hge : 1 ≤ n / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      omega
    rw [this, decide_eq_true h]; rfl
  · have : n / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    rw [this, decide_eq_false h]; rfl

private theorem bv1_toNat_eq (b : BitVec 1) : b.toNat = (if b != 0#1 then 1 else 0) := by
  revert b; decide

/-- `qDivStep.eval` agrees bit-for-bit with `divStepFn` on all inputs. -/
theorem qDivStep_eval_eq (rs2 acc : BitVec 32) (msb : BitVec 1) :
    divStepAccEval rs2 acc msb = (divStepFn rs2 acc (msb != 0#1)).1 := by
  have hDef : divStepAccEval rs2 acc msb =
      (let remSh := (acc ++ msb).cast (by decide : 32 + 1 = 33)
       let diff := remSh - rs2.setWidth 33
       if diff.extractLsb' 32 1 != 0#1 then remSh.extractLsb' 0 32 else diff.extractLsb' 0 32) :=
         rfl
  rw [hDef]; dsimp only [divStepFn]
  have hRemEq : ((acc ++ msb).cast (by decide : 32 + 1 = 33)) =
      BitVec.ofNat 33 (2 * acc.toNat + if msb != 0#1 then 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    have hCat : ((acc ++ msb).cast (by decide : 32 + 1 = 33)).toNat = 2 * acc.toNat + msb.toNat :=
      by
      rcases bv1_cases msb with rfl | rfl
      · rw [BitVec.toNat_cast, BitVec.toNat_append, Nat.shiftLeft_eq]
        change (acc.toNat * 2 ^ 1 ||| 0) = 2 * acc.toNat + 0
        rw [Nat.or_zero, Nat.pow_one, Nat.mul_comm, Nat.add_zero]
      · rw [BitVec.toNat_cast, BitVec.toNat_append, Nat.shiftLeft_eq]
        change (acc.toNat * 2 ^ 1 ||| 1) = 2 * acc.toNat + 1
        have hOr := Nat.two_pow_add_eq_or_of_lt (a := acc.toNat) (i := 1) (b := 1) (by decide)
        rw [Nat.mul_comm acc.toNat (2 ^ 1), ← hOr, Nat.pow_one]
    have hLt : 2 * acc.toNat + (if msb != 0#1 then 1 else 0) < 2 ^ 33 := by
      have := acc.isLt; cases (msb != 0#1) <;> simp <;> omega
    rw [hCat, bv1_toNat_eq msb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
  have hLow : ∀ (v : BitVec 33), v.extractLsb' 0 32 = v.setWidth 32 := by
    intro v; apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth]
  rw [hRemEq, extractLsb'_one_ne0, hLow, hLow]

/-- **Theorem (`div_step_invariant`):** Under the active-iteration guard `1 ≤ counter ∧ counter ≤
32`
and `acc.toNat < rs2.toNat ∨ rs2 = 0#32`, one restoring division step preserves the Euclidean
remainder invariant and `acc'.toNat < rs2.toNat ∨ rs2 = 0#32`. -/
theorem divStep_ref_invariant (counter : Nat) (_hCnt : 1 ≤ counter ∧ counter ≤ 32)
    (rs2 acc : BitVec 32) (msb : BitVec 1)
    (hInv : acc.toNat < rs2.toNat ∨ rs2 = 0#32) :
    let acc' := divStepAccEval rs2 acc msb
    let qb   := (divStepFn rs2 acc (msb != 0#1)).2
    (rs2 ≠ 0#32 → 2 * acc.toNat + msb.toNat = (if qb then rs2.toNat else 0) + acc'.toNat) ∧
    (acc'.toNat < rs2.toNat ∨ rs2 = 0#32) := by
  rw [qDivStep_eval_eq]
  rcases hInv with hAccLt | rfl
  · have hRs2 := rs2.isLt
    dsimp only [divStepFn]
    have hBnd : 2 * acc.toNat + (if msb != 0#1 then 1 else 0) < 2 ^ 33 := by
      cases (msb != 0#1) <;> simp <;> omega
    have hSh : (BitVec.ofNat 33 (2 * acc.toNat + if msb != 0#1 then 1 else 0)).toNat =
        2 * acc.toNat + if msb != 0#1 then 1 else 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBnd]
    have hRs33 : (rs2.setWidth 33).toNat = rs2.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]; omega
    have hDiffN : (BitVec.ofNat 33 (2 * acc.toNat + if msb !=
      0#1 then 1 else 0) - rs2.setWidth 33).toNat =
        (2 ^ 33 - rs2.toNat + (2 * acc.toNat + if msb != 0#1 then 1 else 0)) % 2 ^ 33 := by
      rw [BitVec.toNat_sub, hSh, hRs33]
    by_cases hlt : 2 * acc.toNat + (if msb != 0#1 then 1 else 0) < rs2.toNat
    · have hDiffVal : (BitVec.ofNat 33 (2 * acc.toNat + if msb !=
      0#1 then 1 else 0) - rs2.setWidth 33).toNat =
          2 ^ 33 - rs2.toNat + (2 * acc.toNat + if msb != 0#1 then 1 else 0) := by
        rw [hDiffN, Nat.mod_eq_of_lt]; omega
      have hBorrow : (BitVec.ofNat 33 (2 * acc.toNat + if msb !=
        0#1 then 1 else 0) - rs2.setWidth 33).getLsbD 32 = true := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
            testBit_top_lt_pow _ (BitVec.isLt _), hDiffVal, decide_eq_true (by omega)]
      have hSw : ((BitVec.ofNat 33 (2 * acc.toNat + if msb !=
        0#1 then 1 else 0)).setWidth 32).toNat =
          2 * acc.toNat + if msb != 0#1 then 1 else 0 := by
        rw [BitVec.toNat_setWidth, hSh, Nat.mod_eq_of_lt]; omega
      simp only [hBorrow, ↓reduceIte, Bool.not_true, Bool.false_eq_true, hSw, bv1_toNat_eq]
      exact ⟨fun _ => by omega, .inl hlt⟩
    · have hDiffVal : (BitVec.ofNat 33 (2 * acc.toNat + if msb !=
      0#1 then 1 else 0) - rs2.setWidth 33).toNat =
          2 * acc.toNat + (if msb != 0#1 then 1 else 0) - rs2.toNat := by
        have hSum : 2 ^ 33 - rs2.toNat + (2 * acc.toNat + if msb != 0#1 then 1 else 0) =
            2 ^ 33 + (2 * acc.toNat + (if msb != 0#1 then 1 else 0) - rs2.toNat) := by omega
        rw [hDiffN, hSum, Nat.add_mod_left, Nat.mod_eq_of_lt]
        cases (msb != 0#1) <;> simp at * <;> omega
      have hBorrow : (BitVec.ofNat 33 (2 * acc.toNat + if msb !=
        0#1 then 1 else 0) - rs2.setWidth 33).getLsbD 32 = false := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
            testBit_top_lt_pow _ (BitVec.isLt _), hDiffVal,
            decide_eq_false (by cases (msb != 0#1) <;> simp at * <;> omega)]
      have hSw : ((BitVec.ofNat 33 (2 * acc.toNat + if msb !=
        0#1 then 1 else 0) - rs2.setWidth 33).setWidth 32).toNat =
          2 * acc.toNat + (if msb != 0#1 then 1 else 0) - rs2.toNat := by
        rw [BitVec.toNat_setWidth, hDiffVal, Nat.mod_eq_of_lt]
        cases (msb != 0#1) <;> simp at * <;> omega
      simp only [hBorrow, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hSw, bv1_toNat_eq]
      exact ⟨fun _ => by omega, .inl (by cases (msb != 0#1) <;> simp at * <;> omega)⟩
  · exact ⟨fun h => absurd rfl h, .inr rfl⟩


end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Specs.Rv32DatapathRef

end
