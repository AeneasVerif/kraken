/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Extend.Base

/-!
# Shared Pure Helper Lemmas for `Proofs.Extend` (`Proofs.Extend.Basic`)

Pure BitVec arithmetic and clause-literal filtering helpers used across the per-function WP
proofs in `Proofs/Extend/*.lean` (`0` `Src.*` imports, `0` module-wide `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T.Examples.Kissat.Spec.Extend

/-! ## 1. BitVec Arithmetic & Mask Helpers -/

public theorem bv_setWidth_toNat {w1 w2 : Nat} (x : BitVec w1) (hle : w1 ≤ w2) :
    (x.setWidth w2).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hle))]

public theorem bv32_xor1_lt {x : BitVec 32} {n : Nat} (hx : x.toNat / 2 < n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  have hdiv : (x ^^^ 1#32).toNat / 2 = x.toNat / 2 := by
    apply Nat.eq_of_testBit_eq; intro i
    have hpow : (2 : Nat) ^ 1 = 2 := rfl
    rw [← hpow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, BitVec.toNat_xor,
      Nat.testBit_xor, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.testBit_lt_two_pow (show (1 : Nat) < 2 ^ (i + 1) from
        Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 1 i))),
      Bool.xor_false]
  have hdm := (Nat.div_add_mod (x ^^^ 1#32).toNat 2).symm
  rw [hdiv] at hdm
  rw [hdm]
  have hlt1 : 2 * (x.toNat / 2) + (x ^^^ 1#32).toNat % 2 < 2 * (x.toNat / 2) + 2 :=
    Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) _
  have hle2 : 2 * (x.toNat / 2) + 2 ≤ 2 * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hx)
  exact Nat.lt_of_lt_of_le hlt1 hle2

/-! ## 2. Clause Literal Filtering Helpers (`kissat_weaken_clause`) -/

/-- Whether literal `lit` is already unit-falsified at level `0` and can be skipped. -/
@[expose] public def extLitSkip (vals : List (BitVec 8)) (lvl : List (BitVec 32))
    (nlits : Nat) (lit : BitVec 32) : Bool :=
  decide (lit.toNat < nlits ∧
    lvl[lit.toNat / 2]?.getD 0#32 = 0#32 ∧
    ((vals[lit.toNat]?.getD 0#8).signExtend 32).slt 0#32 = true)

/-- Whether clause literal `j` (distinct from `bl` and not skipped) is kept on `extend_stk`. -/
@[expose] public def extLitKeep (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (cref nlits : Nat) (bl : BitVec 32) (j : Nat) : Bool :=
  let lit := (ar[cref + 3 + j]?.getD 0#32) &&& pwLitMask
  decide (lit ≠ bl) && !(extLitSkip vals lvl nlits lit)

/-- Number of kept literals in `ar[cref + 3 ..< cref + 3 + n)`. -/
@[expose] public def extKeepCount (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (cref nlits : Nat) (bl : BitVec 32) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    extKeepCount ar vals lvl cref nlits bl n +
      if extLitKeep ar vals lvl cref nlits bl n then 1 else 0

public theorem extKeepCount_zero (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (cref nlits : Nat) (bl : BitVec 32) :
    extKeepCount ar vals lvl cref nlits bl 0 = 0 := rfl

public theorem extKeepCount_succ (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (cref nlits : Nat) (bl : BitVec 32) (n : Nat) :
    extKeepCount ar vals lvl cref nlits bl (n + 1) =
      extKeepCount ar vals lvl cref nlits bl n +
        if extLitKeep ar vals lvl cref nlits bl n then 1 else 0 := rfl

public theorem extKeepCount_le (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (cref nlits : Nat) (bl : BitVec 32) :
    ∀ n, extKeepCount ar vals lvl cref nlits bl n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    rw [extKeepCount_succ]
    have ih := extKeepCount_le ar vals lvl cref nlits bl n
    split
    · exact Nat.add_le_add_right ih 1
    · rw [Nat.add_zero]; exact Nat.le_trans ih (Nat.le_succ n)

public theorem extKeepCount_mono (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (cref nlits : Nat) (bl : BitVec 32) :
    ∀ {a b}, a ≤ b →
      extKeepCount ar vals lvl cref nlits bl a ≤ extKeepCount ar vals lvl cref nlits bl b
  | _, _, hab => by
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [extKeepCount_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

public theorem extLitKeep_eq_true {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl : List (BitVec 32)} {cref nlits j : Nat} {bl lit : BitVec 32}
    (hlit : (ar[cref + 3 + j]?.getD 0#32) &&& pwLitMask = lit)
    (hne : lit ≠ bl)
    (hnskip : ¬ (lit.toNat < nlits ∧ lvl[lit.toNat / 2]?.getD 0#32 = 0#32 ∧
      ((vals[lit.toNat]?.getD 0#8).signExtend 32).slt 0#32 = true)) :
    extLitKeep ar vals lvl cref nlits bl j = true := by
  unfold extLitKeep extLitSkip; rw [hlit]; simp [hne, hnskip]

public theorem extLitKeep_eq_false_skip {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl : List (BitVec 32)} {cref nlits j : Nat} {bl lit : BitVec 32}
    (hlit : (ar[cref + 3 + j]?.getD 0#32) &&& pwLitMask = lit)
    (hlt : lit.toNat < nlits) (hlvl : lvl[lit.toNat / 2]?.getD 0#32 = 0#32)
    (hval : ((vals[lit.toNat]?.getD 0#8).signExtend 32).slt 0#32 = true) :
    extLitKeep ar vals lvl cref nlits bl j = false := by
  unfold extLitKeep extLitSkip; rw [hlit]; simp [hlt, hlvl, hval]

public theorem extLitKeep_eq_false_bl {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl : List (BitVec 32)} {cref nlits j : Nat} {bl : BitVec 32}
    (heq : (ar[cref + 3 + j]?.getD 0#32) &&& pwLitMask = bl) :
    extLitKeep ar vals lvl cref nlits bl j = false := by
  unfold extLitKeep; rw [heq]; simp

end LeanQbe.T.Examples.Kissat.Proofs.Extend
