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
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hle))]

public theorem bv32_shr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by grind

public theorem bv64_shl1_toNat {v : BitVec 64} (hv : v.toNat < 2 ^ 63) :
    (v <<< (1 : Nat)).toNat = 2 * v.toNat := by grind

public theorem bv64_shl1_or1_toNat {v : BitVec 64} (hv : v.toNat < 2 ^ 63) :
    ((v <<< (1 : Nat)) ||| 1#64).toNat = 2 * v.toNat + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem bv32_xor1_lt {x : BitVec 32} {n : Nat} (hx : x.toNat / 2 < n) :
    (x ^^^ 1#32).toNat < 2 * n := by
  have : (x ^^^ 1#32).toNat / 2 = x.toNat / 2 := by
    apply Nat.eq_of_testBit_eq; intro i; grind [Nat.testBit_div_two_pow]
  grind

public theorem bv32_and_mask_lt (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat < 2 ^ 31 := by grind

public theorem bv32_and_cnt_lt (x : BitVec 32) :
    (x &&& 0x3FFFFFFF#32).toNat < 2 ^ 30 := by grind

public theorem bv32_and_perm_lt (x : BitVec 32) :
    (x &&& 0x1FFFFFFF#32).toNat < 2 ^ 29 := by grind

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
    split <;> omega

public theorem extKeepCount_mono (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl : List (BitVec 32)) (cref nlits : Nat) (bl : BitVec 32) :
    ∀ {a b}, a ≤ b →
      extKeepCount ar vals lvl cref nlits bl a ≤ extKeepCount ar vals lvl cref nlits bl b
  | a, b, hab => by induction hab <;> grind [extKeepCount_succ]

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
