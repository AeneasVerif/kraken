/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundOps

/-!
# Stack-Slot Layout & Division/Remainder Lemmas (`MiniRustSpec.CompileSoundMem`)

Provides supporting lemmas for `MiniRustSpec` compiler soundness:
- **Fixed-Slot Demonic `pickInt` Layout**: `slotAddr`, `slotAddr_gt`, `slotAddr_aligned`,
  `slotAddr_disjoint`, `slotAddr_ne` for instantiating `BasicMemory.allocate` across loops.
- **Unsigned Division / Remainder BitVec Bridges**: `intToBitVec_udiv` and `intToBitVec_urem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr
open LeanQbe.T (Arg Tup Sym OpCode Expr Env Cont Post XPost vals loadVal storeOk storeMem
  i8 i16 i32 i64)

public section

/-! ## 1. Fixed-Slot Address Layout for Local `BasicMem` Allocations -/

/-- Fixed 8-byte-aligned, 16-byte-spaced stack slot address for local `idx` above `extBound`. -/
@[expose] def slotAddr (extBound : Int) (idx : Nat) : Int :=
  ((extBound + 8) / 8) * 8 + Int.ofNat (16 * idx)

theorem slotAddr_gt (extBound : Int) (idx : Nat) :
    extBound < slotAddr extBound idx := by
  unfold slotAddr; simp only [Int.ofNat_eq_natCast]; omega

theorem slotAddr_aligned (extBound : Int) (idx : Nat) (al : Align)
    (hal : al.log2 ≤ 3) :
    al.isAligned (slotAddr extBound idx) = true := by
  unfold Align.isAligned Align.bytes Align.bytesNat slotAddr
  have h1 : 2 ^ al.log2 = 1 ∨ 2 ^ al.log2 = 2 ∨ 2 ^ al.log2 = 4 ∨ 2 ^ al.log2 = 8 := by
    have : al.log2 = 0 ∨ al.log2 = 1 ∨ al.log2 = 2 ∨ al.log2 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  rcases h1 with h | h | h | h <;> rw [h] <;>
    simp only [Int.ofNat_eq_natCast, beq_iff_eq] <;>
    (rw [show ∀ x y : Int, Int.emod x y = x % y from fun _ _ => rfl]; omega)

theorem slotAddr_disjoint (extBound : Int) {i j : Nat} (hne : i ≠ j)
    {szi szj : Int} (hi : 0 ≤ szi ∧ szi ≤ 8) (hj : 0 ≤ szj ∧ szj ≤ 8) :
    slotAddr extBound i + szi ≤ slotAddr extBound j ∨
    slotAddr extBound j + szj ≤ slotAddr extBound i := by
  unfold slotAddr; simp only [Int.ofNat_eq_natCast]; omega

theorem slotAddr_ne (extBound : Int) {i j : Nat} (hne : i ≠ j) :
    slotAddr extBound i ≠ slotAddr extBound j := by
  unfold slotAddr; simp only [Int.ofNat_eq_natCast]; omega

/-! ## 2. Unsigned Division / Remainder BitVec Lemmas -/

theorem intToBitVec_udiv (it : IntType) {l r : Int}
    (hs : it.signed = .Unsigned)
    (hl : it.canRepresent l = true) (hr : it.canRepresent r = true) (hr0 : r ≠ 0) :
    intToBitVec it r ≠ 0 ∧
      intToBitVec it (SpecInt.tdiv l r) = intToBitVec it l / intToBitVec it r := by
  obtain ⟨hll, hlh, hln⟩ := intToBitVec_toNat_unsigned it l hs hl
  obtain ⟨hrl, hrh, hrn⟩ := intToBitVec_toNat_unsigned it r hs hr
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hrn] at this
    have hz : (0 : BitVec (it.size.raw * 8)).toNat = 0 := rfl
    rw [hz] at this
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, hln, hrn]
    have htdiv : SpecInt.tdiv l r = ((l.toNat / r.toNat : Nat) : Int) := by
      unfold SpecInt.tdiv
      rw [← Int.toNat_of_nonneg hll, ← Int.toNat_of_nonneg hrl]
      rfl
    rw [htdiv]
    unfold intToBitVec
    simp only [BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
    have hq_lt : l.toNat / r.toNat < 2 ^ (it.size.raw * 8) :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hmod : (((l.toNat / r.toNat : Nat) : Int).emod ((2 ^ (it.size.raw *
      8) : Nat) : Int)).toNat =
        l.toNat / r.toNat := by
      change (((l.toNat / r.toNat : Nat) : Int) % ((2 ^ (it.size.raw * 8) : Nat) : Int)).toNat = _
      rw [← Int.natCast_emod, Nat.mod_eq_of_lt hq_lt]
      rfl
    rw [hmod, Nat.mod_eq_of_lt hq_lt]

theorem intToBitVec_urem (it : IntType) {l r : Int}
    (hs : it.signed = .Unsigned)
    (hl : it.canRepresent l = true) (hr : it.canRepresent r = true) (hr0 : r ≠ 0) :
    intToBitVec it r ≠ 0 ∧
      intToBitVec it (SpecInt.tmod l r) = intToBitVec it l % intToBitVec it r := by
  obtain ⟨hll, hlh, hln⟩ := intToBitVec_toNat_unsigned it l hs hl
  obtain ⟨hrl, hrh, hrn⟩ := intToBitVec_toNat_unsigned it r hs hr
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hrn] at this
    have hz : (0 : BitVec (it.size.raw * 8)).toNat = 0 := rfl
    rw [hz] at this
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, hln, hrn]
    have htmod : SpecInt.tmod l r = ((l.toNat % r.toNat : Nat) : Int) := by
      unfold SpecInt.tmod
      rw [← Int.toNat_of_nonneg hll, ← Int.toNat_of_nonneg hrl]
      rfl
    rw [htmod]
    unfold intToBitVec
    simp only [BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
    have hq_lt : l.toNat % r.toNat < 2 ^ (it.size.raw * 8) :=
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    have hmod : (((l.toNat % r.toNat : Nat) : Int).emod ((2 ^ (it.size.raw *
      8) : Nat) : Int)).toNat =
        l.toNat % r.toNat := by
      change (((l.toNat % r.toNat : Nat) : Int) % ((2 ^ (it.size.raw * 8) : Nat) : Int)).toNat = _
      rw [← Int.natCast_emod, Nat.mod_eq_of_lt hq_lt]
      rfl
    rw [hmod, Nat.mod_eq_of_lt hq_lt]

end

end LeanQbe.T.Frontend.MiniRustSpec
