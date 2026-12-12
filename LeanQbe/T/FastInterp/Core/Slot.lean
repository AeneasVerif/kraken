/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# FastInterp Core Scalar Slot, Comparison Code, and Function Metadata (`Core.Slot`)

M1-clean, zero-import foundation shared by `FastInterp.Instr`, `RB64.Isa`, and `RB64S`:
* `Slot` (`UInt16`) and `CmpCode` (`UInt8`),
* `FnInfo` and `tgtInRange`,
* `namesNodup` for symbol-table well-formedness.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

/-- Frame slot index (`< 16` in unboxed `R16` registers, `≥ 16` in spill storage). -/
abbrev Slot := UInt16

/-- Comparison predicate codes encoded as `UInt8` for scalar `Instr` storage.
`0 = eq, 1 = ne, 2 = ult, 3 = ule, 4 = ugt, 5 = uge, 6 = slt, 7 = sle, 8 = sgt, 9 = sge`. -/
abbrev CmpCode := UInt8

/-- Compiled function metadata (scalar fields only). -/
structure FnInfo where
  entry : UInt32
  codeLen : UInt32
  arity : UInt16
  retCount : UInt16
  numSlots : UInt16
  deriving DecidableEq, Repr, Inhabited

/-- Check that a PC target `tgt` falls inside `caller`'s code range. -/
def tgtInRange (caller : FnInfo) (tgt : UInt32) : Bool :=
  caller.entry.toNat ≤ tgt.toNat &&
    tgt.toNat < caller.entry.toNat + caller.codeLen.toNat

/-- Check distinctness of symbol names in `names`. -/
def namesNodup : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && namesNodup xs

/-- Check that `fns` has contiguous non-empty code ranges starting at `0`. -/
def checkFnContigLoop (fns : Array FnInfo) (idx curEntry : Nat) : Bool :=
  if h : idx < fns.size then
    let fn := fns[idx]
    0 < fn.codeLen.toNat &&
    fn.entry.toNat == curEntry &&
    checkFnContigLoop fns (idx + 1) (curEntry + fn.codeLen.toNat)
  else
    true
termination_by fns.size - idx

/-- Check that `fns` has contiguous non-empty code ranges starting at `0`. -/
def checkFnContig (fns : Array FnInfo) : Bool :=
  checkFnContigLoop fns 0 0

/-- Sum of `codeLen` across `fns`, used to verify full `[0, codeSize)` coverage. -/
def totalFnCodeLen (fns : Array FnInfo) : Nat :=
  fns.foldl (fun acc fn => acc + fn.codeLen.toNat) 0

/-- Check that `fns` partitions `[0, codeSize)` completely into contiguous non-empty ranges. -/
def checkFnCover (fns : Array FnInfo) (codeSize : Nat) : Bool :=
  checkFnContig fns && totalFnCodeLen fns == codeSize

/-- Check that `(fns, fnStackBytes)` activates per-function stack-slab tracking. -/
def stackLayoutOk (fns : Array FnInfo) (fnStackBytes : Array UInt32) : Bool :=
  !fnStackBytes.isEmpty &&
  fnStackBytes.size == fns.size &&
  checkFnContig fns

/-- Per-function stack slab byte size (`0` when `fnStackBytes` is empty or out of range). -/
@[inline] def fnStackBytesAt (fnStackBytes : Array UInt32) (fnIdx : Nat) : UInt32 :=
  fnStackBytes.getD fnIdx 0

/-- Find the stack slab byte size of the first function in `fns` containing `pc` (`0` if none). -/
def pcStackBytesLoop (fns : Array FnInfo) (fnStackBytes : Array UInt32) (pc idx : Nat) : UInt32 :=
  if h : idx < fns.size then
    let fn := fns[idx]
    if fn.entry.toNat ≤ pc && pc < fn.entry.toNat + fn.codeLen.toNat then
      fnStackBytes.getD idx 0
    else
      pcStackBytesLoop fns fnStackBytes pc (idx + 1)
  else 0
termination_by fns.size - idx

/-- Per-PC active function stack slab size (`0` when `fnStackBytes` is empty). -/
@[inline] def pcStackBytes (fns : Array FnInfo) (fnStackBytes : Array UInt32) (pc : Nat) : UInt32 :=
  if fnStackBytes.isEmpty then 0
  else pcStackBytesLoop fns fnStackBytes pc 0

/-- Sum of caller stack slab sizes across saved return PCs. -/
def sumStackBytes (fns : Array FnInfo) (fnStackBytes : Array UInt32) : List Nat → UInt64
  | [] => 0
  | retPc :: rest =>
    (pcStackBytes fns fnStackBytes retPc).toUInt64 + sumStackBytes fns fnStackBytes rest

/-- Canonical guest stack pointer `sp` at `(pc, stkPcs)` from `spInit` (`0` when inactive). -/
@[inline] def evalSpAt (fns : Array FnInfo) (fnStackBytes : Array UInt32) (spInit : UInt64)
    (pc : Nat) (stkPcs : List Nat) : UInt64 :=
  if stackLayoutOk fns fnStackBytes then
    spInit - (pcStackBytes fns fnStackBytes pc).toUInt64 -
      sumStackBytes fns fnStackBytes stkPcs
  else 0

/-- Prefix sum of per-function stack frame slabs `slabs[0 .. k)`. -/
def prefixStackBytes (slabs : Array UInt32) : Nat → Nat
  | 0 => 0
  | k + 1 => prefixStackBytes slabs k + (slabs.getD k 0).toNat

/-- High-bit sentinel tag distinguishing 64-bit code handles from linear-memory data pointers. -/
def fnHandleTag : UInt64 := 0x8000000000000000

/-- Bitmask selecting all bits outside the 32-bit function index payload `[3 .. 34]`. -/
def fnHandleMask : UInt64 := 0xFFFFFFF800000007

/-- Canonical 8-byte-aligned 64-bit code handle for function index `fnIdx`
(matches `FlatInterpRo.RoCodeMap.ofModule` bit-for-bit). -/
@[inline] def fnHandle (fnIdx : UInt32) : UInt64 :=
  fnHandleTag ||| (fnIdx.toUInt64 <<< 3)

/-- Decode a canonical 64-bit code handle back to its function index `UInt32`. -/
@[inline] def decodeFnHandle? (v : UInt64) : Option UInt32 :=
  if (v &&& fnHandleMask) == fnHandleTag then some ((v >>> 3).toUInt32) else none

end LeanQbe.T.FastInterp

end

public section

namespace LeanQbe.T.FastInterp

theorem fnHandle_toNat (idx : UInt32) :
    (fnHandle idx).toNat = 2 ^ 63 + idx.toNat * 8 := by
  have hlt : idx.toNat < 2 ^ 32 := idx.toBitVec.isLt
  have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
  have htag : fnHandleTag.toNat = 2 ^ 63 := by decide
  unfold fnHandle
  rw [UInt64.toNat_or, htag, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, h3,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : idx.toNat * 2 ^ 3 < 2 ^ 64)]
  have hor : (2 ^ 63 : Nat) ||| (idx.toNat * 8) = 2 ^ 63 + idx.toNat * 8 := by
    have h1 := Nat.shiftLeft_add_eq_or_of_lt (a := 1) (i := 63) (b := idx.toNat * 8) (by omega)
    have h2 : (1 <<< 63 : Nat) = 2 ^ 63 := by decide
    rw [h2] at h1
    exact h1.symm
  rw [show (2 ^ 3 : Nat) = 8 from rfl, hor]

theorem fnHandle_ge_highBit (idx : UInt32) : fnHandleTag ≤ fnHandle idx := by
  rw [UInt64.le_iff_toNat_le, fnHandle_toNat]
  have htag : fnHandleTag.toNat = 2 ^ 63 := by decide
  omega

theorem decodeFnHandle?_fnHandle (idx : UInt32) :
    decodeFnHandle? (fnHandle idx) = some idx := by
  have hlt : idx.toNat < 2 ^ 32 := idx.toBitVec.isLt
  have htag : fnHandleTag.toNat = 2 ^ 63 := by decide
  have hmask : fnHandleMask.toNat = 0xFFFFFFF800000007 := by decide
  have hmMid : ∀ j : Fin 35, 3 ≤ j.1 →
      (0xFFFFFFF800000007 : Nat).testBit j.1 = false := by decide
  have hchk : ((fnHandle idx &&& fnHandleMask) == fnHandleTag) = true := by
    rw [beq_iff_eq]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_and, fnHandle_toNat, hmask, htag]
    have hor : 2 ^ 63 + idx.toNat * 8 = (2 ^ 63 : Nat) ||| (idx.toNat * 8) := by
      have h1 := Nat.shiftLeft_add_eq_or_of_lt (a := 1) (i := 63) (b := idx.toNat * 8) (by omega)
      have h2 : (1 <<< 63 : Nat) = 2 ^ 63 := by decide
      rw [h2] at h1
      exact h1
    rw [hor]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_or]
    by_cases h63 : k = 63
    · subst h63; rw [Nat.testBit_two_pow]; simp; decide
    · have ht63 : (2 ^ 63 : Nat).testBit k = false := by
        rw [Nat.testBit_two_pow]; simp [show 63 ≠ k by omega]
      rw [ht63, Bool.false_or]
      by_cases hlo : k < 3
      · have hi0 : (idx.toNat * 8).testBit k = false := by
          rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          simp [show ¬ (3 ≤ k) by omega]
        rw [hi0, Bool.false_and]
      · by_cases hmid : k < 35
        · have hk3 : 3 ≤ (⟨k, hmid⟩ : Fin 35).1 := by dsimp; omega
          rw [hmMid ⟨k, hmid⟩ hk3, Bool.and_false]
        · have hi0 : (idx.toNat * 8).testBit k = false := by
            have h2 : 2 ^ 35 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
            exact Nat.testBit_lt_two_pow (by omega : idx.toNat * 8 < 2 ^ k)
          rw [hi0, Bool.false_and]
  have hval : ((fnHandle idx >>> 3).toUInt32) = idx := by
    apply UInt32.toNat.inj
    have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, fnHandle_toNat, h3,
      Nat.shiftRight_eq_div_pow]
    omega
  unfold decodeFnHandle?
  simp only [hchk, ↓reduceIte, hval]

theorem decodeFnHandle?_eq_some_iff (v : UInt64) (idx : UInt32) :
    decodeFnHandle? v = some idx ↔ v = fnHandle idx := by
  constructor
  · intro h
    unfold decodeFnHandle? at h
    split at h
    · next hchk =>
      injection h with hidx
      subst hidx
      have htag : fnHandleTag.toNat = 2 ^ 63 := by decide
      have hmask : fnHandleMask.toNat = 0xFFFFFFF800000007 := by decide
      have hmOut : ∀ j : Fin 64, (j.1 < 3 ∨ 35 ≤ j.1) →
          (0xFFFFFFF800000007 : Nat).testBit j.1 = true := by decide
      have hv64 : v.toNat < 2 ^ 64 := v.toBitVec.isLt
      have h3 : (3 : UInt64).toNat % 64 = 3 := by decide
      have hAndEq : v.toNat &&& 0xFFFFFFF800000007 = 2 ^ 63 := by
        have h1 := congrArg UInt64.toNat (beq_iff_eq.mp hchk)
        rwa [UInt64.toNat_and, hmask, htag] at h1
      apply UInt64.toNat.inj
      rw [fnHandle_toNat]
      have hlt32 : (v >>> 3).toUInt32.toNat < 2 ^ 32 := (v >>> 3).toUInt32.toBitVec.isLt
      have hor : 2 ^ 63 + (v >>> 3).toUInt32.toNat * 8 =
          (2 ^ 63 : Nat) ||| ((v >>> 3).toUInt32.toNat * 8) := by
        have h1 := Nat.shiftLeft_add_eq_or_of_lt (a := 1) (i := 63)
          (b := (v >>> 3).toUInt32.toNat * 8) (by omega)
        have h2 : (1 <<< 63 : Nat) = 2 ^ 63 := by decide
        rw [h2] at h1
        exact h1
      rw [hor]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_or]
      by_cases hk64 : k < 64
      · by_cases hmid : 3 ≤ k ∧ k < 35
        · have ht63 : (2 ^ 63 : Nat).testBit k = false := by
            rw [Nat.testBit_two_pow]; simp [show 63 ≠ k by omega]
          rw [ht63, Bool.false_or, show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.shiftLeft_eq,
            Nat.testBit_shiftLeft]
          simp only [show 3 ≤ k by omega, decide_true, Bool.true_and]
          rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h3,
            Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          simp only [show k - 3 < 32 by omega, decide_true, Bool.true_and]
          rw [show 3 + (k - 3) = k by omega]
        · have hout : k < 3 ∨ 35 ≤ k := by omega
          have hbm : (0xFFFFFFF800000007 : Nat).testBit k = true := hmOut ⟨k, hk64⟩ hout
          have htb := congrArg (fun n => n.testBit k) hAndEq
          rw [Nat.testBit_and, hbm, Bool.and_true] at htb
          rw [htb]
          have hi0 : ((v >>> 3).toUInt32.toNat * 8).testBit k = false := by
            rcases hout with hlo | hhi
            · rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
              simp [show ¬ (3 ≤ k) by omega]
            · have h2 : 2 ^ 35 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hhi
              exact Nat.testBit_lt_two_pow (by omega : (v >>> 3).toUInt32.toNat * 8 < 2 ^ k)
          rw [hi0, Bool.or_false]
      · have hv0 : v.toNat.testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv64
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have ht0 : (2 ^ 63 : Nat).testBit k = false := by
          rw [Nat.testBit_two_pow]; simp [show 63 ≠ k by omega]
        have hi0 : ((v >>> 3).toUInt32.toNat * 8).testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
            (by omega : (v >>> 3).toUInt32.toNat * 8 < 2 ^ 64)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hv0, ht0, hi0]; rfl
    · cases h
  · rintro rfl; exact decodeFnHandle?_fnHandle idx

theorem fnHandle_inj {i j : UInt32} (h : fnHandle i = fnHandle j) : i = j := by
  have h1 := congrArg decodeFnHandle? h
  rw [decodeFnHandle?_fnHandle, decodeFnHandle?_fnHandle] at h1
  exact Option.some.inj h1

end LeanQbe.T.FastInterp

end
