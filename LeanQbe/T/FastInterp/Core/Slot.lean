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

end LeanQbe.T.FastInterp
