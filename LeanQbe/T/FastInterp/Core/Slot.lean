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

end LeanQbe.T.FastInterp
