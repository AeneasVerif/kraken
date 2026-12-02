module

public import Kraken.Stack
public import Kraken.X64.Semantics

/-!
# Model for the x64 stack

Certain stack conventions are required by the hardware (e.g., `call` and `ret` consume
a stack slot); other conventions are common among the various calling conventions
(rsp+8 is generally 16-byte aligned on procedure entry). We also model a procedure
reserving the stack space required for its callee (re-exported from `Kraken.Stack`).

* `RetCell ra a`: the 8 bytes at `a` hold the return address `ra`;
* `Owned n a`: `n` bytes at `a` the procedure owns but knows nothing about;
* `Reserve d r`: the `d` bytes of free stack just below `r`: the procedure's *stack reservation*
  (Bedrock's `reserving` clause). The caller supplies it for use by the callee, and it comes
  back as owned bytes. It is an exact size;
* `Shadow r`: the 32 bytes above the return address at `r` that the Windows x64 convention hands
  to the callee (`[rsp + 8, rsp + 40)` on entry).
-/

public section

open Std
open Std.ExtHashMap

namespace Kraken.X64.Stack

export Kraken.Stack (Owned Owned.elim Owned.intro Owned.zero Owned.split Reserve)

/-- The slot at `a` holds return address `ra`. -/
abbrev RetCell (ra : Int64) (a : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 ra.toBitVec.toInt).At a)

/-- The 32 bytes above the return-address slot at `r` (the Windows x64 shadow space). -/
abbrev Shadow (r : BitVec 64) : Mem 64 → Prop := Owned 32 (r + 8)

/-- `rsp + 8` is a multiple of 16 on procedure entry; common to SysV and Win64. -/
abbrev EntryAligned (t : MachineData) : Prop := t.regs.rsp.toBitVec.toNat % 16 = 8

end Kraken.X64.Stack
