module

public import Kraken.AArch64.Stack

/-!
# Procedures under the AArch64 calling convention (AAPCS64)

TODO: SIMD/FP registers (the bottom 64 bits of `v8`–`v15`, i.e. `d8`–`d15`, are callee-saved,
along with `FPCR` control bits), pointer authentication (PAC) / BTI, and platform-specific `x18`
handling (reserved on platforms such as Windows, Darwin, and Android; otherwise caller-saved per
AAPCS64 §6.1.1).

A caller's stack arguments go in the memory frame `R` of `Call`, and come back in that of `Ret`
(see `CallConv.AAPCS64StackArg`).

Reference: Procedure Call Standard for the Arm 64-bit Architecture (AAPCS64, 2026Q3),
https://github.com/ARM-software/abi-aa/blob/2026Q3/aapcs64/aapcs64.rst
-/

public section

open Std.ExtHashMap
open Kraken.AArch64.Stack

namespace Kraken.AArch64.AAPCS64

/-- Callee-saved general-purpose registers (`x19`–`x28` and the frame pointer `x29`).
`x30` (LR) is caller-saved; `x18` is the platform register (reserved on platforms such as
Windows, Darwin, and Android; otherwise caller-saved per AAPCS64 §6.1.1). -/
abbrev SavedRegs (t s : MachineData) : Prop :=
  s.regs.X19 = t.regs.X19 ∧ s.regs.X20 = t.regs.X20
  ∧ s.regs.X21 = t.regs.X21 ∧ s.regs.X22 = t.regs.X22
  ∧ s.regs.X23 = t.regs.X23 ∧ s.regs.X24 = t.regs.X24
  ∧ s.regs.X25 = t.regs.X25 ∧ s.regs.X26 = t.regs.X26
  ∧ s.regs.X27 = t.regs.X27 ∧ s.regs.X28 = t.regs.X28
  ∧ s.regs.X29 = t.regs.X29

/-- Conditions that hold on procedure entry directly after a `bl` (with `d` bytes of reserved stack). -/
abbrev Call (d : Nat) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) : Prop :=
  EntryAligned t ∧ t.regs.X30.toBitVec = ra.toBitVec
  ∧ (t.dmem =⋆ Reserve d t.regs.SP.toBitVec ⋆ R)

/-- Conditions that hold immediately after the `ret` (where `t` was the state in `Call`). -/
abbrev Ret (d : Nat) (R : Mem 64 → Prop) (_ra : Int64) (t s : MachineData) : Prop :=
  s.regs.SP.toBitVec = t.regs.SP.toBitVec
  ∧ SavedRegs t s
  ∧ (s.dmem =⋆ Reserve d t.regs.SP.toBitVec ⋆ R)

/-- Convenience definition for the first integer argument. The rest are `x1`–`x7`. -/
abbrev ArgU64 (t : MachineData) (n : BitVec 64) : Prop := t.regs.X0.toBitVec = n

/-- Convenience definition for the first integer return. -/
abbrev RetU64 (s : MachineData) (v : BitVec 64) : Prop := s.regs.X0.toBitVec = v

end Kraken.AArch64.AAPCS64
