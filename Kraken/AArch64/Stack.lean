module

public import Kraken.Stack
public import Kraken.AArch64.Semantics

/-!
# Model for the AArch64 stack

Re-exports the architecture-independent stack memory predicates (`Owned`, `Reserve`) from
`Kraken.Stack`, and defines AArch64's 16-byte stack alignment requirement at public interfaces.
-/

public section

namespace Kraken.AArch64.Stack

export Kraken.Stack (Owned Owned.elim Owned.intro Owned.zero Owned.split Reserve)

/-- `sp` is a multiple of 16 on procedure entry (AAPCS64 §6.4.5,
https://github.com/ARM-software/abi-aa/blob/2026Q3/aapcs64/aapcs64.rst#the-stack). -/
abbrev EntryAligned (t : MachineData) : Prop := t.regs.SP.toBitVec.toNat % 16 = 0

end Kraken.AArch64.Stack
