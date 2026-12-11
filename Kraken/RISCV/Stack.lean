module

public import Kraken.Stack
public import Kraken.RISCV.Semantics

/-!
# Model for the RISC-V stack

Re-exports the architecture-independent stack memory predicates (`Owned`, `Reserve`) from
`Kraken.Stack`, and defines the RISC-V ABI 16-byte stack alignment requirement at procedure entry.
-/

@[expose] public section

namespace Kraken.RISCV.Stack

export Kraken.Stack (Owned Owned.elim Owned.intro Owned.zero Owned.split Reserve)

/-- `sp` (`x2`) is a multiple of 16 on procedure entry (RISC-V psABI Integer Calling Convention). -/
abbrev EntryAligned {w : Nat} (t : MachineData w) : Prop := (t.regs.get .sp).toNat % 16 = 0

end Kraken.RISCV.Stack
