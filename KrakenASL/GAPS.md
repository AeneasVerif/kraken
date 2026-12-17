# Gaps

Assumptions the statement makes that stand in for things Kraken does not model (yet). Each is a
clause of `Inv` or a limit of `step`.

- **GAP-1 Fetch.** `step` is given the instruction word; it does not read it from memory. Instruction
  aborts, breakpoints, PC alignment faults and self-modifying code are outside the model.
- **GAP-2 Untagged addresses.** `Inv.untagged`: top-byte-ignore is off (`TCR_EL1.TBI0`, `TBI1`), so
  an address's top byte is part of it, as in Kraken. Linux enables TBI for EL0; the statement does
  not assume Linux, so programs that rely on tagged pointers are not covered.
- **GAP-3 Profiling and branch records.** `Inv.noSpe`, `Inv.noBrbe`: SPE and BRBE are not implemented.
  Their effects (records written to memory or system registers) are outside Kraken's state.
- **GAP-4 Exception level.** `Inv.el0`, `Inv.aarch64`: a user process in AArch64 state. At EL0 the
  stack pointer is `SP_EL0`, which `Rel` relates to Kraken's `SP`.
- **GAP-5 Interrupts and asynchronous exceptions.** One instruction runs to completion; asynchronous
  events between instructions are outside the model.

Every other feature and implementation-defined choice is unconstrained: the theorems quantify over
the spec state's `oracle_*` fields.
