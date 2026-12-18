# Gaps

Assumptions the statement makes that stand in for things Kraken does not model (yet). Each is a
clause of `Inv` or a limit of `step`.

- **GAP-1 Fetch.** `step` is given the instruction word; it does not read it from memory. Instruction
  aborts, breakpoints, PC alignment faults and self-modifying code are outside the model.
- **GAP-2 Untagged addresses.** `Inv.untagged` (`Untagged`): the spec's `AddrTop` gives bit 63 for
  every EL0 address, so an address's top byte is part of it, as in Kraken. It is stated with the
  spec's function rather than as `TCR` bits because which `TCR` applies depends on the
  configuration (EL0 under a VHE host kernel uses `TCR_EL2`; AArch32 at EL3 or EL1 changes it
  again). Linux enables top-byte-ignore for EL0; the statement does not assume Linux, so programs
  that rely on tagged pointers are not covered.
- **GAP-3 Profiling and branch records.** `Inv.noSpe`, `Inv.noBrbe`: SPE and BRBE are not implemented.
  Their effects (records written to memory or system registers) are outside Kraken's state.
- **GAP-4 Exception level.** `Inv.el0`, `Inv.aarch64`: a user process in AArch64 state. At EL0 the
  stack pointer is `SP_EL0`, which `Rel` relates to Kraken's `SP`.
- **GAP-5 Interrupts and asynchronous exceptions.** One instruction runs to completion; asynchronous
  events between instructions are outside the model.

- **GAP-6 Per-instruction checks of the top-level loop.** Arm's spec does not publish the loop that
  runs before each instruction, and `step` does not make its checks. Two are assumed away by
  `Inv`: the illegal-state check (`Inv.legal`, `PSTATE.IL = 0`) and software step (`Inv.noStep`,
  `PSTATE.SS = 0`). A debugger single-stepping the program, or an exception return that sets
  `PSTATE.IL`, is outside the model.
- **GAP-7 Branch target identification (BTI).** Not assumed away, and not modelled. On a processor
  with BTI, after an indirect branch into a guarded page (the guarded-page flag is set by fetch,
  GAP-1) the next instruction must be a landing pad or it raises a Branch Target exception. The
  spec reaches this check only through fetch and the top-level loop, which `step` does not run, so
  the model executes an instruction that hardware would fault on. Kraken does not model BTI either.
  Programs whose correctness depends on BTI faults are not covered. With the branches proved: the
  indirect branches write `BTypeNext` (and every branch `Branchtypetaken`), which `Rel` does not
  relate and `St.fixed` does not include, so the theorems neither depend on nor constrain them. A
  Kraken program running on a BTI-enabled, guarded page whose indirect branch targets lack a
  landing pad faults on hardware where the theorems say it runs.
- **GAP-8 Guarded Control Stack.** `Inv.noGcs` (`NoGcs`): the shadow stack is not enabled at EL0
  (`GCSPCREnabled`). With it enabled, `BL` and `BLR` push the return address to shadow-stack memory
  and `RET` checks it (faulting on a mismatch); Kraken models neither the memory nor the fault.

`Untagged` and `NoGcs` are required of every state with the same configuration (`St.fixed`: the
features, `PSTATE.EL`/`nRW`/`IL`/`SS`, and the control registers those functions read), so they
constrain only the configuration, which no instruction in scope changes.

Every other feature and implementation-defined choice is unconstrained: the theorems quantify over
the spec state's `oracle_*` fields.
