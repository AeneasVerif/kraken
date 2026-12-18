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
- **GAP-9 Data alignment checking.** `Inv.noAlignCheck` (`NoAlignCheck`): the spec's
  `AlignmentEnforced` is false at EL0, i.e. the `A` bit of the system control register of EL0's
  translation regime is clear. With it set, a load or store whose address is not a multiple of its
  access size faults; Kraken never faults there, so Kraken would be unsound. Linux leaves `A` clear
  for user processes (`INIT_SCTLR_EL1_MMU_ON`). Not tested: QEMU user mode and the differential test
  run only with `A` clear. Matters once loads and stores are in scope.
- **GAP-10 Memory type.** The replacement for `AArch64_MemSingle` treats all memory as Normal memory.
  A misaligned access to Device memory faults whatever `A` says, and Device accesses have other
  effects; Kraken's flat memory has neither. The theorems cover a process whose data memory is
  Normal memory, as a user process's ordinary memory is.

**Stack alignment (completeness only).** `kraken_complete` assumes `StackOK`: SP is 16-byte aligned,
or the OS makes misaligned-SP accesses fault (`SA0` set, as Linux does). Kraken faults on every load
or store through a misaligned SP. Soundness holds without the assumption (and requires that fault,
since on a system with `SA0` set a Kraken that carried on would be unsound). Where SP is misaligned
and `SA0` is clear, Kraken rejects what the processor runs: incomplete, not wrong. QEMU user mode
does not check SP alignment, so only real hardware can test Kraken's fault.

`Untagged`, `NoGcs` and `NoAlignCheck` are required of every state with the same configuration (`St.fixed`: the
features, `PSTATE.EL`/`nRW`/`IL`/`SS`, and the control registers those functions read), so they
constrain only the configuration, which no instruction in scope changes.

Every other feature and implementation-defined choice is unconstrained: the theorems quantify over
the spec state's `oracle_*` fields.
