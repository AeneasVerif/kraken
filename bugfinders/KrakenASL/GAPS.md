# Gaps

Assumptions the statement makes that stand in for things Kraken does not model (yet).
Each is a clause of `Inv`, another condition of the theorems (`Low`, `MemLow`, `FeaturesOK`,
`CompletePre`), or a limit of `step`.
Adding or changing an assumption needs an entry here with evidence, a negative control where one
can show that a proof uses it (`RATCHET.md`, "Negative controls"), and review by a person.
What was found, with each finding's kind and handling, is kept apart, in `ASL_FINDINGS.md`.

Format, so that a diff of this file shows what changed: one sentence per line, one list item per
fact, and no lists inside table cells.

## Index: every place the theorems depart from Arm's spec or from Kraken

The table names the mechanisms by which the headline `kraken_matches_asl` claims less than
"Kraken's semantics equal Arm's spec".
The lists below it, in the same order, give each one's entries, each naming the Lean definition or
file that carries it.

| Mechanism | Where in Lean | Effect on the claim |
|---|---|---|
| Hypothesis in the statement | `Inv`, `Rel`, the `Low` condition of `SoundFor` and `CompleteFor` (`Statement.lean`) | the theorems assume it |
| Required features | `Cls.requires` (`Features.lean`), `FeaturesOK` in `SoundFor` (`Statement.lean`) | soundness holds on processors with the features the instruction's encoding needs |
| Completeness only | `CompletePre` (`CompleteSetting`, `Statement.lean`), per instruction | completeness assumes it for that instruction; soundness does not; `completePre_needed` proves it needed |
| Limit of the model | `step` (`Step.lean`); the `AArch64_MemSingle` replacement (`translate/asl/replacements.asl`) | outside the model; no hypothesis says so |
| `imprecise` | `imprecise` (`Statement.lean`) | soundness only, no completeness |
| Excluded | `Instr.excluded` (`Statement.lean`), the headline's one hypothesis | no theorem for those instructions |
| Out of scope | `Instr.knownGap` (`Scope.lean`), proved to be exactly the complement of `Instr.inScope` (`scope_total`, `knownGap_not_inScope`) | no theorem; `MatchesASL` is vacuous for an instruction with no encoding |
| Dead shapes | `Instr.deadShape` (`Scope.lean`): shapes in scope that `Instr.isEncodable` rejects at every placement (`deadShape_not_encodable`) | no theorem; `MatchesASL` is vacuous for them |
| Replacements and cuts | `translate/replaced.txt`, `translate/asl/replacements.asl`, `translate/cuts.txt` | the spec model is Arm's ASL with these functions replaced, or cut (a model failure if reached) |

### Hypothesis in the statement

- GAP-2, tagged addresses: `Inv.addrTop` (`AddrTopOK`); for branches, the `Low` condition of
  `SoundFor` and `CompleteFor`; for data, `Rel.memLow` (`MemLow`).
- GAP-3, profiling and branch records: `Inv.noSpe` (`NoSpe`), `Inv.noBrbe` (`NoBrbe`).
- GAP-4, exception level: `Inv.el0`, `Inv.aarch64`.
- The processor implements AArch64 at EL0 and EL1: `Inv.aa64`.
- GAP-6, per-instruction checks of the top-level loop: `Inv.legal`, `Inv.noStep`.
- GAP-8, Guarded Control Stack: `Inv.noGcs` (`NoGcs`).
- GAP-9, data alignment checking: `Inv.noAlignCheck` (`NoAlignCheck`).
- GAP-11, endianness: `Inv.littleEndian` (`LittleEndian`).
- GAP-12, checked pointer arithmetic: `Inv.noPointerCheck` (`NoPointerCheck`).
- GAP-13, MTE tag-check faults: `Inv.noTagCheck` (`NoTagCheckFaults`).
- Implementation choices the spec constrains only by an assertion: `Inv.scaGranule`
  (`ScaGranuleOK`), `Inv.devpage2` (`Devpage2OK`).
- One rule of Arm's feature model: `Inv.hcxEl2` (`HcxEl2`).
- Kraken's registers, flags, PC and memory are a part of the processor: `Rel.gpr`, `Rel.sp`,
  `Rel.n`, `Rel.z`, `Rel.c`, `Rel.v`, `Rel.pc`, `Rel.mem`.

### Required features

- GAP-15, processor features: `Cls.requires`.
  None at present: no class in scope needs a feature.

### Completeness only

- Stack alignment, for the loads and stores through SP (`Instr.spBase`): `StackOK`.

### Limit of the model

- GAP-1, fetch: `step`.
- GAP-5, interrupts and asynchronous exceptions: `step`.
- GAP-7, branch target identification (BTI): `step`.
- GAP-10, memory type: the `AArch64_MemSingle` replacement.
- GAP-13, permissions and watchpoints: the `AArch64_MemSingle` replacement; `Rel.mem` records no
  permissions.
- GAP-14, other agents writing memory: `SoundFor` and `CompleteFor`, about one step of a single
  agent.
- GAP-16, the frame: `St.frame` in `SoundFor`; it leaves out four bookkeeping fields, and state
  that is not in `St`.

### `imprecise`

- None: `imprecise` is `false` for every instruction.

### Excluded

- A branch, `ADR` or `ADRP` whose target is not in a form Kraken's parser produces
  (`ASL_FINDINGS.md`, finding 16): `ConstExpr.parserForm`.
- The loads and stores Arm's spec leaves CONSTRAINED UNPREDICTABLE (Kraken issue #396):
  `Instr.unpredictable`.

### Out of scope

- By design, `ldr x0, =imm`: `Literal.pooled`.
- No encoding, `PRFM` with writeback: `AddrOff.prfmWriteback`.
- No encoding, `LDP`, `STP` and `LDPSW` with a register offset: `AddrOff.pairRegister`.
- Gap: none at present.

### Dead shapes

- A literal constant that does not fit its field: `ConstExpr.deadLit`.
- An extended register of the wrong width, or a literal add/subtract immediate not `0`-`4095`:
  `ExtOrImmReg.deadAddSub`.
- A literal offset or a register index that does not fit: `AddrOff.dead`, `AddrOrLit.dead`.
- A shift by `ROR`, or a shift amount, bitfield or `EXTR` position, `TBZ`/`TBNZ` bit, or
  `CCMP`/`CCMN` immediate or flags out of range: the arms of `Instr.deadShape`.

### Replacements and cuts

- `AArch64_MemSingle`, `AArch64_TakeException`, `GenMPAMAtEL` and `ELUsingAArch32` are replaced:
  `translate/replaced.txt`, `translate/asl/replacements.asl` (`TRUST.md`).
- The functions of `translate/cuts.txt` are cut: a model failure if reached.

## Entries

- **GAP-1 Fetch.** `step` is given the instruction word; it does not read it from memory.
  Instruction aborts, breakpoints, PC alignment faults and self-modifying code are outside the
  model.
- **GAP-2 Tagged addresses (top-byte-ignore).** `Inv.addrTop` (`AddrTopOK`): the spec's `AddrTop`
  gives 55 or 63 for every EL0 address, so EL0's translation regime is AArch64, with top-byte-ignore
  on or off.
  `AddrTop` is 31 exactly when that regime is AArch32, so this is a consistency condition (kind A),
  which every AArch64 process meets, not a choice of the OS.
  It is stated with the spec's function rather than as `TCR` bits because which `TCR` applies
  depends on the configuration (EL0 under a VHE host kernel uses `TCR_EL2`; AArch32 at EL3 or EL1
  changes it again).
  Linux 7.4-rc4 turns top-byte-ignore on for EL0, for instruction and data addresses alike
  (`TCR_EL1.TBI0` set, `TBID0` clear, `arch/arm64/mm/proc.S:539`), and meets the clause with 55;
  hardware session 1 observed both on four core types (`ASL_FINDINGS.md`, finding 21).
  Kraken does not model top-byte-ignore (`ASL_FINDINGS.md`, finding 18; Kraken issue #399):
  - **Branches: the condition `Low`.** With top-byte-ignore on, the spec continues a branch at the
    target with its top byte replaced by the sign extension of bit 55, while Kraken's `BR`, `BLR`
    and `RET` keep the register's full value, tag included.
    So `SoundFor` assumes, and `CompleteFor` concludes only for outcomes where, Kraken's next PC is
    `Low` (below 2^55).
    The spec leaves a `Low` target unchanged with top-byte-ignore on or off, so nothing more is
    assumed.
    The condition also covers falling through to `p.upper`.
    Nothing is claimed about an execution that continues at a tagged or kernel address.
  - **Data: the hypothesis `MemLow`, and a model failure.** Translation is outside the slice: the
    replacement of the spec's memory access looks a byte up by its full 64-bit address, as Kraken
    does.
    That is faithful because `Rel` requires every byte of Kraken's `dmem` to be at a `Low` address
    (`Rel.memLow`, `MemLow`), so `dmem` holds no tagged alias of a byte (which Kraken would treat as
    a distinct byte, unsound with respect to a processor with top-byte-ignore on); both theorems
    assume it and soundness re-establishes it.
    An access through a tagged data pointer (HWASan, MTE heap tags) or a kernel address is outside
    the model: the replacement's `KrakenAddrCheck` makes it a model failure rather than the
    translation fault the processor would not take.
    Kraken faults there (the address is not mapped), so Kraken is imprecise and the theorems are
    silent: soundness holds vacuously, and completeness's hypothesis fails.
    The hardware harness observes this (`translate/hw-diff.py`, category
    `known #399 (tagged data)`): loads and stores through a base register tagged with 0x5A complete
    under QEMU, and on every real core tested (`ASL_FINDINGS.md`, findings 21 and 23), as for the
    untagged address, the tag kept in the register, while Kraken faults and the model fails; the run
    fails if that changes.
    An access starting at a `Low` address but reaching 2^55 meets an unmapped byte and takes a
    translation fault in Kraken and the model, as the processor faults beyond the user address
    range.
  The hardware session's `kvm` step runs the tagged loads, stores and branches with top-byte-ignore
  off (`TCR_EL1.TBI0` clear; kind `kvmtbi`): the spec's `AddrTop` is then 63, a tagged data address
  is beyond the 48-bit range and faults (translation), and a tagged branch completes with the tag in
  the PC, so the next fetch faults (GAP-1).
  With top-byte-ignore off, Kraken (which faults on the data access and keeps the tag in the PC)
  matches the processor.
  Hardware session 2 ran it on Cortex-A520, Cortex-A720, Cortex-X4 and Apple M3 (`ASL_FINDINGS.md`,
  finding 23): 24 translation faults and 12 instruction-fetch faults, as the spec predicts, and
  Kraken agrees.
- **GAP-3 Profiling and branch records.** `Inv.noSpe` (`NoSpe`), `Inv.noBrbe` (`NoBrbe`): SPE and
  BRBE may be implemented, but are not enabled at EL0: the spec's `StatisticalProfilingEnabled` and
  `BranchRecordAllowed` for EL0 are false.
  Their effects (records written to memory or system registers) are outside Kraken's state.
  With them not enabled, a taken branch only clears the spec's
  `SPESamplePreviousBranchAddressValid`, and a branch not taken on a processor with SPE passes an
  `ARBITRARY` address to `SPEBranch`, which ignores it; neither is related by `Rel` or in
  `St.fixed`.
  The deeper record-writing code stays cut (`translate/cuts.txt`), so the proofs show it is not
  reached.
  Evidence: Linux 7.4-rc4 enables them for EL0 only while perf profiles the process
  (`PMSCR_EL1.E0SPE` in `arm_spe_event_to_pmscr`, `drivers/perf/arm_spe_pmu.c`; `BRBCR_ELx.E0BRE` in
  `branch_type_to_brbcr`, `drivers/perf/arm_brbe.c`).
  A process being profiled is not covered.
- **GAP-4 Exception level.** `Inv.el0`, `Inv.aarch64`: a user process in AArch64 state.
  At EL0 the stack pointer is `SP_EL0`, which `Rel` relates to Kraken's `SP`.
- **GAP-5 Interrupts and asynchronous exceptions.** One instruction runs to completion; asynchronous
  events between instructions are outside the model.

- **GAP-6 Per-instruction checks of the top-level loop.** Arm's spec does not publish the loop that
  runs before each instruction, and `step` does not make its checks.
  Two are assumed away by `Inv`: the illegal-state check (`Inv.legal`, `PSTATE.IL = 0`) and software
  step (`Inv.noStep`, `PSTATE.SS = 0`).
  A debugger single-stepping the program, or an exception return that sets `PSTATE.IL`, is outside
  the model.
  The two clauses are carried for honesty: since `step` skips the checks, no proof consumes them;
  they are only re-established in the conclusion.
- **GAP-7 Branch target identification (BTI).** Not assumed away, and not modelled.
  On a processor with BTI, after an indirect branch into a guarded page (the guarded-page flag is
  set by fetch, GAP-1) the next instruction must be a landing pad or it raises a Branch Target
  exception.
  The spec reaches this check only through fetch and the top-level loop, which `step` does not run,
  so the model executes an instruction that hardware would fault on.
  Kraken does not model BTI either.
  Programs whose correctness depends on BTI faults are not covered.
  With the branches proved: the indirect branches write `BTypeNext` (and every branch
  `Branchtypetaken`), which `Rel` does not relate and neither `St.fixed` nor `St.frame` includes,
  so the theorems neither depend on nor constrain them (GAP-16).
  A Kraken program running on a BTI-enabled, guarded page whose indirect branch targets lack a
  landing pad faults on hardware where the theorems say it runs.
- **GAP-8 Guarded Control Stack.** `Inv.noGcs` (`NoGcs`): the shadow stack is not enabled at EL0
  (`GCSPCREnabled`).
  With it enabled, `BL` and `BLR` push the return address to shadow-stack memory and `RET` checks it
  (faulting on a mismatch); Kraken models neither the memory nor the fault.
- **GAP-9 Data alignment checking.** `Inv.noAlignCheck` (`NoAlignCheck`): the spec's
  `AlignmentEnforced` is false at EL0, i.e. the `A` bit of the system control register of EL0's
  translation regime is clear.
  With it set, a load or store whose address is not a multiple of its access size faults; Kraken
  never faults there, so Kraken would be unsound.
  Linux leaves `A` clear for user processes (`INIT_SCTLR_EL1_MMU_ON`).
  QEMU user mode and the differential test run only with `A` clear; the hardware session's `kvm`
  step runs loads and stores at EL0 with `A` set (kind `kvmalign`, `translate/README.md`, "Running
  on hardware"), where the spec predicts an alignment fault for each misaligned access and Kraken
  completes: a negative control for this clause, on hardware.
  Hardware session 2 ran it on Cortex-A520, Cortex-A720, Cortex-X4 and Apple M3 (`ASL_FINDINGS.md`,
  finding 23): of 108 tests, 49 alignment faults and 59 completions, as the spec predicts; Kraken
  completes the 49, so the clause is needed.
- **GAP-10 Memory type.** The replacement for `AArch64_MemSingle` treats all memory as Normal
  memory.
  A misaligned access to Device memory faults whatever `A` says, and Device accesses have other
  effects; Kraken's flat memory has neither.
  The theorems cover a process whose data memory is Normal memory, as a user process's ordinary
  memory is.
  With the first class whose access is acquire, release, exclusive or atomic, the faults the
  replacement drops also include the CONSTRAINED UNPREDICTABLE alignment fault
  (`Unpredictable_LSE2_ALIGNMENT_FAULT`) on Normal memory that is not Inner and Outer Write-Back
  Shareable, or with caches off.
  This entry must then say "Normal, Inner and Outer Write-Back, Shareable, caches on".

- **GAP-11 Endianness.** `Inv.littleEndian` (`LittleEndian`): the spec's `BigEndian` is false for
  ordinary loads and stores at EL0, i.e. the `E0E` bit of the system control register of EL0's
  translation regime is clear.
  Kraken's memory is little-endian; on a big-endian system it would be unsound for every load and
  store wider than a byte.
  Linux 7.4-rc4 leaves `E0E` clear (`INIT_SCTLR_EL1_MMU_ON`) and sets it nowhere outside KVM (its
  big-endian kernel support was removed for 7.4, commit 134b0fbc5c24, but that concerns the kernel,
  not `E0E`).
  The hardware session's `kvm` step runs loads and stores at EL0 with `E0E` set (kind `kvme0e`),
  where the spec predicts big-endian data and Kraken differs for every access wider than a byte; a
  processor without mixed-endian support at EL0 (`ID_AA64MMFR0_EL1.BigEnd` and `BigEndEL0` zero)
  ignores the bit, which the session detects and reports.
  In hardware session 2 (`ASL_FINDINGS.md`, finding 23) the Steam Frame's Cortex-A520, Cortex-A720
  and Cortex-X4 (`BigEnd` 1) gave big-endian data with `E0E` set, as the spec predicts, and Kraken
  differed in 68 of 108 tests, so the clause is needed; the Apple M3 (`BigEnd` and `BigEndEL0` 0)
  ignores the bit.
- **GAP-12 Checked pointer arithmetic.** `Inv.noPointerCheck` (`NoPointerCheck`): the spec's
  `EffectiveCPTA` is 0 at EL0.
  With FEAT_CPA2 enabled, an address computation that changes an address's top byte gives a poisoned
  address (and writeback puts it in the base register), where Kraken gives base plus offset.
  With it off, the implementation's choice whether to check an address the spec increments byte by
  byte (`Unpredictable_CPACHECK`) has no effect, so the theorems quantify over it.
  Linux 7.4-rc4 never writes `SCTLR2_EL1`/`SCTLR2_EL2` for the host (only under `arch/arm64/kvm/`).
  Without VHE, `el2_setup.h` also leaves `HCRX_EL2.SCTLR2En` clear.
  With VHE (EL0 in the EL2&0 regime) the spec needs only `SCR_EL3.SCTLR2En` to apply
  `SCTLR2_EL2.CPTA0`, so on such a host the assumption rests on firmware or reset leaving
  `SCTLR2_EL2` zero: not checked.
- **GAP-13 Memory checks the `AArch64_MemSingle` replacement drops.** The replacement
  (`translate/asl/replacements.asl`) accesses Kraken's flat memory directly; an unmapped address
  faults, and the replacement raises no other fault.
  Dropped, and not excluded by any clause of `Inv`:
  - **Permissions.** Kraken cannot represent read-only memory, so it proves that a store to a
    read-only page succeeds, where the processor faults.
    Programs that rely on a write fault are not covered.
  - **Watchpoints.** A debugger's watchpoint would make the access fault; not modelled.

  Excluded by `Inv`: translation regimes other than AArch64's (GAP-2), alignment faults (GAP-9; the
  caller `Mem`, which checks alignment, is kept), profiling (GAP-3), and MTE tag-check faults
  (below).
  Address tagging is not excluded: a branch is covered by the `Low` condition of the theorems, and a
  data address by the hypothesis that `dmem` holds only `Low` addresses (`Rel.memLow`) with the
  replacement's `KrakenAddrCheck`, which makes an access through any other address a model failure
  (GAP-2).
  The memory type is not a clause of `Inv` either: it is a limit (GAP-10).

  **MTE tag-check faults: excluded by `Inv.noTagCheck`, enforced by the replacement's check.**
  `NoTagCheckFaults` says the `TCF0` field of EL0's system control register selects no tag-check
  faults, for reads and for writes (the asymmetric mode faults on reads only).
  The replacement keeps a stand-in for the spec's tag check (`KrakenTagCheck`): an access whose
  encoding permits tag checking (`accdesc.tagchecked`) while tag-check faults are selected is a
  model failure, so every proof must show it is not reached.
  The stand-in is broader than the spec's check (it ignores whether MTE is enabled, `PSTATE.TCO`,
  `TCR_ELx.TBI`/`MTX`/`TCMA` and the memory's tag type), so it can only make the theorems claim
  less.
  Kraken never faults on a tag mismatch, so it would be unsound for a process with synchronous,
  asynchronous or asymmetric tag checking.
  Linux 7.4-rc4 enables MTE for EL0 (`SCTLR_EL1.ATA0`, `cpufeature.c`) but leaves `TCF0` zero unless
  the process opts in with `prctl` (`mte.c`); on a VHE host it writes `SCTLR_EL2.TCF0` through the
  `SCTLR_EL1` name.
  Two configurations fall outside the clause: the reserved `TCF0` value without FEAT_MTE_ASYM_FAULT,
  where the spec asks the implementation for a value (`ConstrainUnpredictableBits`, cut from the
  slice), and Secure EL0 under an AArch32 EL3, where the spec's function is not defined; neither
  concerns Linux.
  With tag-check faults off the real processor still reads the allocation tag and could take an
  external abort doing so; that falls with the other external aborts the replacement drops.
- **GAP-14 Other agents writing memory.** Not assumed away by `Inv`, and not modelled.
  Memory changes only through the instruction being run: the theorems are about one step of a single
  agent.
  Another thread or core, a DMA device, or the kernel writing a mapping the process shares can
  change memory between or during instructions; Kraken has no such writes, so a program whose
  correctness depends on them, or on how they interleave with its own accesses, is not covered.
- **GAP-15 Processor features.** Assumed by soundness, per encoding (`FeaturesOK`).
  Many instruction classes begin their decode by testing a feature of the architecture, and raise
  an Undefined Instruction exception on a processor without it.
  Kraken's AArch64 semantics give every instruction a meaning on every processor, and do not say
  which features they assume.
  `Cls.requires` (`Features.lean`) lists, for each class the encoder emits, the features its
  decode needs, and soundness assumes them of the processor, for the encoding it is about and no
  other (`SoundFor`).
  A program needs the features of all its instructions, on one processor; `witness_ok` gives one
  processor that has them all.
  **No class in scope needs a feature**, so the list is empty and the assumption holds of every
  processor: `translate/check-features.py` (CI) checks the decode text of every class in scope.
  The first that will are those of the acquire and release loads and the atomics (Kraken issue
  #353: `LDAPR` needs FEAT_LRCPC, `LDAPUR` FEAT_LRCPC2, the atomics FEAT_LSE).
  `features_needed` proves that each feature listed is needed (without it the spec raises
  an Undefined Instruction exception where Kraken runs on), so the list cannot assume too much; it is vacuous while the
  list is empty.
  A class that needs a feature and has no entry cannot be proved, so the list cannot assume too
  little either.
  Completeness does not assume the features: without one, the class's decode raises, so
  completeness's premise is false and it holds with nothing assumed.
  This differs from KrakenSDM, which assumes an instruction's features in both directions
  (`README.md`, "Differences from KrakenSDM").
  Features that only change what an instruction in scope does are not listed: the theorems hold
  for both values of each (FEAT_XS for `DSB`, FEAT_GCS for `BL`, `BLR` and `RET` under
  `Inv.noGcs`, FEAT_LSE2 for loads and stores).
  The list can express "needs every one of these features"; a class that needs one of several, or
  a feature only for some field values, would need `FeaturesOK` extended (`check-features.py`
  fails on one).
  Proposed Kraken change: record the features each AArch64 instruction needs, as kraken#249 does
  for x64 (Kraken issue: to be filed).
- **GAP-16 The frame.** Soundness says the step changes only Kraken's state and the spec's
  bookkeeping: `SoundFor` concludes that the spec's state after the step meets `Inv`, has the same
  `St.fixed` and the same `St.frame`, and is related by `Rel` to a Kraken state satisfying `post`.
  `St.frame` (`Statement.lean`) is the spec state with the parts an instruction in scope may change
  erased, so it covers every other field of `St`: the SIMD and floating-point registers (`_Z`), the
  stack pointers of EL1 to EL3, every `PSTATE` field but `N`, `Z`, `C` and `V`, the control
  registers, and the implementation's choices. A field a new translation adds to `St` is covered
  unless it is erased there.
  Erased, besides what `Rel` relates (`_R`, `SP_EL0`, the PC, the flags and the memory), are four
  fields of the spec's bookkeeping, which Kraken does not model and no clause of `Inv` reads:
  `krakenBranched` (the step glue's record that the instruction branched, `Step.lean`),
  `Branchtypetaken` (the type of the last branch, which only exception and debug code read),
  `BTypeNext` (the `BTYPE` the next instruction runs with, set by `BR` and `BLR`; GAP-7) and
  `SPESamplePreviousBranchAddressValid` (cleared by a branch with FEAT_SPE; GAP-3). In-scope
  instructions write these, so they cannot be in the frame; nothing is claimed about them.
  The frame is about `St`, the state of the translated slice of Arm's spec. State the
  architecture has but the slice leaves out is not a field of `St` and is not covered: `FPCR`,
  `FPSR`, `TPIDR_EL0` and `TPIDRRO_EL0`, the exclusive monitor, `FPMR`, and the SVE and SME
  registers other than `_Z`. That no instruction in scope reads or writes them rests on the
  translator's slice (`translate/README.md`): a function that touched them would have kept them.
  So a program whose correctness depends on, for example, the AAPCS64 callee-saved `d8` to `d15`
  around Kraken code is covered for those registers (they are in `_Z`), but not for `FPCR`.

**Implementation choices the spec constrains only by an assertion.** Two clauses of `Inv` require
the processor to obey the spec where the model would let it not.
`Inv.scaGranule` (`ScaGranuleOK`): the implementation-defined single-copy-atomicity granule
("Aligned quantity for atomic access", read on every load and store with FEAT_LSE2) is 16 to 64
bytes and a multiple of 8; 16 is the spec's own assertion, and 64 and the multiple of 8 work around
defects in Arm's spec (`ASL_FINDINGS.md`, finding 1).
`Inv.devpage2` (`Devpage2OK`): the answer for a misaligned access split into bytes
(`Unpredictable_DEVPAGE2`) is a fault or none, as the spec asserts; with Normal memory (GAP-10) it
has no effect.

**Implementation choices: one rule of Arm's feature model.** The translated spec leaves the set of
features free and imposes none of the rules of Arm's feature model.
`Inv.hcxEl2` (`HcxEl2`) assumes one: a processor that implements FEAT_AA64 and FEAT_HCX implements
FEAT_AA64EL2, the constraint `(FEAT_AA64 && FEAT_HCX) ==> FEAT_AA64EL2` of FEAT_HCX in
`Features.json`.
`DSB` needs it: with FEAT_XS, at EL0, `IsHCRXEL2Enabled` asks `ELUsingAArch32(EL2)` once it has
checked FEAT_HCX, before checking that EL2 exists, and that query asserts `HaveEL(EL2)`.
Only this rule is assumed; the theorems hold for every other combination of features, including ones
the model forbids.
`translate/featrule.py` (run in CI) fails unless the bundled `Features.json` still has the
constraint.

**Excluded instructions.** `Instr.excluded`: a branch, `ADR` or `ADRP` whose target is not in a form
Kraken's parser produces (`ConstExpr.parserForm`: a literal or a label, and for `ADRP` also
`:pg_hi21:` of a label).
Kraken reads any other target as an address; assemblers read label-free expressions, differences of
labels and anything with `.` otherwise (`ASL_FINDINGS.md`, finding 16; Kraken issue: to be filed).
The proofs hold of these instructions with Kraken's reading, but the encoder's word is not what an
assembler makes of Kraken's printed text, so no theorem is claimed.
A program parsed from text never contains them; one built as a Lean term can.

Also excluded: the loads and stores Arm's spec leaves CONSTRAINED UNPREDICTABLE
(`Instr.unpredictable`): a pre- or post-indexed access whose base register (not SP) is also a
transfer register (`ldr w1, [x1], #4`), and a load pair whose two destinations are the same
register.
The spec lets the implementation choose (for a load: no writeback, an unknown base, an Undefined
Instruction exception, or no effect; for a store: the old or an unknown value stored, the exception,
or no effect; for a load pair with equal destinations: an unknown value, the exception, or no
effect).
Kraken gives one meaning (Kraken issue #396), so it is unsound for them: `unpredictable_justified`
(`Proofs/Headline.lean`) proves, for each such shape the encoder encodes (the pre- and post-indexed
single-register forms of every width, and the pairs `LDP`, `STP` and `LDPSW`), that from a state
meeting every hypothesis Kraken completes while the spec, choosing the exception, raises Undefined
Instruction; so `unpredictable_unsound`: no `SoundFor` holds.
Kraken's parser rejects these shapes when the registers are concrete; a program with antiquoted
registers, or one built as a Lean term, can contain them.
The differential generator never makes them (`Diff/Kraken.lean`).

**Out of scope.** The theorems are vacuous outside the encoder's scope (`Instr.inScope`), so what it
leaves out is listed, with a reason each, in the ledger `Instr.knownGap` (`Scope.lean`);
`scope_total` and `knownGap_not_inScope` (`Proofs/Scope.lean`) prove that the ledger is exactly the
complement of the scope.
Today: `ldr x0, =imm` (`Literal.pool`, for `LDR` and `LDRSW`), which is not one instruction (the
assembler places the constant in a pool); `PRFM` with writeback; and `LDP`, `STP` and `LDPSW` with a
register offset.
The last two have no encoding: Kraken's syntax admits them, and its semantics give them a meaning,
but its parser never builds them from concrete text, and GNU as and clang reject their printed text
(`translate/check-encodings.py`).
Kraken's syntax admits more such forms inside the scope, which `Instr.isEncodable` rejects whatever
the constants: an extended register of the wrong width, `ADD`/`SUB` shifted by `ROR`, and an index
register whose width or shift does not fit (`ASL_FINDINGS.md`, "Kraken candidates found by
reading").

**Stack alignment (completeness only).** `kraken_complete` assumes `StackOK` for the loads and stores
whose base register is SP (`Instr.spBase`), through `CompletePre`: SP is 16-byte aligned, or the
OS makes misaligned-SP accesses fault (`SA0` set, as Linux does).
No other instruction assumes it.
`completePre_needed` proves the assumption is needed for each of them: there is a state with SP
misaligned and `SA0` clear from which the spec completes and Kraken faults.
Kraken faults on every load or store through a misaligned SP.
Soundness holds without the assumption (and requires that fault, since on a system with `SA0` set a
Kraken that carried on would be unsound).
Where SP is misaligned and `SA0` is clear, Kraken rejects what the processor runs: incomplete, not
wrong.
QEMU user mode does not check SP alignment, so only real hardware can test Kraken's fault; hardware
session 1 did (SIGBUS on every misaligned-SP test, four core types: `SA0` set; `ASL_FINDINGS.md`,
finding 21).
The `kvm` step of the session runs misaligned-SP loads and stores at EL0 with `SA0` clear (kind
`kvmsa0`): the spec predicts that they complete, and Kraken faults, the incompleteness above, on
hardware.
Hardware session 2 ran it (`ASL_FINDINGS.md`, finding 23): with `SA0` clear, all 108 complete on
Cortex-A520, Cortex-A720, Cortex-X4 and Apple M3, as the spec predicts, and Kraken faults on all
108; QEMU's TCG could not show this.

`AddrTopOK`, `NoGcs`, `NoAlignCheck`, `LittleEndian`, `NoPointerCheck`, `NoTagCheckFaults`, `NoSpe`
and `NoBrbe` are required of every state with the same configuration (`St.fixed`: the features,
`PSTATE.EL`/`nRW`/`IL`/`SS`, the control registers those functions read, and the implementation
choices `ScaGranuleOK` and `Devpage2OK` constrain), so they constrain only the configuration, which
no instruction in scope changes.

Every other feature and implementation-defined choice is unconstrained: the theorems quantify over
the spec state's `oracle_*` fields.

**The configuration the witnesses exhibit.** `witness_ok` and `witness_tbi_ok`
(`Proofs/Headline.lean`, `witnessCU`) prove that the hypotheses can be met together, by one state.
That state implements FEAT_AA64, FEAT_AA64EL0 and FEAT_AA64EL1 and no other feature: no EL2, and
none of FEAT_LSE2, MTE, HCX, XS, GCS, SPE or BRBE.
Its `SCTLR_EL1` has only `SA0` set.
Its `TCR_EL1` is zero for `witness_ok`, and has top-byte-ignore on for user addresses (`TBI0`) for
`witness_tbi_ok`.
Its atomicity granule is 16 bytes, `Unpredictable_DEVPAGE2` gives no fault, and the rest of the
state has `aslref`'s initial value.
`witness_linux_ok` and `witness_linux_guest_ok` (`SatisfiableLinux`, `SatisfiableLinuxGuest`;
`Proofs/Headline.lean`, `witnessLinux`) prove the same on a processor configured as Linux
7.4-rc4, its KVM and firmware configure it. It implements AArch64 at every exception level, the
Secure state with Secure EL2, FEAT_VHE, FEAT_LSE2, FEAT_MTE and FEAT_MTE2, FEAT_HCX, FEAT_XS,
FEAT_GCS, FEAT_SPE, FEAT_BRBE, FEAT_CPA and FEAT_CPA2, FEAT_PAuth and FEAT_SCTLR2.
On the host, EL0 is user space of a VHE host: `HCR_EL2` is `HCR_HOST_VHE_FLAGS` (`E2H` and `TGE`
set) and `HCRX_EL2` is what `__init_el2_hcrx` sets.
In the guest, `HCR_EL2` and `HCRX_EL2` are what KVM sets while a guest runs (`TGE` clear), so EL0
is in the EL1&0 regime.
`SCTLR_EL1` and `SCTLR_EL2` are Linux's `INIT_SCTLR_EL1_MMU_ON` with MTE's `ATA` and `ATA0`, and
`TCR_EL1` and `TCR_EL2` are what `__cpu_setup` sets for 4 KB pages, with `TBI0` and, as with
`CONFIG_ARM64_MTE`, `TBI1`.
`SCR_EL3` and `MDCR_EL3` are what Linux needs of firmware (Non-secure, EL2 enabled, the profiling
buffer Non-secure). The constants' docstrings give each field and its source.
`SatisfiableLinux` implies `SatisfiableTBI`, which implies `Satisfiable`; the older two are kept as
the short forms a reader can check by eye.
Limits: each is one witness, so it shows the clauses can hold together on that configuration, not
on every one Linux may set up. The registers the clauses read that the witness does not set are
zero: no shadow stack enabled (`GCSCRE0_EL1`), no profiling (`PMBLIMITR_EL1`, `PMSCR_ELx`) or
branch records (`BRBCR_ELx`), `SCTLR2_ELx` and `MDCR_EL2` zero, and `IPS` and `HA` in `TCR_ELx`.
`TCF0` is clear (no tag checking, `Inv.noTagCheck`). No exception level uses AArch32, and FEAT_RME
is not implemented. The firmware registers are not checked against firmware source.
That the hypotheses hold on yet other configurations is supported by the evidence for each clause
(`Statement.lean`, "The environment, clause by clause") and by the hardware runs, not by a
theorem.
