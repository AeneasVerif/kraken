# Gaps between Kraken and Intel's spec

This file lists places where Kraken's x64 semantics and Intel's executable spec disagree in a way
that would best be fixed by changing Kraken.
`KrakenSDM` never waits for such a change: each gap is worked around by a named hypothesis (in
`SoundFor`, or a clause of `Inv` or `Rel`, in `Statement.lean`), by the processor features an
instruction assumes (`Instr.features`, `Features.lean`), or by leaving the case unproved, and
recorded here.
When Kraken closes a gap, the hypothesis is deleted and the theorems get stronger.

Adding or changing a workaround needs an entry here, evidence where it applies, and review by a
person: a workaround that makes a proof go through without evidence is not allowed.

Each entry records: what the spec requires (in our own words), what Kraken does, the evidence, the
workaround and the hypothesis that carries it, the proposed Kraken change, and status.

Format, so that a diff of this file shows what changed: one sentence per line, one list item per
fact, and no lists inside table cells.

## Index: every place the theorems depart from the SDM or from Kraken

Each divergence is carried by exactly one of these mechanisms, each visible in Lean.
A reader who checks this index and the Lean it points to has seen every place where the headline
`kraken_matches_sdm` claims less than "Kraken's semantics equal the SDM's".
The table names the mechanisms; the lists below it, in the same order, give each one's entries.

| Mechanism | Where in Lean | Effect on the claim |
|---|---|---|
| Hypothesis in the statement | `Inv`, `Rel`, `SoundFor` (`Statement.lean`) | the theorems assume it |
| Required features | `Instr.features`, `Inv σ F` (`Features.lean`, `Statement.lean`) | the theorems hold on processors with those features |
| Not mapped | `generate.py` (forms not translated), `Encode.lean` (no rows), `unmapped`, `noLane`, `noWidth`, `noOperands` (`Scope.lean`) | no theorem for those forms or shapes |
| `imprecise` | `imprecise` (`Statement.lean`) | soundness only, no completeness |
| Errata override | `repZeroCount32`, `repeatFormErrata` (`Env.lean`); `TRUST.md`, "Errata overrides" | the spec model is the SDM as amended by hardware evidence |
| Excluded | `Instr.excluded` (`Statement.lean`), the headline's one hypothesis; `.tested` in `opCoverage` | no theorem for those instructions |
| Not an instruction | `Coverage.directive` (`Coverage.lean`) | no theorem; nothing is claimed about the bytes the assembler emits |
| Outside `Instr.inScope` or `Instr.isEncodable` | `Instr.knownGap` (`Scope.lean`), proved to be exactly the complement of `Instr.inScope` (`scope_total`); `AddrExpr.inScope` and the other `inScope`/`isEncodable` arms (`Encodable.lean`) | no theorem; `MatchesSDM` is vacuous for an instruction with no encoding |
| Interim spec | `bugfinders/KrakenSDM/interim/*.xml`; `TRUST.md`, "Interim specs" | the spec side is our transcription of the SDM PDF, not Intel's XML |
| Printer-only | none (the theorems never go through printed text) | none |
| Not semantic | none | none |

### Hypothesis in the statement

- GAP-1, branches to non-canonical addresses: `SoundFor`'s `Low` condition.
- GAP-2, FS/GS segment overrides: `Inv.dataSegs`.
- GAP-5, CET: `Inv.noCet`.
- GAP-7, alignment checking (#AC): `Inv.noAlignmentCheck`.
- GAP-12, `MXCSR`: `Rel.mxcsr`.

### Required features

- GAP-4: the processor features each instruction assumes (`Instr.features`).

### Not mapped

Three kinds.
Each item starts with the instruction and names the Lean definition that carries it, so that a
change to that definition has one item to change here.

**Spec forms that no Kraken instruction has.**
Nothing is claimed about them.

- `lock` prefixes (GAP-3).

**Not connected yet.**
Kraken has the instruction and the toolchain encodes it, but its spec forms are not translated, so
`Encode.lean` has no row for it and `MatchesSDM` is vacuous.
These are the arms of `Operation.unmapped` and `AvxOperation.unmapped` (`Scope.lean`), and their
constructors are `.unmapped` or `.partial` in `Coverage.lean`.
An item leaves this list when the instruction is proved.

- `prefetch` ([kraken#336](https://github.com/AeneasVerif/kraken/pull/336)): `PREFETCHh`
  (`0F 18 /0`–`/3`) is not translated; `.unmapped` (`Operation.unmapped`).

**No encoding.**
Kraken's AST can express the shape, but no instruction has it, so there is nothing to connect and
the claim loses nothing.
The errors quoted are GNU as 2.47's.

- `psll`, `psrl`, `vpsll` and `vpsrl` at byte lanes (`AvxOperation.noLane`).
  Kraken's parser rejects the mnemonics (`psllb`, `psrlb`, `vpsllb`, `vpsrlb`).
  The spec's byte shifts (`VPSLLB`/`VPSRLB`, AVX10.2's `AVX10_BYTESHIFT`, EVEX only) are not
  assembled by the toolchain ("no such instruction"), so they are not translated
  (`generate.EVEX_FORMS`).
- `vpror` at byte and word lanes (`AvxOperation.noLane`).
  `vprorb` and `vprorw` exist in no ISA, and Kraken's parser rejects them.
- `vpternlog` at byte and word lanes (`AvxOperation.noLane`).
  `vpternlogb` and `vpternlogw` exist in no ISA, and Kraken's parser rejects them.
- `vperm2i128` at an operation width other than ymm (`AvxOperation.noWidth`).
  Kraken's parser never produces it.
- `vperm` at doubleword and quadword lanes on xmm (`AvxOperation.noWidth`).
  `vpermd` and `vpermq` have no 128-bit form ("operand size mismatch").
- `cbw` and `cwd` (kraken#409) at 8 bits (`Operation.noWidth`).
  Kraken's parser never produces them (the width is that of the result, `16 <= w.bits`), and GNU as
  rejects `cbwb` and `cwdb` ("invalid instruction suffix") and `cbtb` ("no such instruction").
  Kraken's printer prints them as `cdqe` and `cqo`, the 64-bit instructions (`cbwName`, `cwdName`).
- `movbe` (kraken#429) at 8 bits (`Operation.noWidth`).
  Its forms have operand sizes 16, 32 and 64 only, and GNU as rejects `movbeb` ("invalid
  instruction suffix").
- `movbe` between two registers or two memory operands (`Operation.noOperands`).
  Kraken leaves both `unimplemented`.
  GNU as rejects two memory operands ("operand type mismatch").
  It encodes `movbe %eax, %ebx` only in APX's EVEX form (opcode map 4), which the spec does not
  have and `check-encodings.py` counts as assemblable only with APX.
- `vpand`, `vpandn`, `vpor` and `vpxor` on zmm or on a register from 16 to 31 (not
  `Instr.isEncodable`: `vex3Ok`).
  AVX-512 has only `vpandd`/`vpandq` and so on, which Kraken does not have ("no EVEX encoding",
  "operand size mismatch").
- `vpcmpeq` (kraken#395) on zmm or on a register from 16 to 31 (not `Instr.isEncodable`).
  Its EVEX forms write a mask register, which Kraken's vector destination is not ("no EVEX
  encoding"), so `generate.py` translates its VEX forms only.
- The legacy `movd`/`movq` (`movToAvx`, `movFromAvx`) and `pcmpeq` on a register from 16 to 31,
  which only EVEX reaches (not `Instr.isEncodable`: `sseMovGprOk`, `psRows`).

### `imprecise`

- `shl`/`shr` at 8 and 16 bits, at any address size: Kraken leaves CF undefined where the SDM
  defines it ([kraken#302](https://github.com/AeneasVerif/kraken/issues/302); `RATCHET.md`).

### Errata override

- Zero-count `addr32 rep movs`/`stos` (GAP-14,
  [kraken#252](https://github.com/AeneasVerif/kraken/issues/252)).

### Excluded

- `addr32 rep movs`/`stos` (GAP-14: Kraken is unsound on older Intel processors).

### Not an instruction

- None since [kraken#381](https://github.com/AeneasVerif/kraken/pull/381), which made sized NOPs
  (`.nop n`, `.nops n`) and alignment (`.align`) directives rather than `Operation`s (GAP-11,
  GAP-13, GAP-15).

### Outside `Instr.inScope` or `Instr.isEncodable`

Each of these is counted apart by `check-encodings.py`, and drawn only by Kraken's fuzzer
(`--source fuzz`).

- By design, at a 32-bit address size (`67` prefix), `rip`-relative and absolute (no base, no index)
  operands (`AddrExpr.inScope32`: Kraken's parser never produces them at that size, nor its printer
  with `addr32`, so only an `Instr` built directly reaches them; the semantics appear to agree), and
  displacements in [2^31, 2^32), which GNU as wraps.
- By design, immediates whose value does not fit the operand, which the assembler truncates without
  a warning (`addb $65535, %al`; the encoder accepts only values that fit, `immOk`, `imm8Ok`).
- By design, a displacement in [2^31, 2^32) of a memory operand with no base
  (`lea 0x80000000, %edx`), which GNU as encodes as the 32-bit value it wraps to (the encoder
  accepts only one that fits in 32 bits signed, `AddrExpr.ok`).

### Interim spec

- `nop`, `vzeroupper`, `vprord`, `vprorq` ([intel/SDM#11](https://github.com/intel/SDM/issues/11)).

### Printer-only

- GAP-8 ([kraken#290](https://github.com/AeneasVerif/kraken/issues/290)).
- GAP-16.
- Closed: GAP-9, GAP-10 and GAP-11.

### Not semantic

- GAP-6.

## Entries at a glance

| Entry | Subject | Mechanism | Status | Upstream |
|---|---|---|---|---|
| GAP-1 | branches to non-canonical addresses | hypothesis (`SoundFor`'s `Low`) | open | [kraken#301](https://github.com/AeneasVerif/kraken/issues/301) |
| GAP-2 | FS/GS segment overrides | hypothesis (`Inv.dataSegs`) | open | not reported; change planned |
| GAP-3 | `lock` | not mapped | open | not reported |
| GAP-4 | required CPU features | required features | workaround in place | not reported; a proposed Kraken tag prototyped here |
| GAP-5 | CET | hypothesis (`Inv.noCet`) | open | not reported |
| GAP-6 | flag computations are not named | not semantic | open | not reported |
| GAP-7 | alignment checking (#AC) | hypothesis (`Inv.noAlignmentCheck`) | open | not reported |
| GAP-8 | printers spell `after_current_instruction` as `.` | printer-only | open | [kraken#290](https://github.com/AeneasVerif/kraken/issues/290) |
| GAP-9 | printers drop parentheses in nested constants | printer-only | closed | [kraken#291](https://github.com/AeneasVerif/kraken/issues/291), fixed by [kraken#372](https://github.com/AeneasVerif/kraken/pull/372) |
| GAP-10 | printers omit `*` on indirect `jmp` and `call` | printer-only | closed | fixed by [kraken#341](https://github.com/AeneasVerif/kraken/pull/341) |
| GAP-11 | AT&T printer prints `nop n` as a memory-operand `nop` | printer-only; not an instruction | closed | [kraken#342](https://github.com/AeneasVerif/kraken/issues/342), fixed by [kraken#381](https://github.com/AeneasVerif/kraken/pull/381) |
| GAP-12 | `MXCSR` | hypothesis (`Rel.mxcsr`) | open | not reported; change planned |
| GAP-13 | zero-size `nop 0` and `nopalign` | not an instruction | closed for `KrakenSDM` | fixed by [kraken#381](https://github.com/AeneasVerif/kraken/pull/381); [kraken#300](https://github.com/AeneasVerif/kraken/issues/300) still open |
| GAP-14 | zero-count `rep movs`/`rep stos` at a 32-bit address size | errata override; excluded | open | [kraken#252](https://github.com/AeneasVerif/kraken/issues/252) |
| GAP-15 | `nopalign` fill byte; alignments that are not powers of two | not an instruction | fill byte fixed | [kraken#303](https://github.com/AeneasVerif/kraken/issues/303), fixed by [kraken#381](https://github.com/AeneasVerif/kraken/pull/381) |
| GAP-16 | printers print `vmovdqa`/`vmovdqu` where only EVEX reaches | printer-only | open | not reported |

## GAP-1: branches to non-canonical addresses

- **Spec:** a near branch (`jmp`, `jcc`, `jrcxz`, `loop`/`loope`/`loopne`, `call`, `ret`) whose
  target is not canonical raises #GP at the branch instruction, before `RIP` changes.
- **Kraken:** sets the program counter to the target and continues.
  For direct branches the target is a label, so this only matters if code is placed at a
  non-canonical address.
  For `ret` and indirect `jmp`/`call` the target is data.
- **Evidence:** reading the spec's near-branch operations, and
  `bugfinders/KrakenSDM/tool/hw-probes/gap1-noncanonical-branch.c` (a taken `jz rel32` from the top
  of the user half to 2^47 + 0x1000, which is not canonical under 4-level paging only, and `jmp`,
  `call` and `ret` to an address that is not canonical under either paging mode; it tells #GP from a
  page fault at the target).
  On an AMD processor (2026-12-04, and all four cases 2026-12-10) the fault is #GP reported at the
  branch, with RSP unchanged, as the spec says.
  Intel SDE 10.13.1 reports it at the target, as Kraken would; SDE is an emulator (`RATCHET.md`,
  cause 1), so this awaits Intel silicon before it counts either way.
- **Workaround:** `SoundFor` assumes only what Kraken proves of executions that stay in user space:
  its Kraken hypothesis is `(Kraken.run i s p).All (fun st => Low st.pc.toBitVec ∧ post st)`, so
  every program counter Kraken reaches is below 2^47 and canonical in every paging mode.
  One condition covers `jcc`, `jrcxz`, `loop`, `jmp`, `call`, `ret` and the indirect forms;
  `jcc_sound`, `jrcxz_sound` and `loop_sound` use it (`Proofs/Jcc.lean`, `Proofs/Jrcxz.lean`,
  `Proofs/Loop.lean`).
  Completeness does not need it: where the spec faults, its hypothesis is false.
  Two consequences: (1) where the spec faults at the branch, Kraken does not fault; it moves to the
  target, and at an address without code its step does nothing (`Directives.interp [] = ret pc s`),
  so the condition is what excludes this case.
  (2) Within a program the condition is discharged by placement (code lies below 2^47), but a
  function's final `ret` makes it a real precondition: the caller's return address must be
  canonical.
  That belongs in Kraken's calling-convention specs.
- **Proposed Kraken change:** make indirect branches and `ret` require a canonical target, or state
  canonicity of return addresses in the calling-convention specs.
- **Status:** open; reported upstream as
  [AeneasVerif/kraken#301](https://github.com/AeneasVerif/kraken/issues/301).

## GAP-2: FS/GS segment overrides

- **Spec:** memory operands may carry an FS or GS override, which adds the segment base.
- **Kraken:** has no segment-override syntax.
- **Workaround:** no memory access carries a segment override: the encoder emits none (no row sets
  `Fields.seg`; it last padded the 10- and 11-byte NOPs, which are directives since kraken#381).
  `Inv.dataSegs` makes `DS` and `SS` ordinary data segments (and `SS` the stack segment, which the
  spec's `Push_Stack` and `Pop_Stack` assert), so a memory operand's segment is the null segment
  (`NullData`, `Proofs/Memory.lean`) and its linear address is its offset.
- **Proposed Kraken change:** add override syntax and FS/GS bases (already planned).
- **Status:** open.

## GAP-3: `lock`

- **Spec:** 18 instruction files have forms with a `LOCK` prefix at the pinned commit (`ADC`, `ADD`,
  `AND`, `BTC`, `BTR`, `BTS`, `CMPXCHG`, `CMPXCHG8B-CMPXCHG16B`, `DEC`, `INC`, `NEG`, `NOT`, `OR`,
  `SBB`, `SUB`, `XADD`, `XCHG`, `XOR`); `xchg` with a memory operand also locks without one.
- **Kraken:** has no `lock` prefix.
  Since [kraken#368](https://github.com/AeneasVerif/kraken/pull/368) it models `xchg` with a memory
  operand as one atomic read-modify-write (`MachineData.rmw`, the `rmw` effect).
- **Workaround:** locked forms are not mapped to any Kraken instruction (`generate.py` does not
  translate them), and the encoder never emits `LOCK`; the environment's lock checks fail
  (`Check_UC_Lock` and the like, `TRUST.md`).
  Kraken's `xchg` with a memory operand is outside `Instr.inScope`: its forms (`XCHG_MEMv_GPRv_1`,
  `XCHG_MEMb_GPR8_1`, encoded `87 /r` and `86 /r` without `LOCK`) lock all the same
  (`acquire_lock`), and the spec model's locked access is not connected to Kraken's `rmw` effect
  yet, so the model fails there.
  `xchg` between registers is in scope, so `opCoverage` labels `xchg` `.partial`.
- **Proposed Kraken change:** a design for locked operations covering all 18 files.
- **Status:** open.

## GAP-4: required CPU features

- **Spec:** forms raise #UD when a CPU feature is absent or the matching OS enablement (`CR4`,
  `XCR0`) is off.
- **Kraken:** does not record which features an instruction needs.
- **Workaround:** the proposed tag, prototyped on our side: `Instr.features` (`Features.lean`) gives
  the features each instruction needs.
  - `avx512`: every VEX and EVEX vector instruction.
  - `sha`: `sha256*`.
  - `adx`: `adcx` and `adox`.
  - `bmi2`: `mulx`, `rorx`, `shlx`, `shrx`, `sarx`, `bzhi`, `pdep` and `pext`.
  - `bmi1`: `tzcnt`, `andn`, `bextr`, `blsi`, `blsmsk` and `blsr`.
  - `lzcnt`: `lzcnt`.
  - None: the other legacy and SSE instructions.
- **What the features assume:** `Inv σ F` assumes a feature's state only when `F` has it, and
  `MatchesSDM i` holds for every `F ≥ i.features`.
  - `Inv.avx512`: `CR4.OSXSAVE` and `XCR0` bits 0, 1, 2, 5, 6, 7.
  - `Inv.sha`: `CPUID.SHA`.
  - `Inv.adx`: `CPUID.ADX`.
  - `Inv.bmi2`: `CPUID.BMI2`.
  - `Inv.bmi1`: `CPUID.BMI1`.
  - `Inv.lzcnt`: `CPUID.LZCNT`.
  - `Inv.sse`, assumed for every instruction: `CR4.OSFXSR` set, `CR0.EM` and `CR0.TS` clear.

  A step keeps the state these clauses read (`St.fixed`), so a proof without features gives one for
  every `F` (`MatchesSDM.ofBase`).
- **Features with no field:** a feature the spec records only as a form's `cpuid-group`, with no
  `CPUID(…)` exception condition, has no field: the forms do not raise on it, so there is nothing to
  assume.
  `avx512` covers their OS enablement as for every VEX and EVEX vector instruction.
  - AVX2: `vperm2i128`, the VEX.256 unpacks, and the VEX `vpadd*`, `vpand`, `vpandn`, `vpor`,
    `vpxor` and `vpcmpeq*` on ymm.
  - AVX512BW: the EVEX `vpunpck{l,h}{bw,wd}`, `vpermi2w`, the EVEX word-lane shifts
    `vpsllw`/`vpsrlw`, and the EVEX `vpaddb` and `vpaddw`.
  - AVX512_VBMI: `vpermi2b`.
  - PCLMULQDQ: `pclmulqdq`.
  - PCLMULQDQ, VPCLMULQDQ, AVX512F and AVX512VL: `vpclmulqdq`.
  - SSE4.1: `pcmpeqq`.
- **Proposed Kraken change:** tag instructions with their required features, so a proof states what
  hardware it assumes.
  `Instr.features` then becomes Kraken's tag.
- **Status:** workaround in place (`Instr.features`); open until Kraken has the tag.

## GAP-5: CET

- **Spec:** `call`, `ret` and indirect `jmp` update shadow-stack and indirect-branch-tracking state
  when CET is enabled.
- **Kraken:** models neither.
- **Workaround:** the environment fails on every CET operation (`Env.lean`, `TRUST.md`), which the
  spec reaches only with `CR4.CET` set; `Inv.noCet` (`¬σ.cr4.getLsbD 23`) states that it is clear.
  The differential test's state (`witness`) has it clear.
  Every near branch reaches CET code (`jmp` and indirect `call` through
  `Is_End_Branch_Enabled_And_Not_Suppressed`, `call` and `ret` through
  `CET::Is_Shadow_Stack_Enabled`), so the proofs of `jmp`, `call` and `ret` use it.
- **Proposed Kraken change:** at minimum, state this in the README's scope list.
- **Status:** worked around by `Inv.noCet`; open until Kraken's scope states it.

## GAP-6: flag computations are not named

Not a semantic gap.

- **Kraken:** computes flags inline in one large `match` in `Operation.interp`, so there are no
  per-operation definitions for lemmas to cite.
- **Workaround:** core lemmas are stated over `BitVec`.
- **Proposed Kraken change:** factor per-operation results into named definitions.
- **Status:** open.

## GAP-7: alignment checking (#AC)

- **Spec:** in user mode with `CR0.AM` and `RFLAGS.AC` set, a misaligned data access of up to 8
  bytes raises #AC.
- **Kraken:** completes misaligned accesses (except where it models #GP for explicitly aligned SSE
  accesses).
- **Evidence:** the spec's `Translate_Logical_To_Linear` (alignment check), and Kraken's
  `MachineData.load`/`store`.
  `bugfinders/KrakenSDM/tool/hw-probes/gap7-alignment-check.c` (`add` from a misaligned 8-byte
  operand with `RFLAGS.AC` set, under Linux, which sets `CR0.AM`) raises #AC on an AMD processor and
  under Intel SDE 10.13.1 (2026-12-04).
- **Workaround:** the invariant states `RFLAGS.AC` clear (`Inv.noAlignmentCheck`).
  No instruction in Kraken's syntax sets it.
- **Proposed Kraken change:** none needed while Kraken has no `popf`/`stac`; if it gains them, model
  #AC or state the assumption in the README.
- **Status:** open.

## GAP-8: Kraken's printers spell `after_current_instruction` as `.`

- **Kraken:** `ConstExpr.after_current_instruction` evaluates to the end of the instruction
  (`p.upper`).
  The Intel and AT&T printers (`PrintIntel.lean`, `PrintATT.lean`) print it as `.`, except in the
  two shapes the parser produces for `rip`-relative operands and branch targets
  (`L - after_current_instruction`), which they print as plain `L`.
- **Toolchain:** in GNU `as`, `.` is the address of the *start* of the instruction.
  Seen with GNU `as` on x86-64 Linux: `add rax, OFFSET (L - .)` with `L` immediately after the
  instruction assembles to the immediate 6 (the instruction's length), where Kraken's semantics
  gives 0.
- **Why it is listed here:** this file is for disagreements best fixed in Kraken; this one is
  between Kraken and the assembler rather than Kraken and the spec, and was found while checking
  encodings of symbolic constants.
- **Effect on `KrakenSDM`:** none on the theorems, which relate Kraken's semantics to bytes and
  never go through printed text.
  It is a disagreement between Kraken's printers and its semantics, so a program printed and
  reassembled by Kraken can behave differently from what Kraken proved about it.
- **Workaround:** none needed here.
  The parser never produces `after_current_instruction` outside the two unwrapped shapes, so printed
  programs that came from the parser are unaffected.
- **Proposed Kraken change:** print `after_current_instruction` in a way `as` reads as the end of
  the instruction (for example, a local label after it), or reject it in the printers outside the
  unwrapped shapes.
- **Status:** open; reported upstream as
  [AeneasVerif/kraken#290](https://github.com/AeneasVerif/kraken/issues/290).

## GAP-9: Kraken's printers drop parentheses in nested constants (closed)

- **Kraken:** the AT&T printer (`PrintATT.lean`) prints `.sub a b` as `a-b` without parentheses, so
  `L - (M - 4)` prints as `L-M-4`, which GNU `as` reads as `(L - M) - 4`.
  Seen with the printer's own output: `addq $L-M-4, %rax`, with `L = 100` and `M = 10`, assembles to
  the immediate 86, where Kraken's semantics give 94.
  The Intel printer parenthesizes every sum and difference.
- **Why it is listed here:** like GAP-8, a disagreement between Kraken's printer and its semantics,
  found while checking encodings of symbolic constants.
- **Effect on `KrakenSDM`:** none on the theorems, which never go through printed text.
  `bugfinders/KrakenSDM/tool/check-encodings.py` prints constants itself, fully parenthesized.
- **Workaround:** none needed here.
  The printer's docstring says values outside the parser's image (such as nested arithmetic) won't
  round-trip, and the parser produces no nested differences.
- **Proposed Kraken change:** parenthesize the right operand of `-` (or every operand, as the Intel
  printer does).
- **Status:** closed: [kraken#372](https://github.com/AeneasVerif/kraken/pull/372) parenthesizes
  nested sums and differences
  ([AeneasVerif/kraken#291](https://github.com/AeneasVerif/kraken/issues/291), closed).

## GAP-10: Kraken's printers omit `*` on indirect `jmp` and `call` (closed)

- **Spec:** not a semantic gap.
  The AT&T syntax for an indirect near branch marks the operand with `*` (`call *%rax`,
  `jmp *8(%rax)`); without it GNU as warns ("indirect call without `*'") and LLVM's assembler
  rejects the line.
- **Kraken:** `PrintATT.target` printed `call %rax` and `jmp 8(%rax)`.
  Kraken's parser accepted that form, so Kraken round-tripped, but its output did not assemble with
  `--fatal-warnings` or with LLVM.
- **Evidence:** `bugfinders/KrakenSDM/tool/check-encodings.py` (before it added the `*` itself)
  rejected every indirect `jmp`/`call`; `as --64` and `clang -c` on `call %rax`.
- **Workaround:** none needed now.
  `bugfinders/KrakenSDM/tool/check-encodings.py` (`gas_syntax`) still adds a `*` to a line that
  lacks one, so that it checks the encoder independently of the printer.
- **Kraken change:** `PrintATT.target` prints `*` before a register or memory target, and the parser
  accepts it ([kraken#341](https://github.com/AeneasVerif/kraken/pull/341)).
- **Status:** closed by kraken#341.

## GAP-11: Kraken's AT&T printer prints `nop n` as a memory-operand `nop` (closed)

- **Spec:** not a semantic gap.
  `nop n` is Kraken's `n` bytes of no-operation (`Operation.nop`, whose size is `n`).
- **Kraken:** `PrintATT.lean` prints `.nop n` (for `n ≠ 1`) as `nop n`, which GNU as reads as a
  `nop` whose operand is the absolute address `n`: `nop 5` assembles to `0F 1F 04 25 05 00 00 00`
  (`nopl 0x5`, 8 bytes, with the warning "no instruction mnemonic suffix given"), whatever `n` is.
  The Intel printer prints `.nops n`, which GNU as assembles to `n` bytes of NOPs (one instruction
  up to 11 bytes).
- **Evidence:** `as --64` (GNU Binutils 2.47) on `nop 5` and on `.nops 5`.
- **Effect on `KrakenSDM`:** none on the theorems, which never go through printed text.
- **Workaround:** `bugfinders/KrakenSDM/tool/check-encodings.py` rewrites `nop n` as `.nops n`
  (`gas_syntax`), since it checks the encoder, not the printer.
- **Not one instruction:** `nop 0` (no bytes) and `nop n` for `n ≥ 12` (several instructions) are
  not covered by the one-instruction statement, and the encoder does not accept them.
  `nopalign` is an assembler directive, not an instruction (`Coverage.directive`; GAP-13, GAP-15).
- **Proposed Kraken change:** print `.nops n` in `PrintATT.lean` too.
- **Status:** closed by [kraken#381](https://github.com/AeneasVerif/kraken/pull/381)
  ([kraken#342](https://github.com/AeneasVerif/kraken/issues/342)): `Operation.nop` is now only the
  one-byte `nop` (`90`); sized NOPs are the directives `.nop n` and `.nops n`, which both printers
  print as such.
  The entry above describes the state before.

## GAP-12: `MXCSR`

- **Spec:** SSE floating-point instructions read `MXCSR`'s control bits (rounding control `RC`, bits
  13–14; `FTZ`, bit 15; `DAZ`, bit 6; the six exception masks, bits 7–12) and OR the exceptions they
  raise into its sticky status flags (bits 0–5).
  An unmasked exception faults.
- **Kraken:** has no `MXCSR`.
  `sseBinOp` (`Kraken/X64/Semantics.lean`) rounds to nearest even, does not flush denormals, never
  faults (an invalid operation gives the default NaN), and records no exception flags.
  Those are the control bits of the default value `0x1F80` (`RC` = 00, `DAZ` = `FTZ` = 0, all
  exceptions masked), which is also the initial value the x86-64 psABI gives a process.
- **Workaround:** a `Rel` clause (not an `Inv` clause, because it is phrased against Kraken's state)
  says that the spec's `MXCSR[15:6]` equals the control bits of a `KrakenSDM`-side function of
  Kraken's state, which returns `0x1F80` for every state.
  The status flags, bits 0–5, are unconstrained.
  - The whole value cannot be fixed: `addps` sets status flags (an inexact sum turns `0x1F80` into
    `0x1FA0`), so `Rel` would not hold after the step and `SoundFor` would be unprovable.
  - Leaving the status flags free loses nothing today: no instruction Kraken supports reads `MXCSR`
    (there is no `stmxcsr`, `ldmxcsr`, `fxsave` or `xsave`), and with every exception masked they
    cannot cause a fault.
- **Effect on `KrakenSDM`:** the theorems say nothing about `MXCSR`'s status flags, and assume the
  default control bits.
  A program that changes the rounding mode or unmasks an exception is outside Kraken's model.
- **Proposed Kraken change (planned):** add `MXCSR` to Kraken's machine state, have `sseBinOp` read
  `RC`, `DAZ` and `FTZ` and record exception flags, and add `ldmxcsr`/`stmxcsr` if wanted.
  - When the field exists, the `KrakenSDM`-side function becomes that field (one line).
  - When Kraken records the status flags, the clause covers all 32 bits and the mask goes away.
- **Status:** open.
  The workaround is in place: `mxcsrOf` (`Statement.lean`, returns `0x1F80`) and the clause
  `Rel.mxcsr` (`σ.mxcsr.extractLsb' 6 10 = (mxcsrOf st.data).extractLsb' 6 10`).
  Bits 16 to 31 are unconstrained too: they include `DAZ16` and `FTZ16`, which the spec reads only
  for 16-bit floating point and whose positions are not published at the pin, so the environment
  gives them no accessor (`TRUST.md`).
  `addps` and `subps` are proved under the clause (`Proofs/Addps.lean`); the status flags the spec
  sets are not compared with anything.

## GAP-13: zero-size `nop 0` and `nopalign` have a size in Kraken's layout (closed)

- **Spec:** not a semantic gap.
  GNU as emits no bytes for `.nops 0`, nor for an `.align` (`nopalign`) at an address that is
  already aligned.
  For one directive that is the less likely case (about one in sixteen for `.align 16`), but a
  program with many alignment directives almost certainly has one.
- **Kraken:** `Instr.fakeSize` gives `nop 0` one byte (`max 1 sz`), and `Layout.instrSize_pos`
  (`Kraken/Layout.lean`) requires every instruction, `nopalign` included, to have a positive size,
  so no layout can give either zero bytes.
  `fakeLayout` is used by the runner, the fuzzer and the examples to resolve labels, so a label
  difference or `rip`-relative value across a `nop 0` is one larger than in the assembled program.
- **Evidence:** `as --64` (GNU Binutils 2.47) on `a: .nops 0; b: .quad b-a` gives `b - a = 0`;
  `.align 16` at an aligned offset emits nothing.
- **Effect on `KrakenSDM`:** none on the per-instruction theorems; `nop 0` and `nopalign` are out of
  scope there (GAP-11, `Coverage.directive`).
  A program-level statement can only cover an assembled program through a layout matching its
  addresses, and a program with even one zero-size padding has none.
- **Proposed Kraken change:** allow zero-size instructions in `Layout` for `nop 0` and `nopalign`
  (or move them out of `Operation`, among the directives with labels), or reject them.
- **Status:** closed by [kraken#381](https://github.com/AeneasVerif/kraken/pull/381) for
  `KrakenSDM`'s purposes: `nop 0` and `nopalign` are gone from `Operation`.
  The directive `.nops n` takes `n` bytes, zero included; `.align` takes `Layout.alignSize`, which
  may be zero; `.nop n` takes `max 1 n` bytes (`Directive.fakeSize`), as GNU as emits for `.nop 0`
  (one byte).
  [kraken#300](https://github.com/AeneasVerif/kraken/issues/300) is still open upstream.
  The entry above describes the state before.

## GAP-14: zero-count `rep movs`/`rep stos` at a 32-bit address size

- **Spec (as amended):** with `RCX[31:0]` zero, an `addr32 rep movs`/`rep stos` writes no register
  in the SDM.
  Processors differ, so an errata override (`TRUST.md`, "Errata overrides"; `repZeroCount32` in
  `Env.lean`) allows exactly three outcomes: nothing written (AMD), `RCX`'s upper half cleared
  (older Intel), or `RCX` and the pointer registers' upper halves cleared (recent Intel).
- **Kraken:** `MachineData.repString` (`Kraken/X64/Semantics.lean`) makes one joint choice: either
  nothing is written or `RCX` and the pointers are all cleared.
  It lacks "`RCX` only", so on an older Intel processor its claim about the pointers would be wrong.
- **Evidence:** kraken PR #247 (an AMD Zen 5 processor clears nothing; the GitHub CI runner clears
  `RCX` and the pointers); Linux KVM commit 428e3d08574b (the AMD and the two Intel behaviours).
  The probe `probes/rep-addr32-zero.c`, for `movs` and `stos` at every width: an AMD Zen 3 processor
  clears nothing; an Intel Core i7-7700K (CPUID signature `0x906e9`) and an Intel N200 (`0xb06e0`)
  clear `RCX` and the pointers.
  The "`RCX` only" outcome has not been observed directly; it rests on the KVM commit.
- **Workaround:** the differential test compares register by register, where both sides leave `RCX`,
  `RSI` and `RDI` undetermined, so it cannot see the missing joint outcome; it counts these runs
  separately as "GAP-14 (zero-count addr32 rep, known unsound)" rather than as agreement.
  The case is unproved: `.regular .W32 _ (.movs true)` and `.regular .W32 _ (.stos true)` are listed
  in `Instr.excluded` (`Statement.lean`), so the headline `kraken_matches_sdm` makes no claim about
  them; `Instr.proved` does not include them, and `movs`/`stos` are `.tested` in `opCoverage`.
  At a 32-bit address size only the forms without `rep` are proved (`str32_matches`); with `rep`,
  `rep32_matches_ecx` proves soundness and completeness wherever `ECX` is nonzero, as a standalone
  theorem, so the gap is exactly the zero count.
- **Proposed Kraken change:** kraken#252, which makes each register's write-back an independent
  choice.
  Kraken then allows more outcomes than the override, so the instruction moves from `Instr.excluded`
  to an `imprecise` entry (sound, not complete).
- **Status:** open; waiting on
  [AeneasVerif/kraken#252](https://github.com/AeneasVerif/kraken/issues/252).

## GAP-15: `nopalign` with a fill byte, and alignments that are not powers of two

- **Spec:** `nopalign a (some p)` prints as `.align a, p`: `p` is the fill byte (GNU as's second
  `.align` operand), not a maximum skip, which Kraken cannot express.
  GNU as fills code padding with NOPs when there is no fill byte or the fill is `0x90`, and
  otherwise with `p` repeated.
  Those bytes are instructions if executed: `.align 16, 0` pads with `00 00 …`, which decodes as
  `add [rax], al`, a memory write.
- **Kraken:** `nopalign` is `next s` (`Kraken/X64/Semantics.lean`) whatever `p` is, so if padding
  with a fill other than `0x90` is executed, Kraken is unsound there.
  Kraken also accepts any alignment (`nopalign 3`, `nopalign 1000`), while GNU as rejects alignments
  that are not powers of two ("alignment not a power of 2").
- **Evidence:** `as --64` (GNU Binutils 2.47) and `objdump -d` on `.align 16, 0` and on `.align 3`.
- **Effect on `KrakenSDM`:** none on the theorems: `nopalign` is a directive (`Coverage.directive`),
  with no `MatchesSDM`, and nothing is claimed about the padding the assembler emits for it.
- **Proposed Kraken change:** treat a fill other than `0x90` in code as data (executing it is
  `unimplemented`, like `byteArray`) or reject it; reject alignments that are not powers of two.
- **Status:** the fill byte is fixed by [kraken#381](https://github.com/AeneasVerif/kraken/pull/381)
  ([kraken#303](https://github.com/AeneasVerif/kraken/issues/303), closed): executing `.align`
  padding is `unimplemented` unless the fill is `0x90`, and `.align` is a directive, outside the
  per-instruction theorems.
  Kraken still accepts alignments that are not powers of two, which GNU as rejects, so no assembled
  program reaches them.
  The entry above describes the state before.

## GAP-16: Kraken's printers print `vmovdqa` and `vmovdqu` where only EVEX reaches

- **Spec:** not a semantic gap.
  `vmovdqa` and `vmovdqu` name the VEX instructions only (`VEX.128/256.66.0F 6F/7F`,
  `VEX.128/256.F3.0F 6F/7F`): on a zmm register, or on a register from 16 to 31, the instruction is
  `vmovdqa32`/`vmovdqa64` or `vmovdqu8`/`16`/`32`/`64` (EVEX).
  GNU as rejects `vmovdqa %zmm1, %zmm2` and `vmovdqu %zmm1, %zmm2` ("operand size mismatch") and
  `vmovdqa %xmm17, %xmm2` and `vmovdqu %xmm17, %xmm2` ("no EVEX encoding"), in AT&T and Intel
  syntax.
- **Kraken:** the parser reads `vmovdqa` and `vmovdqa64` as `AvxOperation.vmovdqa`, and `vmovdqu`,
  `vmovdqu8`, `vmovdqu16` and `vmovdqu64` as `AvxOperation.vmovdqu` (kraken#309), and
  `PrintATT`/`PrintIntel` print them as `vmovdqa` and `vmovdqu` at every vector length and register.
  So such a move on zmm or registers 16 to 31 prints as text that does not assemble.
  The semantics are not affected: Kraken never masks, and unmasked these are the same moves as
  `vmovdqa32` and `vmovdqu32`.
- **Evidence:** `as --64` (GNU Binutils 2.47) on `vmovdqa %zmm1, %zmm2`, `vmovdqa %xmm17, %xmm2`,
  `vmovdqa (%rax), %ymm20`, `vmovdqu %zmm1, %zmm2`, `vmovdqu %xmm17, %xmm2`, and on the same lines
  with `.intel_syntax noprefix`.
- **Workaround:** the encoder encodes `.vmovdqa` and `.vmovdqu` there as `vmovdqa32` and `vmovdqu32`
  (`vmovdqaRows`, `vmovdquRows`), and `bugfinders/KrakenSDM/tool/check-encodings.py` rewrites the
  printed `vmovdqa`/`vmovdqu` to `vmovdqa32`/`vmovdqu32` there (`evex_vmovdqa`), since it checks the
  encoder, not the printer.
- **Proposed Kraken change:** print `vmovdqa64`/`vmovdqu64` (or the `32` forms) for
  `.vmovdqa`/`.vmovdqu` on zmm or a register from 16 to 31, or keep the EVEX names as constructors
  of their own.
- **Status:** open; not yet reported upstream.
