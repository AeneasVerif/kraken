# Findings from Arm's machine-readable A64 specification

What KrakenASL has found while bundling, slicing, type-checking, translating and testing Arm's
A-profile machine-readable release, and checking Kraken against it, so far. Arm's text may not be
reproduced, so this file names spec functions, types and values and does not quote the ASL.

- Release: `ISA_A64_xml_A_profile-2026-12_na`, `SysReg_xml_A_profile-2026-12_na`,
  `AARCHMRS_A_profile-2026-12_na` (SHA-256 in `translate/prepare.py`), documented by the Arm ARM
  DDI 0487 N.a.
- Tools: herdtools7 at commit `ec1267466` (`aslref` 1.0-EAC3, `bundler.py`).
- "The slice" is what the 139 instruction classes of `translate/roots.txt` reach: the 138 classes
  the encoder emits (`encoderClasses`, `RATCHET.md`: the 137 in scope and the generic hint
  `instr_hint`, under which `NOP`'s word is also proved), and `instr_prfm_lit` (`PRFM` from a
  label, which Kraken has no syntax for). "Outside the slice" findings come from type-checking the whole
  release and have not been investigated further.

Status key: **spec** = a defect or omission in Arm's release; **tool** = in herdtools7 or GNU
binutils; **note** = not a defect, but it shapes how KrakenASL models the spec; **kraken** = about
Kraken's AArch64 syntax, printer or semantics; **hw** = observed on real processors.

## Summary

| # | Finding | Kind | Affects Kraken's instructions? | Our handling |
|---|---|---|---|---|
| 1 | The SCA-granule size the spec allows (16 to 4096 bytes) fails its own type conversion above 64, and fails its own single-copy-atomicity assertion unless a multiple of 8 | spec | Yes: every general-purpose load and store on a processor with FEAT_LSE2 | `Inv.scaGranule`: granule ≤ 64, a multiple of 8 |
| 2 | Three functions used but declared nowhere | spec | Yes | `translate/asl/interface.asl` |
| 3 | Eight register-family types undefined | spec | Yes (`SCTLRType` decides SP alignment checks) | EL1 layout, trusted; fields checked (`famcheck.py`) |
| 4 | Implementation parameters used but undeclared | spec | Yes (`NUM_PMU_COUNTERS`, `AMCG1IDR_COUNTER_MASK`) | `config` values |
| 5 | Features tested but missing from `Features.json` | spec | No | Added at bundling |
| 6 | A register type declared twice | spec | Yes (type only) | One copy dropped |
| 7 | Register fields the bundled types lack | spec or tool | No | None needed (outside the slice) |
| 8 | Allowed CONSTRAINED UNPREDICTABLE outcomes are machine-readable only as call-site assertions | note | Yes (46 calls in the slice) | `Inv.devpage2`; the overlap shapes are in `Instr.excluded` (`unpredictable_justified`) |
| 9 | Mutual recursion among eight exception-level functions | note | Yes | Fuel; running out is a model failure. Arm's one recursion limit there: finding 22 |
| 10 | Decode tables leave some UNDEFINED encodings to the instruction pseudocode | note | Yes | Decode = table, then decode pseudocode |
| 11 | GNU objdump decodes 4 words the decode table leaves unallocated | tool | No | Recorded |
| 12 | herdtools7 pipeline out of step with the 2026-12 release | tool | — | Worked around in `prepare.py` |
| 13 | asllib's printer output does not parse back | tool | — | Slicer copies source text |
| 14 | `aslref` resolves `ARBITRARY` deterministically | note | — | Limits the differential test, not the theorems |
| 15 | Mask patterns were lowered with their quotes | ours | Yes (fixed) | Fixed in the lowering |
| 16 | A constant expression without a label, as a branch or `ADR` target: Kraken reads an address, assemblers an offset; `.` differs too | kraken | Only for syntax Kraken's parser does not produce | In `Instr.excluded` (`ConstExpr.parserForm`); Kraken fix open (Kraken issue: to be filed). `check-encodings.py` reports these shapes apart |
| 17 | herdtools7's bundler writes its output in thread completion order | tool | — | One job, and sorted, in `prepare.py` |
| 18 | Top-byte-ignore: Kraken's `BR`, `BLR`, `RET` keep a tagged target's tag in the PC; accesses through tagged data pointers fault | kraken | Yes: indirect branches; loads and stores | Open: `Low st.pc` in `SoundFor` and `CompleteFor`; data: `Rel.memLow` and a model failure (`KrakenAddrCheck`) (GAP-2). Kraken issue #399 |
| 19 | Kraken's AArch64 fuzzer cannot see the writeback overlap or configuration-dependent faults | kraken | Yes: the shapes of finding 8; faults through a misaligned SP | Nothing in the theorems; Kraken issue: to be filed (draft) |
| 20 | Processor configuration Kraken builds in without saying so: no alignment faults, little-endian data, no MTE tag-check faults, no shadow stack, no checked pointer arithmetic; always a fault on a misaligned SP; no read-only memory | kraken | Yes: every load and store; `BL`, `BLR`, `RET` | `Inv` clauses (GAP-8, 9, 11, 12, 13); `StackOK`; read-only memory is a gap (GAP-13). Kraken issue: to be filed |
| 21 | Hardware session 1: the CONSTRAINED UNPREDICTABLE shapes Kraken gives one meaning (#396) are Undefined Instruction on real cores (`LDP` equal destinations on all four core types; writeback overlap on two) | hw | Yes: the shapes of finding 8 | Confirms the exclusion (`Instr.excluded`, `unpredictable_justified`); #399, SA0 and straddling pairs observed as modelled. `hwresults/` |
| 22 | `recurselimit 1` on `ELUsingAArch32` is too small: the spec nests it 3 deep, and 2 deep on configurations `Features.json` allows, some matching shipping cores | spec | Yes: branches, loads and stores with AArch32 at EL1 and VHE, which `Inv` allows; not the witness | Replaced with limit 3 (trusted), pinned (`check-recurselimit.py`); Arm report: to be reported. The reference's formal rule is off by one (tool; to be reported) |
| 23 | Hardware session 2 and the kvm session: at EL0 under Linux's configuration and with `A` set, `SA0` clear, `E0E` set or `TBI0` clear, four core types behave as the spec predicts; Kraken diverges exactly outside its assumptions | hw | Yes: every load and store; `BR`, `BLR`, `RET` | Confirms that `Inv.noAlignCheck`, `Inv.littleEndian`, `StackOK` (completeness) and `Low`/`MemLow` are needed; no errata override. `hwresults/` |
| 24 | Without FEAT_LSE2, an unaligned Load-Acquire or Store-Release completes in the pseudocode; the Arm ARM's text says it takes an Alignment fault | spec | No: no acquire or release instruction is in scope yet | None needed today; decides the alignment rule of the planned acquire and release loads and stores. Arm report: to be reported |
| 25 | GNU as keeps only the low 32 bits of a load or store's immediate offset, without a warning | tool | Only for instructions Kraken's parser does not produce | A reported category of `check-encodings.py --source fuzz` |

## 1. SCA-granule size: the spec fails above 64 bytes, or unless a multiple of 16 (spec)

`AllInSCAGranule` reads the implementation-defined value "Aligned quantity for atomic access" with
`ImpDefInt` and asserts it lies between 16 and 4096. It then calls `AllInAlignedQuantity` with that
value as the alignment. `AllInAlignedQuantity` converts its alignment to `AddressSize`, which is
`integer{3..64}`. Everywhere else in the shared pseudocode `AddressSize` is a size in **bits**:
input-address sizes, granule bits, table-index bit positions. The SCA-granule size is in **bytes**.

**Consequence.** For every granule above 64 bytes, which the spec's own assertion allows, the
conversion is a dynamic error, on every access, aligned or not. That is a failure of the
specification, not an architectural outcome.

**Reach.** The generic `Mem` accessor calls `AllInSCAGranule` on every access by a processor with
FEAT_LSE2. FEAT_LSE2 is mandatory from Armv8.4, so this covers every general-purpose load and store
on such processors. `AArch64_CheckAlignmentFault` also calls it, for exclusive and atomic accesses.

**Evidence.**
- `aslref`, `ldr` with FEAT_LSE2 on: the type-conversion error at granules of 65, 128, 1024 and
  4096, including on an address aligned to the 128-byte granule; no error at 16, 32 or 64; no error
  with FEAT_LSE2 off.
- The Lean translation fails at the same point.
- In the differential test, every load and store class failed this way at granules of 128 to 4096,
  on both sides.

**Likely fix in the spec:** the conversion should be to an integer type for byte sizes (or none),
not `AddressSize`.

**A second problem: granules that are not a multiple of 16.** The spec's assertion bounds the
granule only to 16 to 4096 bytes, so it allows 20, 24 or 40. With FEAT_LSE2, `Mem` sends an access
aligned to its size to `AArch64_MemSingle` in one piece even when it is not within one granule, and
the single-copy-atomic read and write assert that it is. With a granule of 20, an aligned `LDR X`
at address 16 (bytes 16 to 23, across the boundary at 20) fails that assertion.
`aslref`, with the assertion in place: granule 20 fails; 16, 24, 32, 40, 48 and 64 pass at the
addresses tried. For an access of at most 8 bytes a multiple of 8 suffices, and every access `Mem`
sends whole without first checking the granule is one, in this scope (a pair is sent whole only
after `Mem` has checked that it lies in one granule). An aligned 16-byte access sent whole, as for a
SIMD register, needs a multiple of 16.
Likely fix in the spec: require the granule to be a multiple of 16 (or a power of two).

**Our handling.** The theorems assume a granule of at most 64 bytes and a multiple of 8
(`Inv.scaGranule`, `ScaGranuleOK` in `Statement.lean`), until Arm fixes the spec. The replacement
for `AArch64_MemSingle` keeps the spec's assertion (`KrakenSingleCheck` in
`translate/asl/replacements.asl`), so the theorems prove that it holds; the negative controls show
that the proofs need each bound. The differential test picks 16, 32 or 64.

**Status:** report to Arm drafted; not yet sent.

## 2. Functions used but declared nowhere (spec)

- `IsFeatureImplemented`: whether the processor has a feature.
- `ReservedEncoding`.
- `See`.

These are not in the shared pseudocode, the instruction files or the register files. The rest of the
implementation-defined interface is declared by the release itself as `impdef` functions:
`ImpDefBool`, `ImpDefInt`, `ImpDefBits`, `ImpDefBit`, `ImpDef`, `ImpDefMemoryAttributes` and
`Unimplemented`.

**Handling.** `translate/asl/interface.asl` declares the three. `IsFeatureImplemented` is `impdef`,
so it becomes an oracle that the theorems quantify over. The other two are model failures if reached.

## 3. Register-family types undefined (spec)

The shared pseudocode uses eight types for accessors that select a register by exception level, but
the release defines none of them:

| Type | Used for |
|---|---|
| `SCTLRType` | `SCTLR_EL` |
| `ESRType` | `ESR_EL` |
| `MAIRType` | memory attributes |
| `PMBSRType` | `PMBSR_EL` |
| `TRBSRType` | `TRBSR_EL` |
| `S1PIRType` | stage 1 permission indirection |
| `S2PIRType` | stage 2 permission indirection |
| `S1PORType` | stage 1 permission overlays |

**Handling (trusted).** Each is given the layout of its EL1 register (EL2 for the stage 2 type);
`MAIRType` is a plain 64-bit value. Where the registers of a family differ in layout, a field read
through the family type uses the EL1 positions. This matters to Kraken: `CheckSPAlignment` reads
`SCTLR_ELx().SA0` and `.SA` through `SCTLRType`.

**Check.** `translate/famcheck.py` (run in CI after `prepare.py`) checks this over the whole spec
slice and `replacements.asl`, not only what the proofs read. Its OCaml pass
(`translate/ocaml/famcheck.ml`) lists every field read or written through a value of a family type,
from aslref's parsed and type-checked ASTs, and compares the field's bit positions in every member
register's own type in the bundled `registers.asl` (the members are the registers the family's
accessors read and write). It stops on any form it does not handle, and on a family value made
outside its accessors, stored in a global, field or tuple, or converted to another type with
fields. The report is pinned in `translate/famcheck-expected.txt`, so a new release cannot change a
layout, a field or a family silently. In this release only `SCTLRType` is in the slice; its fields
`E0E`, `EE`, `SA`, `SA0` and `nAA` are read (none written), all at the same position in
`SCTLR_EL1`, `SCTLR_EL2` and `SCTLR_EL3`, except that `SCTLR_EL3` has no `E0E` or `SA0`. Both are read
only through `SCTLR_ELx`, and `sctlr_elx_inv` (`Proofs/Family.lean`) proves that under `Inv` it
reads `SCTLR_EL1` or `SCTLR_EL2`: EL0's stage 1 translation regime is never EL3. So the EL1 layout
is the right one for every field the slice reads through a family type. In Arm's XML `SCTLR_EL2`'s
`E0E` and `SA0` are fields only when `EffectiveHCR_EL2_E2H()` is 1 (and `nAA`, like `SCTLR_EL1`'s,
only with FEAT_LSE2); the bundled `SCTLR_EL2_Type` declares them unconditionally at the positions
above, with the condition as a comment. The condition does not matter here: EL0's regime is EL2
only when `ELIsInHost(EL0)`, which requires `EffectiveHCR_EL2_E2H()` and `HCR_EL2.TGE` both 1, and
the spec reads `nAA` only with FEAT_LSE2.

## 4. Implementation parameters used but undeclared (spec)

- **In the slice:**
  - `NUM_PMU_COUNTERS`: number of performance-monitor event counters; we allow 0 to 31.
  - `AMCG1IDR_COUNTER_MASK`: which group 1 activity-monitor counters exist; a 16-bit mask.
- **Outside the slice:** `NUM_BREAKPOINTS`, `NUM_WATCHPOINTS`, `NUM_AMU_CG1_MONITORS`,
  `NUM_TRC_CLAIM_TAGS`, `NUM_ERROR_RECORDS`, `NUM_CTX_CMPs`, `NUM_ABL_CMPs`, `INDEX_MAX_CTX_CMP`,
  `AMCG1IDR_OFFSET_MASK`.
- **Also outside the slice:** the register `TRBMPAM_EL1` is used, but herdtools7's bundler cannot
  represent it and herdtools7 ignores it.

**Handling.** The two in the slice are declared as ASL `config` values in
`translate/asl/interface.asl`. They become implementation choices, constrained only by the ranges
written there.

## 5. Features tested but missing from `Features.json` (spec)

The pseudocode tests `FEAT_GCIE`, `FEAT_GCIE_LEGACY` and `FEAT_RASSA_ACR`, but `Features.json`
does not list them. herdtools7 adds `FEAT_RASSA_ACR` and `FEAT_RASSAv2` by hand; we add the GCIE
pair (`EXTRA_FEATURES` in `prepare.py`). None is reached by Kraken's instructions.

## 6. A register type declared twice (spec)

`BRBINF_EL1_Type` (branch record buffer) is declared both in the shared pseudocode and in the
register XML. Their fields agree. We drop the register file's copy.

## 7. Register fields the bundled types lack (spec or tool; outside the slice)

The whole release fails strict type-checking on fields that the bundled register types do not have:

- `MPAMIDR_EL1.MPAMv2` and `.MPAMv0or1px`;
- `TCR_EL2.E2H0` and `.E2H1`;
- `EDPCSR.SC2_0` and `.SC2_1`;
- `AMCNTENSET1_EL0.P`;
- `RGSR_EL1.RRND0`;
- `PAR.F0_32` and `.F0_64`.

A handful of undefined locals follow from these. Several of these registers are on herdtools7's lists
of registers with conditional, moving or included fields, so the cause may be how the bundler
represents such fields rather than the XML. Not investigated, since none is reached from Kraken's
instructions.

## 8. Allowed CONSTRAINED UNPREDICTABLE outcomes are only call-site assertions (note)

`ConstrainUnpredictable(which)` is `impdef`: an implementation chooses the constraint for each kind
of unpredictable case. The set of constraints the architecture allows for a case is not part of its
declaration. It appears only as an assertion after each call, that the result is in a given set.

The slice has 46 such calls:
- `Unpredictable_WBOVERLAPLD` (24): load with writeback where the base is also the destination;
- `Unpredictable_WBOVERLAPST` (12): store with writeback where the base is also the source;
- `Unpredictable_LDPOVERLAP` (6): load pair with equal destinations;
- `Unpredictable_DEVPAGE2` (2).

**Consequence.** An implementation choice outside the asserted set makes the spec fail. The
differential test showed this: answering with the type's base value failed the assertion in the
load-pair classes.

**Handling.** The theorems quantify over every answer, and constrain one case only:
`Inv.devpage2` (`Devpage2OK`) requires the `Unpredictable_DEVPAGE2` answer to lie in the set its
call sites assert. The writeback-overlap and load-pair-overlap cases need no such clause: Kraken
gives those shapes one meaning, so a sound semantics would have to allow every listed outcome, and
the shapes are instead listed in `Instr.excluded` (`Instr.unpredictable`; `RATCHET.md`,
"CONSTRAINED UNPREDICTABLE"). `unpredictable_justified` proves the exclusion necessary: with the
answer set to the Undefined Instruction exception, which the assertions allow, the spec raises it
where Kraken completes. Kraken's parser rejects these shapes when the registers are concrete, but
its AST expresses them (Kraken issue #396).

## 9. Mutual recursion (note)

Eight functions about exception levels call each other, with different arguments:
- `EL2Enabled`, `IsSecureEL2Enabled`, `ELIsInHost`;
- `ELUsingAArch32`, `ELStateUsingAArch32`, `ELStateUsingAArch32K`;
- `EffectiveSCR_EL3_RW`, `EffectiveSCR_EL3_NS`.

The recursion presumably terminates for every architecturally valid configuration, but nothing in the
spec says so.

**Handling.** The spec bounds one member: `ELUsingAArch32` carries a `recurselimit` (Arm's is too
small, and we replace it: finding 22). The translator honours it as `aslref` does: it counts the
live activations of `ELUsingAArch32` (`ELUsingAArch32_rec room`, a model failure with no room
left), and the other members, which it checks call each other without a cycle, take that
function as a parameter (`X_with lim`), so Lean accepts the group by structural recursion on the
room, with no other bound. A recursive group without exactly one positive literal limit that
every cycle passes through stops the lowering (`TRUST.md`, "Recursion"). `Proofs/RecLimit.lean`
proves that the limit is never reached.

## 10. Decode tables and UNDEFINED encodings (note)

A prototype decoder over `encodingindex.xml` decoded 20,000 random words. Each word reached exactly
one leaf of the decode tree, and each allocated word matched exactly one encoding row. So the tables
are unambiguous on that sample.

GNU objdump rejected 717 words that the table allocates. Example: 32-bit forms of shifted-register
data processing with a shift amount of 32 or more. The spec makes these UNDEFINED in each
instruction's decode pseudocode, not in the table. So decoding in KrakenASL is the table followed by
the class's decode pseudocode, and `decode_covered` must cover both.

## 11. GNU objdump decodes words the table leaves unallocated (tool)

| Word | objdump (binutils as installed) | Decode table |
|---|---|---|
| `0xd520bf34` | `mrs x20, s0_0_c11_c15_1` | unallocated (`control`) |
| `0xd5247285` | `mrs x5, s0_4_c7_c2_4` | unallocated (`control`) |
| `0x19461961` | `ldiapp w1, w6, [x11]` | unallocated row of `ldiappstilp` |
| `0x195119b7` | `ldiapp w23, w17, [x13]` | unallocated row of `ldiappstilp` |

The `mrs` words have `op0 = 0`, which the architecture does not allocate to system-register moves.
None of these instructions is Kraken's. These are candidates for a binutils report, not confirmed.

## 12. herdtools7 pipeline and the 2026-12 release (tool)

- herdtools7's `download.manifest` pins the 2026-06 release.
- Its Makefile expects `Features.json` in a subdirectory; the 2026-12 tarball has it at the top
  level.
- `bundler.py` treats a missing output path as a directory to create, so the output file must
  exist first.
- Its `type-checking-implementations.asl` declares `ImpDefMemoryAttributes`, which the 2026-12
  release now declares itself, so herdtools7's own `make type-check` fails on this release.

All are handled in `translate/prepare.py`. We do not use herdtools7's hand-written files.

## 13. asllib's printer output does not parse back (tool)

`PP.pp_t` prints a bitvector type with fields and a desugared accessor in a form `aslref`'s parser
rejects. So the slicer copies each kept declaration's source text instead of printing the AST.

## 14. `aslref` behaviour that shapes the tests (note)

- **Fixed `ARBITRARY` choices:** `aslref` picks zero for a bitvector, the lowest value for a
  constrained integer, the first label for an enumeration and FALSE for a boolean, the same on every
  run. The differential test makes the Lean side take the same choices, so other values are not
  exercised by the test. The theorems cover all of them.
- **Strictness differs by version:** the installed `aslref` 7.58 accepts programs that the pinned
  1.0-EAC3 rejects (`println` of several values).
- **Syntax details:** identifiers starting with `__` are reserved; the qualifier order is `readonly
  implementation func`; `+` and `-` must be parenthesised when mixed.

## 15. Mask patterns were lowered with their quotes (ours; fixed)

asllib's `Bitvector.mask_to_canonical_string` prints a mask as an ASL literal, quoted (`'000000x'`).
The lowering passed that string to `Asl.Bits.matchMask`, which compares lengths first, so every mask
pattern (`case ... of when '0x' =>`, `x IN {'01x'}`) was false. The slice has eight, one in
`DecodeBitMasks` (the logical-immediate decode), where the spec marks an encoding UNDEFINED.

The differential test found it on 1 of 675 tests (an `ANDS` immediate with `immN:NOT(imms)` of the
form `000000x`): `aslref` raised UNDEFINED; the translation missed the pattern and reached an
assertion, a model failure. A model failure falsifies `Outcome.All`, so no theorem could rely on
the wrong path; the ADD proof does not reach a mask pattern. Earlier runs used a seed that never
produced such an input.

Fix: the lowering strips the quotes, and stops on a mask with any digit other than `0`, `1`, `x`.
After the fix, seeds 1 to 4 (8775 tests, with and without `--step`) agree.

## 16. Constant branch targets without a label: an address to Kraken, an offset to assemblers (kraken; open)

Found by `translate/check-encodings.py`, which prints random instructions with Kraken's printer,
assembles the text with GNU as and clang, and compares the words with the encoder's.

Kraken's `ConstExpr.evalBranchTarget` reads a branch target in two ways: a literal (`.int64 n`) is
an offset from the instruction, and anything else is an address (`interp!`). `ADR` and `ADRP` use
it too. GNU as and clang instead read *every* constant expression that names no symbol as an offset:
`b 8`, `b #8` and `b (4 + 4)` all branch 8 bytes forward, and `adr x0, (4 + 4)` gives the address 8
bytes ahead. So for a target such as `.add (.int64 4) (.int64 4)`:

| | Meaning |
|---|---|
| Kraken (`evalBranchTarget`) | the address 8 |
| Kraken's printer | `b (4 + 4)` |
| GNU as, clang on that text | the instruction's address plus 8 |

Two more shapes, assembled with `aarch64-linux-gnu-as` and `clang --target=aarch64-linux-gnu` and
read back with `objdump -dr`:

| Text | Kraken | GNU as | clang |
|---|---|---|---|
| `b (M - L0)`, `M` 4 bytes after `L0`, both before the branch | the address 4 | the instruction plus 4 | a relocation to the absolute address 4 |
| the same with `M` after the branch | the address `M - L0` | a relocation to that absolute address | the same |
| `adr x0, (M - L0)` | the address `M - L0` | as for `b` | rejected |
| `b (. + 8)`, `adr x0, (. + 8)` | the instruction plus 12 | the instruction plus 8 | the instruction plus 8 |

So a difference of labels means an offset or an address to GNU as depending on where the labels are
defined, and GNU ld links a branch relocation to an absolute address as a `nop` (seen linking at
address 0 and at 0x1000).

A target with a single label in it (`L`, `(L + 8)`) is an address to both, and a plain literal is
an offset to both; the test finds no other disagreement (about 3,750 comparisons a seed, every class
the encoder emits). The same holds of `ConstExpr.after_current_instruction`, which Kraken evaluates
to the address *after* the instruction and prints as `.`, the assembler's name for the address *of*
the instruction: `b .` is a branch to itself to an assembler and to the next instruction to Kraken.

Reach: Kraken's parser produces only literals, labels and `:pg_hi21:`/`:lo12:` of a label
(`Kraken/AArch64/Parser/Elab.lean`), so a program that comes from text is not affected. A program
built as a Lean term can contain the other forms, be verified with Kraken's reading, and then be
printed and assembled into code that branches elsewhere.

KrakenASL's encoder follows Kraken (`branchOffset`: a literal is an offset, anything else an
address), so the proofs hold of these instructions with Kraken's reading, and the encoder's word for
them is not the word an assembler gives for Kraken's printed text. The statement therefore excludes
every branch, `ADR` and `ADRP` whose target is not a form the parser produces (`Instr.excluded`,
`ConstExpr.parserForm`: a literal, a label, and for `ADRP` `:pg_hi21:` of a label); `(L + 8)` agrees
with assemblers but is excluded too, as the parser never builds it. `check-encodings.py` checks the
parser's forms and assembles the excluded shapes apart, reporting by shape which assembler agrees
(it does not fail on them). Kraken issue: to be filed. Options for Kraken: have `evalBranchTarget` treat
every label-free expression as an offset, as assemblers do; or print such targets in a form
assemblers read as an address; or reject them (well-formedness). Still open; until Kraken
changes, the encoder's scope is unchanged and the shapes stay excluded.

## 17. herdtools7's bundler writes in thread completion order (tool)

`bundler.py --make-funs` submits one job per instruction XML file to a thread pool and writes the
results as they complete, so two runs give the same declarations in different orders (and
`--make-regs` does the same with more than one job). The order reaches the generated Lean through
the names the lowering gives temporaries. `prepare.py` runs the bundler with one job and sorts the
instruction chunks; two runs are then byte-identical.

## 18. Top-byte-ignore: Kraken keeps a branch target's tag, and faults on tagged data pointers (kraken; open)

Found by reading, while removing the assumption that top-byte-ignore is off.

Linux turns top-byte-ignore on for EL0 (`TCR_EL1.TBI0`, `arch/arm64/mm/proc.S:539`) and leaves
`TBID0` clear, so the processor ignores the top byte of instruction and data addresses alike.
Kraken does not model it:

- **Branches: unsound.** The spec's `AArch64_BranchAddr` continues a branch at the target with its
  top byte replaced by the sign extension of bit 55. Kraken's `BR`, `BLR` and `RET` set the PC to
  the register's full value (`Kraken/AArch64/Semantics.lean`). For `br x0` with
  `x0 = 0x5A00_0000_0040_1000` the processor continues at `0x0000_0000_0040_1000`, while Kraken's PC
  is `0x5A00_0000_0040_1000`; what Kraken then proves about the PC, about the return address `BL`
  saves in `x30`, or about what `ADR` computes, is false. A direct branch across bit 55 is the same,
  but no Linux user address is that high.
- **Data: imprecise.** Kraken's memory is keyed by the full address, so a load or store through a
  tagged pointer (HWASan, MTE heap tags) is outside `dmem` and faults in Kraken, where the
  processor succeeds.

The statement claims nothing for an execution whose next PC is not `Low` (below 2^55), in
soundness and in completeness (GAP-2); unlike x86-64, where the spec faults at a non-canonical
branch, Arm's spec carries on, so completeness needs the condition too. For data, `Rel` requires
every byte of `dmem` to be at a `Low` address (`Rel.memLow`), so Kraken never holds a tagged alias
as a distinct byte, and the memory replacement makes an access through an address that is not
`Low` a model failure (`KrakenAddrCheck`) instead of a fault the processor would not take: there
Kraken is imprecise and the theorems are silent. Kraken issue #301 is the x86-64 sibling. A fix in Kraken would compute a
branch's next PC from the target and the top-byte-ignore setting, and look memory up by the
untagged address. Kraken issue #399.

## 19. Kraken's AArch64 fuzzer cannot see these cases (kraken; open)

Found by reading Kraken's differential fuzzer (`Kraken/AArch64/Test/fuzz_aarch64.py`,
`Kraken/Fuzzer.lean`, `KrakenRunnerAArch64.lean`) after the writeback overlap (finding 8) and the
misaligned-SP fault (`StackOK`) had turned up here. The generator does produce the overlap shapes
(registers are drawn independently), but the pool drops every line GNU as warns about, and GNU as
warns on exactly these shapes; any survivor is then rejected by Kraken's parser. A sequence on
which Kraken faults (misaligned SP, unmapped address) is dropped as well, with no count of why, and
the fuzzer runs only under QEMU user mode, which does not check SP alignment. So neither case
reaches a comparison, and no run reports that it was dropped.

Even without the filters, the fuzzer could not judge them: it compares Kraken with one
implementation in one configuration (Linux's EL0 settings). Where the architecture allows several
outcomes, agreement with QEMU says nothing about the others, and agreement under Linux's settings
cannot show that a built-in choice (finding 20) is architectural. Suggested changes for Kraken: a
directed test that the semantics rejects the overlap shapes, counts of dropped candidates by
reason, and fault agreement tested on an AArch64 processor. Nothing in KrakenASL depends on this.
Kraken issue: to be filed (draft).

## 20. Processor configuration Kraken builds in without saying so (kraken; open)

Found by reading, while writing `Inv`. Kraken's AArch64 semantics fixes several choices the
architecture leaves to the OS's configuration, without stating them: misaligned data accesses
never fault (`SCTLR_ELx.A` clear; GAP-9), data is little-endian (`E0E` clear; GAP-11), MTE tag
mismatches never fault (`TCF0` zero; GAP-13), there is no shadow stack (GCS off; GAP-8), and
address arithmetic is unchecked (FEAT_CPA2 off; GAP-12). Linux's defaults meet all five, and the
theorems assume them as clauses of `Inv`; on a system configured otherwise Kraken is unsound.
Kraken also always faults on an access through a misaligned SP, where the processor faults only if
`SA0` is set: incomplete where it is clear, which completeness assumes away (`StackOK`). And Kraken
cannot represent read-only memory, so it proves that a store to a read-only page succeeds where the
processor faults; that is a gap of the theorems (GAP-13), not an assumption. Kraken issue: to be
filed. Hardware session 2 shows the alignment, endianness and SP-alignment choices on real
processors (finding 23).

## 21. Hardware session 1 (2026-12-20) (hw)

The checked-in hardware tests (`hwtests/`, `translate/hw-session.sh`) ran on a Steam Frame
(SteamOS, kernel 7.2.0; Cortex-A520, Cortex-A720 and Cortex-X4, one CPU each) and on an M3 MacBook
Air under Lima (Debian 13 guest, kernel 6.12; `MIDR_EL1` `0x610f0000` in the VM). Reports, machines
and how to judge again: `hwresults/`. Both reports pass.

- Random instructions (`main`): 1350 of 1350 agree with both Kraken and the spec on all four core
  types.
- Tagged data and branches (finding 18, #399): confirmed on every core. Loads and stores through
  a tagged base complete as for the untagged address while Kraken faults; `BR`, `BLR`, `RET` to a
  tagged address land at the untagged address, as the spec does with top-byte-ignore on, while
  Kraken's PC keeps the tag.
- Misaligned SP: SIGBUS in 108 of 108 tests on every core. Linux sets `SCTLR_EL1.SA0`: evidence for
  `StackOK` and for Kraken's fault (finding 20).
- Pairs straddling into an unmapped 64 KiB chunk: SIGSEGV in 72 of 72 at the first unmapped byte;
  no faulting `STP` wrote its mapped half, and no pre- or post-indexed form wrote back its base.
- The CONSTRAINED UNPREDICTABLE shapes of finding 8 (#396), per core:

| Shape | Cortex-A520 | Cortex-A720 | Cortex-X4 | Apple M3 | QEMU (earlier) |
|---|---|---|---|---|---|
| `LDP`/`LDPSW` equal destinations | SIGILL | SIGILL | SIGILL | SIGILL | Kraken's meaning |
| Load (and load pair) with writeback, base = a destination | SIGILL | Kraken's meaning | Kraken's meaning | SIGILL | differs from Kraken |
| Store (and store pair) with writeback, base = a source | SIGILL | Kraken's meaning | Kraken's meaning | SIGILL | Kraken's meaning |

So Kraken's single meaning is contradicted by real processors for `LDP` with equal destinations on
every core tested and for the writeback shapes on two of four: the behaviour of
`unpredictable_justified`'s witness (an Undefined Instruction exception) is what real cores do, and
excluding these shapes (`Instr.excluded`) is necessary, not merely cautious.

## 22. `recurselimit 1` on `ELUsingAArch32` is too small (spec)

Arm declares `ELUsingAArch32` with `recurselimit 1`, the only recursion limit in the slice.

**What the limit means.** Under `recurselimit N`, at most N activations of the function may be
live at once, the outermost included; only calls of that function count. `aslref` counts the
pending calls of a function and fails with a recursion-limit error on the call that would make
N + 1. The ASL reference's examples agree (its `factorial` example: 11 activations run under limit
11 and fail under 10), as do herdtools7's own tests. So `recurselimit 1` forbids any nested
activation.

**The spec nests it.** Within the group of finding 9:
- `ELUsingAArch32(el)` calls `ELStateUsingAArch32K`, which, with EL3 implemented, can call
  `EffectiveSCR_EL3_RW` and so `EffectiveSCR_EL3_NS`, which asks `ELUsingAArch32(EL3)` (when
  AArch32 EL1 is implemented and either AArch32 EL2 is not or Secure EL2 is enabled, and
  FEAT_Secure).
- For `el` EL0 or EL1, with EL2 and FEAT_VHE, it can call `ELIsInHost(EL0)`, which asks
  `ELUsingAArch32(EL2)`, which can in turn reach `ELUsingAArch32(EL3)` as above.

Each nested call asks about a strictly higher exception level, and the query about EL3 returns
before nesting when AArch64 is implemented, so at most 3 activations are live. An exhaustive
enumeration of the group (every feature combination `Features.json` allows, every value of the
register bits it reads, every entry point) finds the maximum 3. Depth 3 needs AArch32 at EL0, EL1
and EL2, FEAT_VHE, FEAT_SEL2, FEAT_Secure, AArch64 at every level, and `SCR_EL3.NS`, `RW` and
`EEL2` all 1; `Features.json` allows it, and we know of no core that has it. Depth 2 needs EL2
and FEAT_VHE, in either of two ways:
- AArch32 at EL1 (and so at EL0), with the kernel at EL1 (`HCR_EL2.{E2H,TGE}` not both 1: a
  guest, or a kernel booted at EL1). There `aslref` stops in every branch and every load and store
  at EL0, through `AddrTop`, `AlignmentEnforced` and the translation regime. `Features.json` allows
  this, but we know of no shipping core with it: the Arm-designed cores we know with AArch32 at
  EL1 (Cortex-A53, A57, A72) are Armv8.0, without VHE. The `depth2` configuration of
  `translate/difftest.py` is this case.
- AArch32 at EL0 only, which is how Cortex-A55, A75, A76 and Neoverse N1 combine AArch32 with
  VHE. There `ELUsingAArch32(EL1)` returns before nesting, so branches, loads and stores run, but
  every query of `ELUsingAArch32(EL0)` nests through `ELIsInHost(EL0)`: in `AArch64_TakeException`
  for an exception taken from EL0 to EL2 under a VHE host, and in `BranchRecordAllowed(EL0)` when
  FEAT_BRBE is implemented (which those cores are not). Run in `aslref` under Arm's limit: a
  direct call of `ELUsingAArch32(EL0)` and of `BranchRecordAllowed(EL0)` both stop, and pass
  without AArch32 at EL0. The `AArch64_TakeException` path is by reading.

So as published, the spec has a dynamic error on configurations `Features.json` allows, and on
some paths of shipping cores' configurations. `Inv` does not exclude them; the witness (AArch64
only) never nests.

**How it was found.** The differential test's wild configurations (random system registers and
features, `translate/README.md`): in about 1.3% of branch tests, `aslref` stopped with a
recursion-limit error where the Lean translation, which ignores the limit, ran. Those tests were
first counted apart; they are now ordinary disagreements, and there are none.

**Handling.** `translate/asl/replacements.asl` re-declares `ELUsingAArch32` with Arm's body and
`recurselimit 3` (trusted: `TRUST.md`). `aslref`, in `prepare.py`'s type-check and in the
differential test, runs the replacement. `translate/check-recurselimit.py`, run by `prepare.py`
and in CI, fails unless Arm's declaration still carries limit 1 (so that the replacement is
dropped when Arm corrects it) and no other `recurselimit` appears in the slice or in our ASL; it
also runs `aslref` on the depth-3 configuration with our limit lowered to 2 (a recursion-limit
error) and at 3 (runs). The translator honours `recurselimit` (finding 9), and
`Proofs/RecLimit.lean` proves that limit 3 is never reached: unrolled 3 times, the group does not
depend on what stands in for a call with no room left, so any limit of at least 3 gives the same
model. This replaces the enumeration above as the argument that 3 suffices; the `aslref` runs
show that 3 is needed. The differential test runs the depth-2 and depth-3 configurations on both
sides (`difftest.py --config`), and negative controls lower the limit on both sides and check that
both stop. Arm report: to be reported.

**A documentation defect (tool).** The ASL reference's formal rule for `check_recurse_limit`
(herdtools7, `asllib/doc/asl.spec`) increments the count of pending calls and then accepts only a
count below the limit: read literally, it allows N - 1 activations, so `recurselimit 1` would
reject even the first call, and the reference's own `factorial` examples would fail. `aslref` and
the examples agree with each other; only the formal rule is off by one. herdtools7 report: to be
reported.

## 23. Hardware session 2 and the kvm session (2026-12-23) (hw)

The tests of commit `42fe2286d` (137 classes) ran on three machines, and all three reports pass,
judged at that commit (reports, machines and how to judge again: `hwresults/`):
- the Steam Frame of finding 21 (SteamOS `BUILD_ID` 20261201.6121205, kernel 7.2.0; Cortex-A520,
  Cortex-A720, Cortex-X4, one CPU each): the user-mode tests and the `kvm` step
  (`hw-session.sh all`);
- the M3 MacBook Air under Lima (Debian 13, kernel 6.12.111): the user-mode tests;
- the same M3 under macOS 26.7.3 (25G342): the `kvm` step through Hypervisor.framework
  (`vmm-hvf`), once unpinned and once under background QoS (`taskpolicy -b`, meant for the
  efficiency cores; not verifiable, since the guest's `MIDR_EL1` is the same in both runs).

**User mode.** As in session 1 (finding 21), now with `NOP` and `DSB`:
- Random instructions (`main`): 1370 of 1370 agree with both Kraken and the spec on all four core
  types.
- Tagged data and branches (finding 18, #399): 12 + 12 as known, on every core.
- Misaligned SP: SIGBUS in 108 of 108 (`SA0` set).
- Straddling pairs: SIGSEGV in 72 of 72, at the first unmapped byte.
- The CONSTRAINED UNPREDICTABLE shapes (#396): the same as the table of finding 21. Cortex-A520
  and M3 give SIGILL for every shape; Cortex-A720 and Cortex-X4 give Kraken's meaning for the
  writeback overlap shapes; `LDP` with equal destinations is SIGILL on every core.

**The kvm step** (`translate/README.md`, "The `kvm` step"): EL0 in a minimal virtual machine,
under Linux's EL1 configuration (`kvmcal`) and under four configurations Linux never gives a
process, each outside one of Kraken's assumptions. The same results on each of the Frame's core
types and in both Mac runs:

| Kind | Configuration | Processor | Spec | Kraken |
|---|---|---|---|---|
| `kvmcal` | Linux's | 274 complete | HW == SPEC | agrees on 274 |
| `kvmalign` | `SCTLR_EL1.A` set | 49 alignment faults, 59 complete | HW == SPEC | 49 divergences outside `Inv.noAlignCheck`, expected; agrees on 59 |
| `kvmsa0` | `SCTLR_EL1.SA0` clear | 108 complete | HW == SPEC | 108 divergences outside `StackOK` (completeness only), expected |
| `kvme0e` (Frame) | `SCTLR_EL1.E0E` set (`BigEnd` 1) | 108 complete | HW == SPEC | 68 divergences outside `Inv.littleEndian`, expected; agrees on 40 |
| `kvme0e` (M3) | not implemented (`BigEnd`, `BigEndEL0` 0) | reads back as Linux's; 108 complete | HW == SPEC, judged as Linux's | agrees on 108 |
| `kvmtbi` | `TCR_EL1.TBI0` clear | 24 translation faults, 12 instruction-fetch faults | HW == SPEC | agrees on 36 |

What each configuration confirms:
- `kvmcal`: the guest reproduces Linux's configuration. On the Frame its 274 outcomes also equal
  the user-mode outcomes on the same core type. On the Mac it is checked against the spec only,
  because the M3's user-mode run is in the Lima VM, a separate tarball.
- `kvmalign`: the spec's alignment checking (`AlignmentEnforced`): with `A` set, each misaligned
  access takes an alignment fault, as predicted. Kraken completes those accesses, so it is unsound
  there: `Inv.noAlignCheck` (GAP-9) is needed, as finding 20 says.
- `kvmsa0`: the first hardware confirmation that with `SA0` clear a misaligned-SP access completes,
  as the spec predicts (QEMU's TCG does not check SP alignment, so it cannot show this). Kraken
  faults on all 108: the incompleteness `StackOK` assumes away, not unsoundness. With the SIGBUS of
  the user-mode tests (`SA0` set), both sides of Kraken's always-fault choice are now observed.
- `kvme0e`: on the Frame's cores, which implement mixed-endian data (`ID_AA64MMFR0_EL1.BigEnd`
  1), `E0E` set gives big-endian loads and stores, as the spec predicts, and Kraken's
  little-endian memory differs in 68 of 108 tests: `Inv.littleEndian` (GAP-11) is needed. The M3
  implements neither `BigEnd` nor `BigEndEL0`: the bit reads back as Linux's, the session reports
  it, and the tests are judged as Linux's.
- `kvmtbi`: with top-byte-ignore off, the spec's `AddrTop` is 63: tagged data addresses take
  translation faults (24), and tagged branches keep the tag in the PC, so the next instruction
  fetch faults (12). Kraken matches: its behaviour in #399 is that of a processor with `TBI0`
  clear. Under Linux's `TBI0` set (the user-mode `tagdata` and `tagbr`) it differs, which is why
  the theorems need `Low` and `MemLow` (GAP-2).

Each configuration that the processor implements changes outcomes from those under Linux's
(alignment faults, completions, byte order, translation and fetch faults): evidence that the
guest really applied it. The guest image is the same on both machines (sha256
`7d2aef1101c4d6fe...`), assembled by GNU `as` on the Frame and by Apple's clang on the Mac.
Nowhere does the processor disagree with the spec, so no errata override is needed
(`RATCHET.md`).

## 24. Unaligned Load-Acquire and Store-Release without FEAT_LSE2: the text faults, the pseudocode does not (spec)

Found while preparing for Kraken's planned acquire and release instructions (`LDAR`, `STLR`,
`LDAPR`, `LDAPUR`), which are not in scope yet, by running them in `aslref` on a slice widened for
the purpose.

**The text.** The Arm ARM (B2.8.2.1.3, p. B2-325; C3.2.11, pp. C3-401 to C3-402) says that on a
processor without FEAT_LSE2 a non-atomic Load-Acquire, Load-AcquirePC or Store-Release (other than
the pair forms) whose address is not aligned to the size of the access takes an Alignment fault,
whatever `SCTLR_ELx.A` is.

**The pseudocode.** `AArch64_CheckAlignmentFault`, which `Mem` asks, has a case for acquire and
release accesses only when FEAT_LSE2 is implemented (with `SCTLR_ELx.nAA` clear, an access that
crosses a 16-byte boundary faults). Without FEAT_LSE2 it reports no fault, `Mem` splits the access
into bytes, and the instruction completes. The only other alignment fault on the path is a
CONSTRAINED UNPREDICTABLE choice in translation, for memory that is not Normal Inner and Outer
Write-Back Shareable or with caches off, whose default is no fault.

**Evidence.**
- `aslref`, the four instructions at 8 bytes, EL0, `SCTLR_EL1.A` clear, granule 16: without
  FEAT_LSE2 every unaligned access completes, within one 16-byte quantity or across two. With
  FEAT_LSE2 the results agree with the text.
- QEMU 11.1.4 in user mode follows the text: on `cortex-a76` and `neoverse-n1` (FEAT_LRCPC, no
  FEAT_LSE2) every unaligned `LDAR`, `STLR` and `LDAPR` raises SIGBUS.
- Not tested on hardware: every core we have implements FEAT_LSE2.

**Consequence for Kraken.** A rule "fault unless the address is aligned to the access size" is what
the text requires without FEAT_LSE2, and is at least as strict as every configuration of the
2026-12 pseudocode, so it stays sound if Arm changes the pseudocode to match the text. A weaker
rule taken from today's pseudocode ("fault only across a 16-byte boundary") would become unsound
for processors without FEAT_LSE2.

**Our handling.** None is needed today: no class in scope is an acquire or release access. When
the first is added, completeness will assume alignment for it through `CompletePre`
(`CONTRIBUTING.md`), and `GAPS.md` GAP-10 must then name the memory type.

**Status:** Arm report: to be reported.

## 25. GNU as truncates a memory offset to 32 bits (tool)

Found by feeding the encoder check instructions drawn by Kraken's own fuzzer
(`translate/fuzz-feed.lean`), which draws offsets of any 64-bit value.

GNU as 2.47 takes the immediate offset of a load, store, pair or prefetch (unsigned, unscaled,
pre-index and post-index forms) modulo 2^32, as a signed 32-bit value, before it checks the range,
and gives no warning. So `ldur x0, [x1, #4294967296]` assembles as `ldur x0, [x1]`,
`ldp x0, x1, [x2, #4294967288]` as `ldp x0, x1, [x2, #-8]`, and even `ldr x0, [x1, #4294967295]`
(0xffffffff, so -1) as `ldur x0, [x1, #-1]`. Only an offset whose signed 32-bit value does not fit
is rejected as out of range: `#100000`, or `#2147483648` (-2^31). Other immediates (move-wide, add
and subtract, bitfield, test-bit, shift and extend amounts, branch and `ADR` targets) are not
truncated. clang 21 rejects these lines, but wraps at 64 bits: it accepts
`ldr x0, [x1, #18446744073709551608]` (2^64 - 8) as `ldur x0, [x1, #-8]`, as GNU as does.

**Reach.** Kraken's parser rejects such text too, so no program Kraken reads has it. An `Instr`
built directly as a Lean term can: Kraken's semantics then use the whole 64-bit offset, and the
encoder gives it no word, so the theorems say nothing about it (`Instr.isEncodable`).

**Our handling.** `check-encodings.py --source fuzz` reports these lines as their own category
("memory offset beyond 32 bits, truncated by GNU as") and does not fail on them. A line is in the
category only if the encoder gives no word, clang rejects it, and GNU as's word is the encoder's
word for the same instruction with the truncated offset; anything else the encoder does not
encode and an assembler accepts still fails. Four fixed lines exercise the category on every run.

**Status:** a report to GNU binutils is drafted, not filed.

## Kraken candidates found by reading

These are about Kraken's AArch64 semantics, not Arm's spec. Where one has since been settled, the
row says how.

| Candidate | Spec | Kraken |
|---|---|---|
| Load or store with writeback where base = transfer register | CONSTRAINED UNPREDICTABLE (finding 8) | Parser rejects; AST expresses it with one deterministic meaning. Settled: in `Instr.excluded`, proved necessary by `unpredictable_justified`; Kraken issue #396 |
| `ldp` with equal destinations | CONSTRAINED UNPREDICTABLE | Same |
| Branch to a register holding a tagged address | `AArch64_BranchAddr` rewrites the top bits when top-byte-ignore is on | PC := register. Confirmed by reading: finding 18; observed on hardware: finding 21; the theorems ask for a `Low` next PC (GAP-2) |
| Access through SP not 16-byte aligned | Faults only if `SCTLR_ELx.SA0` is set (EL0) | Always faults. Settled: completeness assumes `StackOK` |
| Unaligned data access | Faults if alignment is enforced (`SCTLR_ELx.A`) | Never faults. Settled: assumed off (`Inv.noAlignCheck`, GAP-9) |
| Load or store wider than a byte | Big-endian if `SCTLR_ELx.E0E` is set (EL0) | Always little-endian. Settled: assumed off (`Inv.littleEndian`, GAP-11) |
| Access whose encoding permits tag checking | MTE tag-check fault on a mismatch if `SCTLR_ELx.TCF0` selects it | Never faults. Settled: assumed off (`Inv.noTagCheck`, GAP-13) |
| `BL`, `BLR`, `RET` | With the Guarded Control Stack enabled at EL0, `BL` and `BLR` push the return address to it and `RET` checks it | No shadow stack. Settled: assumed off (`Inv.noGcs`, GAP-8) |
| Address computation that changes the top byte | Poisoned address with FEAT_CPA2 checks enabled (`SCTLR2_ELx.CPTA0`) | Base plus offset. Settled: assumed off (`Inv.noPointerCheck`, GAP-12) |
| Store to a read-only page | Permission fault | Succeeds: Kraken has no read-only memory. Not assumed away: a gap (GAP-13) |
| Kraken's syntax admits forms with no A64 encoding, and its semantics give them a meaning: `LDP`, `STP`, `LDPSW` with a register offset (`AddrOff.reg`); `PRFM` with writeback; an extended register of the wrong width (an `X` register in a 32-bit `ADD`/`SUB`, extended); `ADD`/`SUB` (shifted register) by `ROR`; an index register whose width does not match its extension, or whose shift is neither `#0` nor the access size's log2 | No such encoding (pairs take an immediate offset; prefetches have no writeback; `ROR` is reserved for add/subtract; the extension decides the index register's width, and `S` the shift) | Kraken's parser rejects each of them in concrete text (`elabPairMem`, `elabPrfmMem`, `getExtendType`, `elabShift` with `allowRor := false`, `getMemExtendType`, `getMemExtendAmount`); a program with an antiquoted operand, or one built as a Lean term, can contain them. GNU as and clang reject Kraken's printed text of the first two (`translate/check-encodings.py`, "ledger, no encoding"). Out of the theorems: the first two in the scope ledger (`Instr.knownGap`, `Scope.lean`), the others by `Instr.isEncodable`. A possible Kraken issue (types that admit only encodable forms); not filed |

The rows from the misaligned SP down are finding 20. Top-byte-ignore was first assumed off; it no
longer is (finding 18 and GAP-2).
