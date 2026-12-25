# What KrakenASL trusts

The theorems (`Statement.lean`, proved in `Proofs/`) are about Lean definitions.
This file lists the definitions a reader must trust to mean what they say, because they are written
by hand rather than translated from Arm's files.
Everything else is either generated from Arm's files or proved.

Format, so that a diff of this file shows what changed: one sentence per line, and lists rather
than tables (one item per definition or file, one sub-item per column).

## The trusted base

The trusted base of the headline is exactly the import closure of
`bugfinders/KrakenASLChallenge.lean`, the challenge `lake comparator` judges the proof against
(`bugfinders/KrakenASL/comparator.json`; `README.md`, "Checking the headline independently"); no
file under `Proofs/` is in it.
Its modules:

- `bugfinders/KrakenASLChallenge.lean`: the headline theorems, the ledger's two theorems and the
  dead-shape theorems `deadShape_not_encodable` and `encodable_of_not_deadShape`, stated with
  `sorry`;
- `bugfinders/KrakenASL/Scope.lean`: the ledger `Instr.knownGap`, everything the headline leaves out
  (below);
- `bugfinders/KrakenASL/Statement.lean`, `Features.lean`: the statement, and the features each
  class needs (below);
- `bugfinders/KrakenASL/Encode.lean`, `Encodable.lean`: the encoder and its scope (below);
- `bugfinders/KrakenASL/Step.lean`, `Asl/Env.lean`, `Asl/Runtime.lean`: the step glue, the spec's
  monad and memory, and ASL's values (below);
- `bugfinders/KrakenASL/Generated/Spec.lean`, `Generated/Encodings.lean`: the spec model, from the
  translator and Arm's files at the pinned release (below);
- Kraken: `Kraken.AArch64.OmniSemantics`, `Kraken.AArch64.Semantics`, `Kraken.AArch64.Syntax`,
  `Kraken.AArch64.Monotonicity`, `Kraken.AArch64.LabelSet`, `Kraken.OmniSemantics`, `Kraken.Mem`,
  `Kraken.Effects`, `Kraken.BitVec`, `Kraken.Layout`, `Kraken.ToBytes`, `Kraken.ForLean`,
  `Kraken.Attribute`: the semantics being validated, trusted as Kraken's own definition;
- Lean's `Init`, `Std` and `Lean` (the last only for metaprogramming).

`Coverage.lean` (the per-constructor table and its witnesses) and `Axioms.lean` are not in it: they
check the development, and define nothing the statement uses.

`comparator.json` names the theorems compared and the axioms allowed (Lean's three standard ones),
so it is trusted too.
Comparator checks that every constant the statements use is identical in the challenge and in the
proof's environment, so this list is what a reader has to read.

`Scope.lean` is trusted only for its stated reasons: which instructions it lists is proved
(`knownGap_eq`, `Proofs/Scope.lean`: the ledger is exactly the complement of `Instr.inScope`), so a
reader trusts that each reason (no encoding, by design) is true, not that the list is complete.
The "no encoding" reasons are checked against GNU as and clang (`translate/check-encodings.py`).

## Generated, trusted through the translator

- `Generated/Spec.lean`: Arm's ASL (the A64 instruction classes in `translate/roots.txt` and
  everything they reach), sliced and lowered to Lean by `translate/`.
  Checked by `aslref`'s type-checker before lowering, and against `aslref` by the differential test
  (`translate/difftest.py`, at depth `translate/difftest-deep.sh`, which also reports which of the
  slice's functions the test executes, with a triage of those it never does: `translate/README.md`).
  The translator (`translate/ocaml/lower.ml`) is trusted to preserve the meaning of what it lowers.
  An implementation-defined function with width parameters has no oracle; it must be cut (only
  `ConstrainUnpredictableBits` is), and the lowering fails if one is not.
  A recursive group is bounded by its `recurselimit`, as in `aslref` (below, "Recursion").
- `Generated/Encodings.lean`: each class's encodings and every A64 encoding (`Encoding.all`), read
  from Arm's instruction XML by `translate/encodings.py`.
  `Encoding` and `Encoding.matches` (a word has the fixed bits and is in no exclusion) are not read
  from the XML: they are fixed Lean text in `translate/encodings.py`, trusted as written.

## Hand-written, trusted

- `Asl/Runtime.lean`
  - **What:** ASL's values and operations, and `Bits.toReg`/`Bits.toBV` for typed registers (below)
  - **Why it is believed:** follows the ASL reference and `aslref`; differential test
- `Asl/Env.lean`
  - **What:** the spec's monad; Kraken's memory in place of the spec's
  - **Why it is believed:** differential test
- `translate/asl/replacements.asl`
  - **What:** ASL replacing what the slice leaves out (memory: `AArch64_MemSingle` on Kraken's flat
    byte map; exception entry, `AArch64_TakeException`; the MPAM label of an access; Arm's
    `ELUsingAArch32` with its recursion limit raised from 1 to 3, below); there is no fetch
    (`Step.lean`); the memory replacement keeps a stand-in for the spec's MTE tag check
    (`KrakenTagCheck`), which only adds a model failure, so it can only make the theorems claim
    less; it keeps the spec's assertion on a single-copy-atomic access (`KrakenSingleCheck`: with
    FEAT_LSE2 the access lies in one atomicity granule, without it the access is aligned to its
    size), which again only adds a model failure; it looks a byte up by its full 64-bit address,
    ignoring top-byte-ignore, which is faithful for addresses whose top 9 bits are zero (`Low`),
    the only ones in `dmem` by `Rel.memLow`; an access through any other address is a model
    failure (`KrakenAddrCheck`), which again can only make the theorems claim less (`GAPS.md`,
    GAP-2)
  - **Why it is believed:** reviewed; differential test
- `translate/asl/interface.asl`
  - **What:** what the release uses but does not declare (`ASL_FINDINGS.md`, findings 2 to 4):
    `IsFeatureImplemented` (an oracle), the decode markers `ReservedEncoding` and `See` (model
    failures), implementation parameters (`config`, fields of `C`), and the eight register-family
    types, each given one member register's layout
  - **Why it is believed:** `aslref`'s type-check; for the families, CI checks every field the slice
    and the replacements read or write through a family against each member register's own layout
    (`translate/famcheck.py`, pinned in `translate/famcheck-expected.txt`); the only differences,
    `E0E` and `SA0` absent from `SCTLR_EL3`, are read through `SCTLR_ELx`, which under `Inv` never
    selects `SCTLR_EL3` (`sctlr_elx_inv`, `Proofs/Family.lean`)
- `translate/extra-roots.txt`
  - **What:** spec functions the replacements call (slice roots that are not classes)
  - **Why it is believed:** a missing one fails `aslref`'s type-check
- `translate/cuts.txt`
  - **What:** functions cut from the slice (a model failure if reached)
  - **Why it is believed:** a cut reached on a path where Kraken runs makes soundness unprovable;
    a cut reached on a path where Kraken faults makes completeness's hypothesis false, so
    completeness is silent there (it claims less); each cut's comment gives its reason
- `Step.lean`
  - **What:** one instruction: check the word against its class, run, advance the PC
  - **Why it is believed:** short; reviewed
- `Encode.lean`, `Encodable.lean`
  - **What:** the encoder (`encode`, `Encode.lean`), its scope (`Instr.inScope`) and which constants
    fit (`Instr.isEncodable`, both in `Encodable.lean`): Kraken's instruction to Arm's class and
    32-bit word
  - **Why it is believed:** the proofs force each word to behave as Kraken says the instruction
    does; `decode_covered` and `decode_unique_of_ne_nop` check the word against every encoding in
    Arm's XML; `scope_encoded` ties `encode` to the scope; CI compares the words with GNU as and
    clang on Kraken's own printed text, for every class (`translate/check-encodings.py`, below)
- `Scope.lean`
  - **What:** the ledger of what is out of scope (`Instr.knownGap`, with `Literal.pooled`,
    `AddrOff.singleGap`, `AddrOrLit.loadGap`, `AddrOff.prfmWriteback`, `AddrOff.pairRegister`,
    `ExtOrImmReg.addSubGap`), each entry with its reason; the dead shapes in scope
    (`Instr.deadShape`, with `ConstExpr.deadLit`, `ExtOrImmReg.deadAddSub`, `AddrOff.dead`,
    `AddrOrLit.dead`) and `Instr.literalOnly` (with `ConstExpr.isLit`)
  - **Why it is believed:** which instructions it lists is proved (`scope_total`,
    `knownGap_not_inScope`), and that each dead shape has no encoding, and each live one with
    literal constants has one (`deadShape_not_encodable`, `encodable_of_not_deadShape`); its reasons
    are reviewed, and the "no encoding" ones checked against GNU as and clang
    (`translate/check-encodings.py`); no catch-all arm (`translate/check-scope.py`)
- `bugfinders/KrakenASLChallenge.lean`, `comparator.json`
  - **What:** the headline theorems (with `features_needed` and `completePre_needed`), the
    ledger's two theorems and the
    dead shapes' two with `sorry`, and which theorems `lake comparator` compares with which axioms
  - **Why it is believed:** reviewed; comparator rejects a proof whose statement or definitions
    differ
- `Statement.lean`
  - **What:** `Low`, `MemLow`, `Inv` (with `AddrTopOK`, `NoGcs`, `NoAlignCheck`, `LittleEndian`,
    `NoPointerCheck`, `NoTagCheckFaults`, `NoSpe`, `NoBrbe`, `ScaGranuleOK`, `Devpage2OK`,
    `HcxEl2`, `St.fixed`), `St.frame`, `bit`, `bits64`, `Rel`, `FeaturesOK`, `Kraken.run`,
    `Setting`,
    `SoundFor`, `SoundWrtASL`,
    `StackAlignChecked`, `StackOK`, `Instr.spBase`, `CompletePre`, `CompleteSetting`,
    `CompleteFor`, `CompleteWrtASL`,
    `MatchesASL`, `imprecise`, `Instr.excluded` (with `ConstExpr.parserForm`, `Instr.unpredictable`,
    `sameReg`, `sameZr`, `AddrExpr.wback`), `ScopeEncoded`, `DecodeCovered`,
    `DecodeUniqueExceptNop`, `Satisfiable`, `SatisfiableTBI`, `SatisfiableLinux`,
    `SatisfiableLinuxGuest` (with `Bit`, `linuxRequiredFeatures`), `UnpredictableJustified` (with
    `IsUndefined`), `FeaturesNeeded`, `CompletePreNeeded`
  - **Why it is believed:** the statement; reviewed
- `Features.lean`
  - **What:** `Cls.requires`: the features of the architecture each encoding class needs, which
    soundness assumes of the processor (`FeaturesOK`); empty, as no class in scope needs one
  - **Why it is believed:** `translate/check-features.py` compares it with the decode text of
    every class in scope; a class that needs a feature it does not list cannot be proved; a
    feature it lists that is not needed fails `features_needed`

**Memory and tagged addresses.** The memory replacement takes Kraken's `dmem` as the memory the
process can access, keyed by the full 64-bit address.
On Linux top-byte-ignore is on for EL0, so the processor ignores an address's top byte and an
address and its tagged alias are the same byte.
The replacement is faithful for Kraken's `dmem` only if `dmem` holds only untagged user-space
(`Low`, below 2^55) addresses, as a real process's memory map does (user addresses are below 2^52).
That condition is not trusted: it is a hypothesis of the theorems (`MemLow`, the field
`Rel.memLow`), which soundness re-establishes after the instruction.
Without it Kraken could hold a tagged alias of an address as a distinct byte and prove that a store
to one leaves the other unchanged, which is false on such a processor.
For an access through a tagged (or kernel) address the replacement does not claim the translation
fault Kraken takes, where the processor succeeds: `KrakenAddrCheck` makes it a model failure, so the
theorems are silent there (Kraken is imprecise), never wrong.
Branches need no trust either: the statement's `Low` condition covers them (`GAPS.md`, GAP-2).

**The recursion limit of `ELUsingAArch32`.** Arm declares it `recurselimit 1`, but the spec's own
code nests it up to 3 deep, and 2 deep on configurations `Features.json` allows (`ASL_FINDINGS.md`,
finding 22), so `aslref` fails there.
`translate/asl/replacements.asl` restates Arm's one-line body with limit 3.
Why 3 is believed: each nested call asks about a strictly higher exception level and the query about
EL3 returns before nesting, so no chain is longer; an exhaustive enumeration of the recursive group
over every configuration `Features.json` allows finds 3; and `translate/check-recurselimit.py` (CI)
shows `aslref` stopping on the depth-3 configuration at limit 2 and running at 3.
The same script fails if Arm's limit changes (the replacement should then be dropped) or if any
other `recurselimit` appears.

**Recursion.** The translator honours `recurselimit` as `aslref` does (finding 9).
In a recursive group (subprograms that call each other), exactly one member may carry a
`recurselimit`, a positive literal, and the group without that member must have no cycle; otherwise
the lowering stops.
So every cycle passes through the limited member, and its limit bounds the whole group.
That member, `ELUsingAArch32`, becomes `ELUsingAArch32_rec room`: `room` is how many more
activations may start, each activation takes one, and a call with none left is a model failure.
The other members become non-recursive `X_with lim`, which call `ELUsingAArch32` through `lim`; each
entry point `X` passes `ELUsingAArch32_rec 3`, since no activation is live when the group is entered
from outside.
Lean accepts this as structural recursion on `room`; there is no other bound.
- *Trusted:* the translator's handling of `recurselimit`, checked by the differential test,
  including fixed depth-2 and depth-3 configurations on both sides (`difftest.py --config`), and by
  negative controls (each of the lowering's four refusals; the limit lowered to 2, or 1, makes both
  sides stop at depth 3, or 2, and agree).
- *Not trusted:* our choice of 3.
  `Proofs/RecLimit.lean` proves that `ELUsingAArch32` unrolled 3 times, and every other member given
  it, does not depend on what stands in for a call with no room left: the limit is never reached,
  from any state, and any limit of at least 3 gives the same model (`unroll_indep`, `with_indep`,
  `ELUsingAArch32_rec_ge`; CI checks their axioms).
- *`aslref` evidence only:* that Arm's 1, and 2, are too small (they are reached on valid
  configurations).
  That is a defect of Arm's spec, not a question of our soundness.

**Step glue.** Arm's published ASL does not implement `ExecuteA64`.
`step` is that loop for one instruction: the class is the encoder's; the word is checked against the
class's encodings (a mismatch is a model failure, so the theorems prove the encoder's word belongs
to its class); the PC advances by 4 unless the instruction wrote it (`krakenBranched`, set by the
translator on every write of `_PC`); the differential test checks it against `aslref` with an
independent PC rule (`difftest.py --step`).
`decode_covered` (`Proofs/Decode.lean`) proves that every encoding in the XML matching a word the
encoder produces is of a class the encoder gives that instruction with that word, so whichever class
Arm's decode tables give the word, the theorems cover it.
For every instruction but `NOP` there is one such class (`decode_unique_of_ne_nop`, from the fixed
bits alone); `NOP`'s word is also the generic hint `HINT`'s, and the encoder gives both.

The class check and `decode_covered` match a word against an encoding with Arm's constraints on its
fields: `translate/encodings.py` reads each diagram cell such as `!= 11xxx` and each
`<decode_constraint>` of the encoding index into the encoding's exclusions (kept as data in
`Generated/Encodings.lean`, not folded into the fixed bits), and `Encoding.matches` requires the
word to be in none.
So the class check is stricter than the fixed bits: it rejects a word a constraint excludes.
The exclusions are trusted from the generator (`encodings.py` reading the XML); only one is relied
on by the proofs, the extended hints' (`HINTE`), which keeps `NOP`'s word out of that class.
Its evidence is Arm's own constraint in the encoding index, and both GNU objdump and llvm-objdump
decoding `0xd503201f` as `nop`.
For every other instruction `decode_unique_of_ne_nop` holds of the fixed bits alone.
`translate/check-constraints.py` audits the generator's reading (every constrained diagram box has
its `!=` cell, no encoding is in two index sections, pinned counts) and checks the exclusions
against both disassemblers: for each encoding where a disassembler recognises a word outside the
exclusion, no word sampled inside it disassembles as the excluded instruction (the encodings neither
disassembler recognises are listed, uncalibrated).

An instruction can also end early by throwing `EndOfInstructionException`.
Arm's ASL contains no handler for it: the shared pseudocode has no `try`/`catch`, and its top-level
execute function is an unimplemented stub.
`step` catches it only with reason `Retired`, and takes that as the instruction completing normally.
That is our reading, not Arm's code.
It rests on three things: the Arm ARM describes `NOP` as doing nothing except advance the PC by 4,
and `NOP` ends this way; the exception has two reasons, `Retired` and `Exception`, and `Exception`
is raised only after exception entry; and the wait-for-interrupt hints raise `Retired` on their path
with no further operation.
The handler runs in the state at the throw (ASL does not undo side effects), then the PC rule above
applies.
Every other exception, including reason `Exception`, stays a fault.
In the slice every `Retired` site is reached before any architectural write: the `NOP` class and the
`NOP` case of the generic hint `HINT` raise it in their execute sections, before touching the state,
and the CONSTRAINED UNPREDICTABLE cases of loads and stores resolved as a no-op raise it in decode
(all of them `Instr.unpredictable`, so outside the theorems).
The `--step` harness of the differential test mirrors the handler, so it is not independent evidence
for the reading.
A reviewer need not take the handler's scope on trust: `arm_run_noEoi` (`Proofs/Step.lean`) proves
that when no behaviour of a class throws the exception with reason `Retired`, `step` has exactly the
outcome of the step without the handler (`stepNoEoi`).
Every family's proof goes through it (or through `arm_bad_of`, for a fault, which
`Proofs/NoRetired.lean` shows is never this exception), except `NOP`'s.

**Typed registers.** ASL's bitvectors are `Asl.Bits`, a width and a value, so a state field of type
`Asl.Bits` can hold a value of any width, though `aslref`'s type-checker rules out every width but
the declared one.
The translator gives some fields their declared width in the type instead (`typed_reg` in
`translate/ocaml/lower.ml`): every register (a state global whose name starts with `_`) declared as
bits of a literal width `n` is a field of type `BitVec n`, except the four of `untyped_regs`, each
listed there with its reason; any other register that cannot be typed stops the lowering, and the
number typed is pinned (`typed_count`, 56), so a release or slice that changes the set fails CI.
`PMU_EVENT_BRB_FILTRATE` and `SPESamplePreviousBranchAddress`, literal-width scalars that are not
registers, are typed the same way (`typed_globals`).
Two runtime functions of `Asl/Runtime.lean` are trusted for this.
A read gives `⟨n, field⟩`; a write goes through `Asl.Bits.toReg n`, a model failure on a value of
another width (which the type-checker excludes, and which can only make the theorems claim less); an
initial value goes through `Asl.Bits.toBV n x h`, whose proof `h : x.w = n` the generated code
discharges by `decide`, so a width mismatch fails the build.

The state then has three kinds of field:

- **Typed** (56: 54 registers and the two globals above): their widths are in the type.
  The theorems quantify only over states where each has its declared width, which every state the
  spec can reach does.
- **Widths pinned by `Rel` and `Inv`:** `_PC`, `_SP_EL0`, the GPRs `_R` and the flags
  `PSTATE.N/Z/C/V` (`Rel`), and `PSTATE.EL/nRW/IL/SS` (`Inv`).
  The instructions in scope write the first four; keeping them `Asl.Bits` keeps `Rel` and the proofs
  about them unchanged.
- **Untyped, unconstrained:** `BTypeNext` (2 bits; the branches in scope write it, and typing it
  would put a width check in every branch proof), the other `PSTATE` fields, `_Z` (SVE, width
  `MAX_VL`), the array `SPESampleAddress`, and the oracle results of type `Asl.Bits`.
  (The remaining state globals, `BTypeCompatible`, `Branchtypetaken`, `InGuardedPage`, `DBGEN`,
  `SPIDEN`, `RLPIDEN`, `RTPIDEN`, `SPESampleAddressValid`, `SPESampleInFlight`, `SPESampleOpAttr`
  and `SPESamplePreviousBranchAddressValid`, are not bits.)

This is sound for the instructions in scope.
Typing excludes only states the spec cannot be in, so no real state is lost.
An untyped field may hold a value of a width the spec never gives it: the theorems then quantify
over more states than are real, and hold for every value of these fields, of any width, so the extra
states only add cases the proofs cover.
The witnesses of `Satisfiable`, `SatisfiableTBI`, `SatisfiableLinux` and `SatisfiableLinuxGuest`
give every field its declared width.

**Oracles.** The spec asks for each implementation-defined or CONSTRAINED UNPREDICTABLE choice
through a function, and the translator makes each such function a field of the state (`oracle_*`,
`Generated/Spec.lean`), which the spec reads and never writes.
So an oracle answers a given question the same way for every call within a step.
Those in `St.fixed` (`oracle_IsFeatureImplemented`, `oracle_ImpDefInt`,
`oracle_ConstrainUnpredictable`) also answer it the same way across steps.
In the architecture such a choice can differ from one instance to the next; that is not modelled.
The theorems hold for every value of these fields, so they cover every processor whose choices are
fixed, but not one that chooses differently for two accesses of one instruction.
The proofs in `Proofs/` name four oracles: `oracle_IsFeatureImplemented`,
`oracle_ConstrainUnpredictable`, `oracle_ImpDefInt` and `oracle_ImpDefBool`.

**Encoder.** The theorems are about the words `encode` gives.
A wrong word that still behaves as Kraken says the instruction does would pass every proof, so the
encoder is also compared with real assemblers: `translate/check-encodings.py` prints random in-scope
instructions with Kraken's printer (the dialect Kraken's parser reads), assembles the text with GNU
as and clang at the instruction's address, and requires the same word, for every class the encoder
emits.
Where the conventions it encodes are not obvious they are documented at their definitions:
`branchOffset` (a literal target is an offset, any other an address, as in Kraken's
`evalBranchTarget`), `adrpOffset`, `logImmFields` (a search for the fields of a logical immediate;
`bitmaskImm` is proved equal to the spec's `DecodeBitMasks`), `bfmEnc`, `extRegFits`,
`addSubShiftFits`, `shiftFits`, and for loads and stores `uoffFits`, `simm9Fits`, `memExtRegFits`,
`narrowShiftS` (a byte access's only shift, `#0`, is encoded with `S` set, as assemblers do),
`litEnc`, `prfopField` and `pairFits`.
Known differences from assemblers are in `RATCHET.md` (forms with no encoding) and
`ASL_FINDINGS.md`, finding 16 (targets not in a parser form, which `Instr.excluded` excludes).

**Statement.** Changes to `Statement.lean` change what is proved, and need review by a person.
