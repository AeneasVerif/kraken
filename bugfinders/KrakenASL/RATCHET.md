# The ratchet: completeness, exclusions, and disagreement with hardware

`KrakenASL` proves two things about each covered Kraken instruction `i` (definitions in
`Statement.lean`):

- `SoundWrtASL i`: whatever Kraken proves about `i` holds of every behaviour Arm's spec allows.
- `CompleteWrtASL i`: Kraken has no behaviour the spec lacks, and does not get stuck where the spec
  runs. With soundness, Kraken's semantics of `i` and the spec's are the same up to `Rel`.

The headline is

```lean
theorem kraken_matches_asl (i : Instr) (h : i.excluded = false) : MatchesASL i
def MatchesASL (i : Instr) : Prop := SoundWrtASL i ∧ (¬ Imprecise i → CompleteWrtASL i)
```

It says something only for instructions the encoder accepts (`Instr.inScope`, `Instr.isEncodable`
in `Encodable.lean`; `encode_ne_nil_iff` proves they describe the encoder exactly), and holds vacuously
for the others. `witness_ok` proves its hypotheses can always be met, and `witness_tbi_ok` that
they can be met with top-byte-ignore on, as on Linux.

## Four lists

The scope grows; the other three are meant to shrink.

| List | Meaning | Entry needs | Removing an entry |
| --- | --- | --- | --- |
| `Instr.inScope` (grows) | the encoder covers this shape | an encoder case and a proof | n/a: adding a shape makes the build fail until it is proved |
| `imprecise` | Kraken leaves undefined, or does not implement, something the spec defines; soundness only | a comment naming what, and the Kraken change that closes it | the build fails until the completeness proof exists |
| `Instr.excluded` | Kraken is unsound for it, or the encoder's word is not an assembler's for Kraken's text; no theorem | a `GAPS.md` entry, a Kraken issue, review by a person | the build fails until the proof exists |
| `Instr.knownGap` (`Scope.lean`) | outside `Instr.inScope`: no encoding (GNU as and clang reject Kraken's text), out by design (not one instruction), or a gap; no theorem | a line with its reason; a gap also a `GAPS.md` entry; a "no encoding" reason is checked against the assemblers (`translate/check-encodings.py`) | bring the shape into scope: an encoder case and a proof, and `knownGap_eq` fails until the line goes |

Because `kraken_matches_asl` is proved by cases on the constructor of every instruction in
`Instr.inScope`, widening the scope without a proof breaks the build. Narrowing it breaks
`knownGap_eq` (`Proofs/Scope.lean`: the ledger is exactly `!inScope`) until the shape is in the
ledger with its reason. A new Kraken constructor breaks the build at `Instr.knownGap`,
`Instr.deadShape` and `Instr.literalOnly` (`Scope.lean`) and at `opCoverage` (`Coverage.lean`) until
it is classified, and a new constructor of an operand type the scope looks inside breaks it at the
ledger's helpers (`Scope.lean`); none has a catch-all arm (`translate/check-scope.py`). So a shape
leaves the headline only by being listed in `excluded` or in `Instr.knownGap`, both visible in
review. The build does not see which constants `Instr.isEncodable` accepts: that is checked against
the assemblers (below, "Assembler forms with no encoding"), and the witnesses of `Coverage.lean`
show that no constructor is left with no encodable instruction.

## CONSTRAINED UNPREDICTABLE

Arm's spec leaves some behaviours to a set of allowed outcomes (`ConstrainUnpredictable`, an oracle
the theorems quantify over). Soundness must hold for every allowed outcome. Where Kraken picks one
outcome, it is unsound and the instruction goes in `excluded`. The writeback-overlap and
load-pair-overlap shapes are such instructions: they are in `inScope` and listed in `excluded`
through `Instr.unpredictable`, although Kraken's parser refuses them when the registers are
concrete (a program built as a Lean term, or with antiquoted registers, can contain them).

## Disagreement with hardware

Divergence between real processors and the spec is never a reason for an `imprecise` entry. It is
handled by an errata override in the spec model, recorded in `TRUST.md` with evidence from real
processors. QEMU is one implementation's reading of the architecture, not evidence about real
processors, so QEMU evidence alone never justifies an override: a disagreement seen only under
QEMU is investigated and recorded in `ASL_FINDINGS.md`, and the theorems and the lists of
exceptions do not change. The harness still exits 1 on any disagreement, so CI fails until it
has been looked at.

Hardware column, for every class in scope (`translate/hw-diff.py`, `translate/README.md`): under
QEMU, all 137 classes, seeds 1-3 x 800 tests (at least 5 per class), conditional branches both taken and
not, `ADRP` on and off its own page: no disagreement. On real processors (hardware session 1,
2026-12-20: Cortex-A520, Cortex-A720 and Cortex-X4 in a Steam Frame, and an Apple M3 under Lima;
`translate/hw-session.sh`, 10 tests per class; the session predates `NOP` and `DSB` in scope):
no disagreement (`hwresults/`, `ASL_FINDINGS.md` finding 21). Hardware session 2 (2026-12-23:
the same four core types, the M3 under Lima for user mode and under macOS for the `kvm` step;
all 137 classes, 10 tests per class): no disagreement, and in the `kvm` step the processor
matches the spec under every EL1 configuration it implements (`ASL_FINDINGS.md` finding 23).

## Negative controls

Each clause of `Inv` (the clause table in `Statement.lean`, "The environment, clause by clause")
and some trusted components have a negative control: an exact text change that weakens the
assumption, and the proof or check expected to fail without it. They are listed in
`translate/negative-controls.toml` and run by

```sh
lake build KrakenASL                                   # so the copies rebuild only what changes
python3 bugfinders/KrakenASL/translate/negative-controls.py       # --only REGEX, --keep, --list
```

which applies each control in a throwaway copy of the working tree, builds the module it names
(or runs its command), and reports one of: `assumption needed` (the expected file, and
declaration if one is given, fails); `NOT NEEDED` (everything builds); `control broken` (the text
to replace does not occur exactly once, or the build fails for another reason: a parse or name
error, or an error elsewhere). It also lists the clause rows that no control covers, and exits 1
if any control is broken or not needed. The controls run one at a time.

`--list` builds nothing. It lists the controls and the rows of the clause table, and exits 1 if a
control no longer applies: a text to replace that does not occur exactly once, or an expected file
or declaration that is missing. CI runs it, after translation, since some controls edit generated
files; CI does not run the controls themselves. The clause rows it knows are those of the `Inv`
table only: `Rel`, `Low`, `FeaturesOK` and `CompletePre` have no row there.

A control shows that an assumption is needed by OUR proof, not that Kraken is wrong without it:
a weaker statement may still be true, with a different proof.

The features an encoding's class needs (`Cls.requires`, `Features.lean`, assumed by soundness
through `FeaturesOK`) have no control yet: no class in scope needs a feature, so there is nothing
to remove.
The first entry brings one: the class proved with its entry, and the proof failing without it.
`features_needed` already requires, for each entry, a proof that soundness fails without the
feature.

## Current state

`inScope` (137 instruction classes, 138 with the generic hint `HINT` under which `NOP`'s word is
also proved: `encoderClasses_count`; every operand form listed is proved sound and complete):

| Family | Kraken operations | Notes |
|---|---|---|
| Add/subtract, immediate | `ADD_e`, `ADDS_e`, `SUB_e`, `SUBS_e` with `.imm` | `#0`-`#4095`, optional `LSL #12`; `CMN`/`CMP` |
| Add/subtract, extended register | `ADD_e`, `ADDS_e`, `SUB_e`, `SUBS_e` with `.ext` | every extension, shift `#0`-`#4`; `SP` where the types allow |
| Add/subtract, shifted register | `ADD_s`, `ADDS_s`, `SUB_s`, `SUBS_s` | `LSL`/`LSR`/`ASR` below the width; `CMP`, `CMN`, `NEG`, `NEGS` |
| Add/subtract with carry | `ADC`, `ADCS`, `SBC`, `SBCS` | `NGC`, `NGCS` |
| Conditional compare | `CCMP_reg`, `CCMP_imm`, `CCMN_reg`, `CCMN_imm` | immediate 0-31, `nzcv` 0-15 |
| Conditional select | `CSEL`, `CSINC`, `CSINV`, `CSNEG` | `CSET`, `CSETM`, `CINC`, `CINV`, `CNEG` |
| Logical, immediate | `AND_i`, `ORR_i`, `EOR_i`, `ANDS_i` | every logical immediate; `MOV` (bitmask), `TST` |
| Logical, shifted register | `AND_s`, `BIC_s`, `ORR_s`, `ORN_s`, `EOR_s`, `EON_s`, `ANDS_s`, `BICS_s` | all four shift types; `MOV`, `MVN`, `TST` |
| Move wide | `MOVZ`, `MOVN`, `MOVK` | every shift |
| Bitfield and extract | `SBFM`, `BFM`, `UBFM`, `EXTR` | `ASR`/`LSL`/`LSR`/`ROR` immediate, `SXT*`/`UXT*`, `SBFX`, `BFI`, `BFXIL`, `UBFX`, ... |
| Shifts by register | `LSLV`, `LSRV`, `ASRV`, `RORV` | amount modulo the width |
| Bit and byte operations | `CLZ`, `CLS`, `RBIT`, `REV16`, `REV32`, `REV` | `REV32` is 64-bit only in Kraken |
| Multiply and divide | `MADD`, `MSUB`, `SMULH`, `UMULH`, `SMADDL`, `SMSUBL`, `UMADDL`, `UMSUBL`, `UDIV`, `SDIV` | `MUL`, `MNEG`, `SMULL`, `UMULL`, ...; division by zero gives 0 |
| PC-relative | `ADR`, `ADRP` | |
| Branches | `B`, `BL`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `BR`, `BLR`, `RET` | |
| Load and store, unsigned offset | `LDR`, `STR` with `.imm` and no writeback | offsets `0` to `4095 * size`, multiples of the size; `SP` as base (aligned SP, else a fault in both) |
| Load and store, pre- and post-indexed | `LDR`, `STR` with `.imm` and writeback (`.Pre`, `.Post`) | offsets `-256` to `255`; `SP` as base; a transfer register that is also the base is excluded (below) |
| Load and store, unscaled | `LDUR`, `STUR`, `LDURB`, `STURB`, `LDURH`, `STURH`, `LDURSB`, `LDURSH`, `LDURSW` | byte offsets `-256` to `255`; `SP` as base (aligned SP, else a fault in both) |
| Load and store, register offset | `LDR`, `STR` with `.reg` | `UXTW`, `SXTW` (`W` index), `LSL`/`UXTX`, `SXTX` (`X` index); shift `#0` or the access size's log2; `SP` as base |
| Load and store, byte/halfword/signed, immediate | `LDRB`, `STRB`, `LDRH`, `STRH`, `LDRSB`, `LDRSH`, `LDRSW` with `.imm` | unsigned offset (`0` to `4095 * size`, multiples of the size), pre- and post-index (`-256` to `255`); `SP` as base; a writeback transfer register that is also the base is excluded (below) |
| Load and store, byte/halfword/signed, register offset | `LDRB`, `STRB`, `LDRH`, `STRH`, `LDRSB`, `LDRSH`, `LDRSW` with `.reg` | as `LDR`/`STR` (register offset), shift `#0` or the access size's log2; a byte access has only `#0`, which Kraken always prints, and assemblers then set `S` (the spec ignores it) |
| Prefetch | `PRFM` with `.imm` (no writeback) and `.reg`, every operation | offsets `0` to `32760`, multiples of 8; index as `LDR` (register offset, 8 bytes); a hint: the spec's `Prefetch` has no effect, reads no memory and checks no alignment, and Kraken goes on to the next instruction |
| Load, literal | `LDR`, `LDRSW` from a label (`Literal.addr`) | a label a multiple of 4 from the instruction, within `±1 MiB`; Kraken and the spec load from the label's address |
| Load and store pair | `LDP`, `STP`, `LDPSW` with `.imm`, signed offset, pre- and post-indexed | offsets `-64 * size` to `63 * size`, multiples of the size; `SP` as base; a writeback base that is also a transfer register, and a load pair with equal destinations, are excluded (below) |
| Barriers and hints | `DMB` and `DSB` (every option), `ISB`, `NOP` | no-ops in Kraken pending its memory model (Kraken issue #353), sound for one instruction run by a single agent (GAP-14); the spec's barriers have no effect, and `ISB`'s branch record is off at EL0 (`Inv.noBrbe`); `DSB`'s `CRm` is never 0000 or 0100 (`SSBB`, `PSSBB`), and its nXS qualifier (FEAT_XS) reads `HCRX_EL2` after asking whether EL2 uses AArch32, which needs EL2 implemented when FEAT_HCX is (`Inv.hcxEl2`, a rule of Arm's feature model); `NOP` ends by an end of the instruction with reason `Retired`, which `step` takes as completion (`TRUST.md`), and its word is proved under both classes Arm's XML matches to it, `NOP` and the generic hint `HINT` (`DecodeCovered`) |

Both register widths throughout, where Kraken has them. `imprecise`: empty. `excluded`: branch and
address targets not in `ConstExpr.parserForm` (below), and the loads and stores the spec leaves
CONSTRAINED UNPREDICTABLE (`Instr.unpredictable`: a writeback whose base, not SP, is also a transfer
register, and a load pair with two equal destinations; Kraken issue #396). For each of these that
the encoder encodes,
`unpredictable_justified` proves Kraken unsound (it completes where an allowed choice makes the spec
raise Undefined Instruction), so the exclusion is no wider than it must be (`GAPS.md`).
Out of scope, with their reasons in the ledger `Instr.knownGap` (`Scope.lean`): `PRFM` with
writeback (Kraken's parser rejects it, and the spec has no such form), and `LDP`, `STP` and `LDPSW`
with a register offset (A64 has no such form; Kraken's parser never builds it). Not in Kraken's
syntax at all: `PRFM` from a label and `PRFUM` (Kraken has no such operation). Kraken's
`ldr x, =imm` (`Literal.pool`, which `LDRSW` takes too) is not one instruction (the assembler places
the constant in a pool) and stays out of scope, for `LDR` and `LDRSW` alike.

### Assembler forms with no encoding

`Instr.deadShape` (`Scope.lean`, "Dead shapes") lists the shapes in scope that have no encoding at
any placement, with a reason each: `deadShape_not_encodable` proves that each has none, and
`encodable_of_not_deadShape` that every other shape in scope whose constants are literals has one.
A constant that mentions a label or `.` is never called dead (`l - l + 4096` is 4096 under every
labelling, but `deadShape` does not evaluate it), so for those the assemblers are the check.

The headline holds vacuously for these; they are about coverage, not soundness. An add/subtract
immediate of 4096 or more without an explicit `LSL #12`, or a negative one, which GNU as and clang
rewrite (to the shifted form, or to the opposite operation); move-wide, `ADR` and `ADRP` operands
that are defined absolute symbols rather than literals are accepted by GNU as but encoded here by
value, as for every other constant. An `LDR`/`STR` (or byte/halfword/signed) offset that is
negative, not a multiple of the access size, or too large for the scaled field has no
unsigned-offset encoding; assemblers encode it as `LDUR`/`STUR` when it fits 9 signed bits (Kraken's
parser makes it `LDUR`/`STUR` itself, which is in scope). An unscaled offset outside `-256` to `255`
has no encoding. Kraken's extended-register operand carries its register's width, which the spec
does not read; the encoder accepts the widths GNU as accepts (`extRegFits`: `W` at 32 bits, either
at 64 bits), so `add x0, x1, x2, uxtb` and `add x0, x1, w2, uxtx` are encoded, confirmed by GNU as
alone (clang rejects them). A branch target that is not a multiple of 4 from the instruction, or out
of the field's reach, has no encoding either; GNU ld accepts both (it drops the low bits, or routes
a far `B`/`BL` through a veneer). Kraken's syntax also admits shapes no assembler accepts in its
printed text, which `Instr.isEncodable` rejects whatever the constants: an `X` register extended in
a 32-bit add/subtract, an add/subtract (shifted register) by `ROR`, and an index register whose
width does not match its extension or whose shift is neither `#0` nor the access size's log2
(Kraken's parser rejects all three; `ASL_FINDINGS.md`, "Kraken candidates found by reading"); so do
operands Kraken holds as numbers outside their fields (a shift amount, a `TBZ` bit, a `CCMP`
immediate or flags, a bitfield position). `translate/check-encodings.py` reports the unencoded
instructions an assembler accepts by category, computed from the instruction (`unencodedWhy`), and
fails on one outside the categories above (unsigned offsets the assembler makes unscaled, misaligned
or far targets, add/subtract immediates it rewrites).

A branch, `ADR` or `ADRP` target that is not a form Kraken's parser produces (a literal, a label,
and for `ADRP` `:pg_hi21:` of a label: `ConstExpr.parserForm`) is encoded with Kraken's reading, an
address, where assemblers read label-free expressions, differences of labels and `.` otherwise
(`ASL_FINDINGS.md`, finding 16). Such instructions are in `excluded`; `check-encodings.py` reports
what assemblers make of them, by shape.
