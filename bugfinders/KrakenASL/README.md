# KrakenASL

Kraken gives each AArch64 instruction a meaning in Lean (`Kraken/AArch64/Semantics.lean`). Arm
publishes the architecture's meaning as machine-readable pseudocode (ASL). KrakenASL translates
Arm's ASL to Lean and proves, instruction by instruction, that the two agree.

Arm's text is not in this repository: `translate/prepare.py` downloads the pinned release and
generates `Generated/`, which the proofs are checked against.

> [!IMPORTANT]
> **A bug finder, and an exception to Kraken's usual rigor**
> ([`bugfinders/README.md`](../README.md)). Almost all of KrakenASL was written by an AI assistant
> and has not been reviewed line by line by a person. Nothing in Kraken depends on it, and it is
> not a precedent for unreviewed code elsewhere in Kraken. Its purpose is to find disagreements
> between Kraken's semantics, Arm's spec and hardware; its findings are listed in
> `ASL_FINDINGS.md`. It runs nightly in CI (`.github/workflows/kraken_asl.yml`), not on every
> push; a failing nightly run opens an issue labelled `kraken-asl-nightly`.
>
> What that means for trusting it: Lean's kernel checks every proof of the theorems stated in
> `Statement.lean`, and CI checks that they depend on Lean's standard axioms only (no `sorry`,
> `native_decide` or new axiom), so the proofs need no review. What they prove is only as good as
> the parts that are trusted and machine-written (`TRUST.md`): the statement (`Statement.lean`),
> the encoder (`Encode.lean`), the environment and the step glue (`Asl/Env.lean`, `Step.lean`),
> the translator (`translate/ocaml/lower.ml`, `Asl/Runtime.lean`, and the replacement and
> interface ASL in `translate/asl/`), and the scope (`Instr.inScope`; the theorems say nothing
> outside it). A passing run means "no disagreement found" for the instructions in scope, not that
> Kraken's AArch64 semantics are correct.

## What is proved

For every instruction in scope, and every machine-code encoding of it:

- **Soundness** (`kraken_sound`): whatever Kraken lets you prove about one execution of the
  instruction is true of every behaviour Arm's spec allows, on every processor the spec describes,
  in a user process. "The spec" here has memory replaced by Kraken's flat byte map, and has no
  instruction fetch: some limits (for example, Kraken proves that a store to a read-only page
  succeeds) are not assumptions of the theorems but gaps, listed in "What is and is not claimed"
  in [`Statement.lean`](Statement.lean) and in [`GAPS.md`](GAPS.md).
- **Completeness** (`kraken_complete`): where the spec determines the outcome, so does Kraken,
  provided the stack is 16-byte aligned or the OS checks that it is (`StackOK`).

Both assume the OS does not make misaligned data accesses fault (Linux's choice). The
"Alignment" section of [`Statement.lean`](Statement.lean) explains both assumptions. The other
assumptions about the environment (little-endian data, no checked pointer arithmetic, two
implementation choices the spec constrains only by an assertion, ...) are tabulated in
"The environment, clause by clause" there.

In scope are 137 instruction classes (138 with `HINT`, below; `encoderClasses_count`): the integer
data-processing instructions, the branches, and
the single-register loads and stores with an immediate offset (all widths and the unscaled forms),
the same loads and stores with a register offset, `LDR`/`LDRSW` from a label, `PRFM`, the
general-register pairs (`LDP`, `STP`, `LDPSW`), the barriers `DMB`, `DSB` and `ISB`, and `NOP` (whose
word is also proved under the generic hint class `HINT`, which Arm's XML also matches to it).
[`RATCHET.md`](RATCHET.md) has the table. No instruction is
listed as imprecise. Excluded are branches and `ADR`/`ADRP` whose target is in a form Kraken's
parser never produces, which assemblers read differently (finding 16), and the loads and stores
the spec leaves CONSTRAINED UNPREDICTABLE (`Instr.unpredictable`, proved to make Kraken unsound by
`unpredictable_justified`).

## Assumptions at a glance

Every condition the theorems place on the processor, the OS and Kraken's state, in brief. The
table "The environment, clause by clause" in [`Statement.lean`](Statement.lean) and
[`GAPS.md`](GAPS.md) give the details, and the evidence that Linux meets them.

- **A user process in AArch64 state** (`Inv`: `el0`, `aarch64`, `aa64`, `addrTop`; GAP-4, GAP-2),
  not in an illegal state and not single-stepped (`legal`, `noStep`; GAP-6).
- **OS configuration** (`Inv`): no data-alignment faults (`noAlignCheck`, GAP-9), little-endian
  data (`littleEndian`, GAP-11), no shadow stack (`noGcs`, GAP-8), no checked pointer arithmetic
  (`noPointerCheck`, GAP-12), no MTE tag-check faults (`noTagCheck`, GAP-13), no SPE or BRBE at
  EL0 (`noSpe`, `noBrbe`, GAP-3).
- **Implementation choices** (`Inv`): an SCA granule of at most 64 bytes (`scaGranule`; finding 1
  in `ASL_FINDINGS.md`), and a `DEVPAGE2` answer the spec allows (`devpage2`).
- **`Low`** (both theorems): Kraken's next PC is below 2^55 (GAP-2).
- **`MemLow`** (in `Rel`): every byte of Kraken's data memory is below 2^55 (GAP-2). This is an
  obligation on Kraken's users: a program verified with Kraken must not keep data at tagged or
  kernel addresses.
- **`StackOK`** (completeness only): SP is 16-byte aligned, or the OS makes accesses through a
  misaligned SP fault (`GAPS.md`, "Stack alignment").

## How Kraken fared

No disagreement has been found in what an in-scope instruction computes (results, flags,
addresses, writeback). The findings against Kraken are at the edges
([`ASL_FINDINGS.md`](ASL_FINDINGS.md), which also records what was found in Arm's release and the
tools):

- A writeback load or store whose base is also a transfer register, and `LDP` with equal
  destinations: Kraken gives one meaning where Arm allows several. Proved unsound
  (`unpredictable_justified`) and excluded; Kraken issue #396.
- Top-byte-ignore (Kraken issue #399): `BR`, `BLR` and `RET` keep a tagged target's tag in the PC,
  which is unsound; the theorems require a `Low` next PC. Loads and stores through a tagged pointer
  fault in Kraken where the processor succeeds, which is imprecise; `MemLow` keeps them out of the
  theorems, and the hardware harness observes them under QEMU and on real processors
  (`ASL_FINDINGS.md`, findings 21 and 23).
- Branch and `ADR`/`ADRP` targets with no label: Kraken reads an address, assemblers an offset
  (finding 16). Kraken's parser never produces them; they are excluded.
- OS choices Kraken builds in without saying so (no alignment faults, little-endian data, no MTE
  tag-check faults, no shadow stack, no checked pointer arithmetic): stated as `Inv` clauses.
  Linux's defaults meet them.
- Kraken always faults on a load or store through a misaligned SP, where the processor faults only
  if the OS asks it to: completeness assumes `StackOK`.
- Kraken cannot represent read-only memory, so it proves that a store to a read-only page
  succeeds: a gap (GAP-13), not an assumption.

The memory model mirrors Kraken's flat byte map, so the proofs cannot catch a mistake the two
share; it follows Kraken issue #353.

## Reading it

1. [`Statement.lean`](Statement.lean): the theorems and every definition they use. Start with its
   header.
2. [`RATCHET.md`](RATCHET.md): what is in scope, and the rules for the lists of exceptions.
3. [`GAPS.md`](GAPS.md): what the statement assumes away (fetch, tagged addresses, profiling, ...).
4. [`TRUST.md`](TRUST.md): what is hand-written and trusted, and why it is believed.
5. `Encode.lean` (the encoder) and `Step.lean` (one step of the spec): the two trusted definitions
   the statement rests on.

`Proofs/Headline.lean` has the headline theorems; the other files in `Proofs/` are one per
instruction family.

## Evidence besides the proofs

| Check | What it compares | In the nightly CI run |
|---|---|---|
| `translate/difftest.py` | the translated spec against Arm's reference interpreter (`aslref`), per class and through `step` | yes |
| `translate/check-encodings.py` | the encoder against GNU as and clang, on Kraken's printed text | yes |
| `lake exe kraken_asl_diff` | Kraken against the translated spec on random instructions (a quick check that needs no proof) | yes |
| `translate/hw-diff.py` | Kraken and the spec against a processor, or QEMU; all 137 classes, branches (taken and not) and `ADR`/`ADRP` at their addresses | QEMU (seeds 1-3, every class); real processors through `translate/hw-session.sh`: hardware sessions 1 and 2 (Cortex-A520, A720, X4 in a Steam Frame; Apple M3 under Lima, and under macOS for the `kvm` step), no disagreement (`hwresults/`) |

`hw-diff.py` also runs a fixed set of loads and stores through a tagged base register, and
requires the known top-byte-ignore difference (`known #399 (tagged data)`: the processor completes,
Kraken faults); the run fails if that changes. QEMU is not evidence about real processors: a
disagreement seen only under QEMU never changes the theorems or the lists of exceptions, but the
CI step fails on any disagreement, so that it is investigated.

## Running it

    opam exec -- python3 bugfinders/KrakenASL/translate/prepare.py        # fetch, translate (see translate/README.md)
    lake build KrakenASL kraken_asl_run kraken_asl_diff
    lake exe kraken_asl_diff 1 3000
    python3 bugfinders/KrakenASL/translate/check-encodings.py --seed 1
    opam exec -- python3 bugfinders/KrakenASL/translate/difftest.py --seed 1 --per-class 5 --step
    python3 bugfinders/KrakenASL/translate/hw-diff.py --qemu --seed 1 --count 800 --min-per-class 4
