# KrakenASL

Kraken gives each AArch64 instruction a meaning in Lean (`Kraken/AArch64/Semantics.lean`). Arm
publishes the architecture's meaning as machine-readable pseudocode (ASL). KrakenASL translates
Arm's ASL to Lean and proves, instruction by instruction, that the two agree. It is the AArch64
counterpart of KrakenSDM.

Arm's text is not in this repository: `translate/prepare.py` downloads the pinned release and
generates `Generated/`, which the proofs are checked against.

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

In scope are 135 instruction classes: the integer data-processing instructions, the branches, and
the single-register loads and stores with an immediate offset (all widths and the unscaled forms),
the same loads and stores with a register offset, `LDR`/`LDRSW` from a label, `PRFM`, the
general-register pairs (`LDP`, `STP`, `LDPSW`), and the barriers `DMB` and `ISB`.
[`RATCHET.md`](RATCHET.md) has the table. No instruction is
listed as imprecise. Excluded are branches and `ADR`/`ADRP` whose target is in a form Kraken's
parser never produces, which assemblers read differently (finding 16), and the loads and stores
the spec leaves CONSTRAINED UNPREDICTABLE (`Instr.unpredictable`, proved to make Kraken unsound by
`unpredictable_justified`). No disagreement between
Kraken and the spec has been found for an instruction in scope. [`ASL_FINDINGS.md`](ASL_FINDINGS.md)
records what was found in Arm's release, the tools, and Kraken's syntax.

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

| Check | What it compares | In CI |
|---|---|---|
| `translate/difftest.py` | the translated spec against Arm's reference interpreter (`aslref`), per class and through `step` | yes |
| `translate/check-encodings.py` | the encoder against GNU as and clang, on Kraken's printed text | yes |
| `lake exe kraken_asl_diff` | Kraken against the translated spec on random instructions (a quick check that needs no proof) | yes |
| `translate/hw-diff.py` | Kraken and the spec against a processor, or QEMU; all 133 classes, branches (taken and not) and `ADR`/`ADRP` at their addresses | QEMU only (seeds 1-3, every class); not yet run on a processor |

## Running it

    opam exec -- python3 KrakenASL/translate/prepare.py        # fetch, translate (see translate/README.md)
    lake build KrakenASL kraken_asl_run kraken_asl_diff
    lake exe kraken_asl_diff 1 3000
    python3 KrakenASL/translate/check-encodings.py --seed 1
    opam exec -- python3 KrakenASL/translate/difftest.py --seed 1 --per-class 5 --step
    python3 KrakenASL/translate/hw-diff.py --qemu --seed 1 --count 300 --min-per-class 4
