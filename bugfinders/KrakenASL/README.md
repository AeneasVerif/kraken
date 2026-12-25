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
> `Statement.lean`, the build checks that they depend on Lean's standard axioms only (no `sorry`,
> `native_decide` or new axiom; `Axioms.lean`), and `lake comparator` checks the headline against
> `bugfinders/KrakenASLChallenge.lean` (below), so the proofs need no review (what a reviewer of a
> KrakenASL diff should read instead: `CONTRIBUTING.md`, "Reviewing a pull request that touches
> KrakenASL"). What they prove is only as good as the parts that are trusted and machine-written
> (`TRUST.md`): the statement (`Statement.lean`), the features each class needs (`Features.lean`,
> `Cls.requires`), the encoder (`Encode.lean`, `Encodable.lean`), the environment and the step
> glue (`Asl/Env.lean`, `Step.lean`), the translator (`translate/ocaml/lower.ml`,
> `Asl/Runtime.lean`, and the replacement and interface ASL in `translate/asl/`), and the scope
> (`Instr.inScope`, with its complement listed in `Scope.lean`;
> the theorems say nothing outside it). A passing run means "no disagreement found" for the
> instructions in scope, not that Kraken's AArch64 semantics are correct.

- `Statement.lean`: what is proved, in one file; start with its header. Read with `TRUST.md` (what
  is hand-written rather than translated, and the trusted base), `GAPS.md` (what the statement
  assumes away: fetch, tagged addresses, profiling, ...) and `RATCHET.md` (what is in scope, the
  lists of exceptions, and disagreement with hardware).
- `Proofs/Headline.lean`: the headline theorems (below); the other files in `Proofs/` are one per
  instruction family.
- `Encode.lean`, `Encodable.lean`: the encoder, and its scope `Instr.inScope` and
  `Instr.isEncodable`, which is what the headline covers; `Step.lean`: one step of the spec. The
  trusted definitions the statement rests on.
- `Features.lean`: `Cls.requires`, the features each encoding class needs, which soundness assumes
  of the processor (`FeaturesOK`); empty today. Trusted too.
- `Scope.lean`: the ledger `Instr.knownGap`, everything outside the scope, with a reason each.
- `Coverage.lean`: every Kraken AArch64 constructor and how far it is covered, each with a witness
  that the headline is not vacuous for it (`witnesses_ok`).
- `Axioms.lean`: the build fails if a headline theorem depends on anything beyond Lean's standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `bugfinders/KrakenASLChallenge.lean` and `bugfinders/KrakenASL/comparator.json`: the headline
  stated apart from its proof, for `lake comparator` (below, "Checking the headline independently").
- `CONTRIBUTING.md`: how to review a pull request that touches KrakenASL, how to check a Kraken
  change that adds an instruction, and how to connect a new instruction to the spec and prove it.
- `ASL_FINDINGS.md`: what was found, in Kraken, in Arm's release and in the tools.
- `Diff/`: the tests' executables: `Diff/Kraken.lean` is `kraken_asl_diff` (Kraken against the
  translated spec on random instructions), and `Diff/Run.lean` is `kraken_asl_run` (runs the
  translated spec on test cases, for `translate/difftest.py` to compare with `aslref`).
- `translate/`: the translator and every check script, the hardware ones included
  (`translate/README.md`).

## What is claimed

```lean
theorem kraken_matches_asl (i : Instr) (h : i.excluded = false) : MatchesASL i
```

Every Kraken AArch64 instruction outside a short exclusion list (`Instr.excluded`,
`Statement.lean`) agrees with Arm's spec. All terms are defined in `Statement.lean`.

For every instruction in scope, and every machine-code encoding of it:

- **Soundness** (`kraken_sound`): whatever Kraken lets you prove about one execution of the
  instruction is true of every behaviour Arm's spec allows (with each implementation-defined or
  CONSTRAINED UNPREDICTABLE choice made the same way throughout the step: `TRUST.md`, "Oracles"),
  on every processor the spec describes that implements the features the instruction's encoding
  needs (`FeaturesOK`; none today), in a user process. "The spec" here has memory replaced by
  Kraken's flat byte map, and has no instruction fetch: some limits (for example, Kraken proves
  that a store to a read-only page succeeds) are not assumptions of the theorems but gaps, listed
  in "What is and is not claimed" in [`Statement.lean`](Statement.lean) and in
  [`GAPS.md`](GAPS.md).
- **Completeness** (`kraken_complete`): where the spec determines the outcome, so does Kraken,
  provided, for a load or store through SP, that the stack is 16-byte aligned or the OS checks
  that it is (`StackOK`, assumed per instruction through `CompletePre`).

Both assume the OS does not make misaligned data accesses fault (Linux's choice). The
"Alignment" section of [`Statement.lean`](Statement.lean) explains both assumptions. The other
assumptions about the environment (little-endian data, no checked pointer arithmetic, two
implementation choices the spec constrains only by an assertion, one rule of Arm's feature model,
...) are tabulated in "The environment, clause by clause" there.

In scope are 137 instruction classes (138 with `HINT`, below; `encoderClasses_count`): the integer
data-processing instructions, the branches, and the single-register loads and stores with an
immediate offset (all widths and the unscaled forms), the same loads and stores with a register
offset, `LDR`/`LDRSW` from a label, `PRFM`, the general-register pairs (`LDP`, `STP`, `LDPSW`), the
barriers `DMB`, `DSB` and `ISB`, and `NOP` (whose word is also proved under the generic hint class
`HINT`, which Arm's XML also matches to it). The barriers and `PRFM` are proved as no-ops, on both
sides: in a model of one agent with no instruction fetch (GAP-14, GAP-1) the effects of a barrier
cannot be seen, so for them the theorem says little. [`RATCHET.md`](RATCHET.md) has the table. No
instruction is listed as imprecise. Excluded are branches and `ADR`/`ADRP` whose target is in a form
Kraken's parser never produces, which assemblers read differently (finding 16), and the loads and
stores the spec leaves CONSTRAINED UNPREDICTABLE (`Instr.unpredictable`, proved to make Kraken
unsound by `unpredictable_unsound`).

**The theorem is vacuous outside the encoder's scope, so read it with the scope.** `MatchesASL i`
quantifies over the encodings of `i`, so it holds for an instruction with no encoding: one outside
`Instr.inScope`, or one whose operands no assembler accepts (`Instr.isEncodable`, `Encodable.lean`).
`scope_encoded` proves that the two describe the encoder exactly, and `Coverage.lean` that every
Kraken constructor has an instruction in scope, encodable and not excluded.

**The complement of the claim is a ledger the build checks.** `Instr.knownGap` (`Scope.lean`)
lists the instructions outside `Instr.inScope`, one commented line per reason, each marked as having
no encoding at all (GNU as and clang reject Kraken's text), as a gap (`GAPS.md`; none at present),
or as out by design (`ldr x0, =imm`, which is not one instruction). `scope_total` and
`knownGap_not_inScope` (`Proofs/Scope.lean`) prove that it is exactly the complement of the scope,
so a new constructor or operand shape left out of scope without a reason breaks the build. So the
headline covers every instruction outside `Instr.knownGap` and `Instr.excluded`, for every value of
its constants that an assembler accepts. Which values those are (`Instr.isEncodable`) is not
proved: it is checked against GNU as and clang by `translate/check-encodings.py`, which fails on an
instruction an assembler accepts and the encoder rejects unless it falls in a named category
(`RATCHET.md`, "Assembler forms with no encoding"). Which shapes in scope it rejects at every
placement is proved, for literal constants: `Instr.deadShape` (`Scope.lean`) lists them with a
reason each, and `deadShape_not_encodable` and `encodable_of_not_deadShape` prove the list exact.

### Assumptions at a glance

Every condition the theorems place on the processor, the OS and Kraken's state, in brief. The
table "The environment, clause by clause" in [`Statement.lean`](Statement.lean) and
[`GAPS.md`](GAPS.md) give the details, and the evidence that Linux meets them.

- **A user process in AArch64 state** (`Inv`: `el0`, `aarch64`, `aa64`, `addrTop`; GAP-4, GAP-2),
  not in an illegal state and not single-stepped (`legal`, `noStep`; GAP-6).
- **OS configuration** (`Inv`): no data-alignment faults (`noAlignCheck`, GAP-9), little-endian
  data (`littleEndian`, GAP-11), no shadow stack (`noGcs`, GAP-8), no checked pointer arithmetic
  (`noPointerCheck`, GAP-12), no MTE tag-check faults (`noTagCheck`, GAP-13), no SPE or BRBE at
  EL0 (`noSpe`, `noBrbe`, GAP-3).
- **Implementation choices** (`Inv`): an SCA granule of at most 64 bytes and a multiple of 8
  (`scaGranule`; finding 1 in `ASL_FINDINGS.md`), and a `DEVPAGE2` answer the spec allows (`devpage2`).
- **One rule of Arm's feature model** (`Inv`): a processor with FEAT_AA64 and FEAT_HCX implements
  FEAT_AA64EL2 (`hcxEl2`; `GAPS.md`).
- **`Low`** (both theorems): Kraken's next PC is below 2^55 (GAP-2).
- **`MemLow`** (in `Rel`): every byte of Kraken's data memory is below 2^55 (GAP-2). This is an
  obligation on Kraken's users: a program verified with Kraken must not keep data at tagged or
  kernel addresses.
- **`FeaturesOK`** (soundness only): the processor implements the features the instruction's
  encoding class needs (`Cls.requires`, `Features.lean`); none today (GAP-15).
- **`CompletePre`** (completeness only, per instruction): for a load or store through SP
  (`Instr.spBase`), `StackOK`: SP is 16-byte aligned, or the OS makes accesses through a
  misaligned SP fault (`GAPS.md`, "Stack alignment"); nothing for any other instruction.
  `completePre_needed` proves it is needed wherever it is assumed.

Not a condition, but a limit of the frame: soundness says the step leaves every part of the spec
state that `Rel` does not relate unchanged (`St.frame`), but for four fields of the spec's own
bookkeeping of the step (GAP-16). State the translated spec does not have, such as `FPCR`, `FPSR`,
`TPIDR_EL0` or the exclusive monitor, is outside it.

### How Kraken fared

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
  if the OS asks it to: completeness assumes `StackOK` for those instructions, and
  `completePre_needed` proves that it must.
- Kraken cannot represent read-only memory, so it proves that a store to a read-only page
  succeeds: a gap (GAP-13), not an assumption.

The memory model mirrors Kraken's flat byte map, so the proofs cannot catch a mistake the two
share; it follows Kraken issue #353.

### Checking the headline independently

A reader need not trust the proof files (`Proofs/`): `lake comparator` (built into Lean's
toolchain) checks the proof against a statement written apart from it.
`bugfinders/KrakenASLChallenge.lean` states the headline theorems of `Statement.lean`
(`kraken_matches_asl`, `kraken_sound`, `kraken_complete`, `scope_encoded`, `decode_covered`,
`decode_unique_of_ne_nop`, `witness_ok`, `witness_tbi_ok`, `witness_linux_ok`,
`witness_linux_guest_ok`, `unpredictable_justified`, `unpredictable_unsound`, `features_needed`,
`completePre_needed`), the ledger's `scope_total` and `knownGap_not_inScope`, and the dead-shape theorems `deadShape_not_encodable` and
`encodable_of_not_deadShape`, with `sorry`, and imports only
`KrakenASL.Statement` and `KrakenASL.Scope`; `bugfinders/KrakenASL/comparator.json` names it as the
challenge and `KrakenASL.Proofs.Headline` as the solution. Comparator builds and exports both in a
`bwrap` sandbox and accepts only if each theorem has the same statement in both, every constant the
statement uses (transitively: `MatchesASL`, `step`, the generated spec, Kraken's semantics,
`encode`, ...) is identical in both, the proof uses only `propext`, `Classical.choice` and
`Quot.sound`, and the kernel accepts the exported proof.

```sh
opam exec -- python3 bugfinders/KrakenASL/translate/prepare.py   # outside the sandbox
lake comparator --config bugfinders/KrakenASL/comparator.json    # needs bwrap (`apt-get install bubblewrap`)
```

`lake comparator --paranoid` also runs the independent kernels bundled with the toolchain on the
export: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`. It takes about
an hour and is not run in CI. At the last check (Lean v4.37.0), Lean's default and paranoid kernels,
`lean4lean` (about 40 minutes, single-threaded), `nanoda` and `con-ron` accepted the solution.
`con-leche` did not finish: it was killed for exceeding the memory limit, at 16 GB and again at
22 GB, which ends the whole run before `con-ron`, so `con-ron` and Lean's default kernel were
run on their own, by naming `con-ron` in `external_kernels` of a copy of `comparator.json`. Under
a memory limit, then, `--paranoid` fails for that reason alone; read its output kernel by kernel.

What a reader must still trust is the challenge's import closure:
`bugfinders/KrakenASLChallenge.lean` itself, `Statement.lean`, `Scope.lean` and the modules they
import (listed in `TRUST.md`, "The trusted base"), the Lean toolchain, the translator, and Arm's
release at the pinned version. CI runs `lake comparator` after the build.

## Building

From the repository root, on Linux with Python 3.12, git and OCaml (`translate/README.md`,
"Running it"):

```sh
opam exec -- python3 bugfinders/KrakenASL/translate/prepare.py   # fetch Arm's release, translate it into Generated/ (never committed)
lake build KrakenASL kraken_asl_run kraken_asl_diff              # the proofs, Axioms.lean, and the tests' executables
lake build krakenrunner_aarch64                                  # for the tests fed by Kraken's fuzzer
```

## Testing

```sh
lake exe kraken_asl_diff 1 2000                                        # Kraken against the translated spec
python3 bugfinders/KrakenASL/translate/check-encodings.py --seed 1 --count 4000   # the encoder against GNU as and clang
KRAKEN_ASL_FUZZ="1 2000" LEAN_ABORT_ON_PANIC=1 lake env lean bugfinders/KrakenASL/translate/fuzz-feed.lean   # Kraken against the spec, on Kraken's fuzzer's instructions
python3 bugfinders/KrakenASL/translate/check-encodings.py --source fuzz --seed 1 --count 2000   # the encoder, on them
opam exec -- python3 bugfinders/KrakenASL/translate/difftest.py --seed 1 --per-class 5 --step   # the translation against aslref
python3 bugfinders/KrakenASL/translate/hw-diff.py --qemu --seed 1 --count 800 --min-per-class 4   # against QEMU
python3 bugfinders/KrakenASL/translate/check-scope.py --self-test      # no catch-all arm in Scope.lean
python3 bugfinders/KrakenASL/translate/check-limits.py --self-test     # no raised maxHeartbeats, maxRecDepth
python3 bugfinders/KrakenASL/translate/negative-controls.py            # each assumption is needed (RATCHET.md)
```

CI runs these except the negative controls (it only checks that each still applies,
`negative-controls.py --list`), with seeds 1 to 3, and the rest of the evidence below
(`.github/workflows/kraken_asl.yml`): nightly on main and on demand, and on pull requests that
change KrakenASL. The nightly and on-demand runs also run the randomized tests with a seed
derived from the date (UTC, `YYYYMMDD`, printed in the log), so that over time they draw
instructions seeds 1 to 3 never do; to rerun one, put that seed in place of 1 above. A failing
nightly run opens or updates one issue labelled `kraken-asl-nightly`, and the next passing run
closes it, unless only the date's seed failed: then the issue is also labelled `kraken-asl-seed`,
and a person closes it after rerunning that seed (a later day's seed passing does not show the
failure is gone). CI keeps Arm's three pinned tarballs between runs (`actions/cache`, keyed on
`translate/prepare.py`, which pins them), as copies internal to CI that are never redistributed;
`prepare.py` checks their SHA-256 on every run, cached or downloaded.

Kraken against the spec, and the encoder against the assemblers, run on instructions from two
independent generators: the tests' own (`rndInstr`, `Diff/Kraken.lean`), and Kraken's fuzzer (the
`Gen` instances of `KrakenRunnerAArch64.lean`, fed in by `translate/fuzz-feed.lean`). A shape goes
unchecked only if both miss it. The fuzzer draws every constructor with any registers, widths and
constants, but no labels, so no load from a label; the tests' own generator draws those, every
class, and only the shapes it was written for. The fuzzer's instructions found that GNU as
truncates a memory offset to 32 bits (`ASL_FINDINGS.md`, finding 25).

The evidence besides the proofs:

| Check | What it compares | In the nightly CI run |
|---|---|---|
| `translate/difftest.py` | the translated spec against Arm's reference interpreter (`aslref`), per class and through `step` | yes |
| `translate/check-encodings.py` | the encoder against GNU as and clang, on Kraken's printed text | yes |
| `lake exe kraken_asl_diff` | Kraken against the translated spec on random instructions (a quick check that needs no proof) | yes |
| `translate/fuzz-feed.lean`, `check-encodings.py --source fuzz` | the two rows above, on instructions drawn by Kraken's own fuzzer | yes |
| `translate/hw-diff.py` | Kraken and the spec against a processor, or QEMU; all 137 classes, branches (taken and not) and `ADR`/`ADRP` at their addresses | QEMU (seeds 1-3, every class); real processors through `translate/hw-session.sh`: hardware sessions 1 and 2 (Cortex-A520, A720, X4 in a Steam Frame; Apple M3 under Lima, and under macOS for the `kvm` step), no disagreement (`hwresults/`) |

`hw-diff.py` also runs a fixed set of loads and stores through a tagged base register, and
requires the known top-byte-ignore difference (`known #399 (tagged data)`: the processor completes,
Kraken faults); the run fails if that changes. QEMU is not evidence about real processors: a
disagreement seen only under QEMU never changes the theorems or the lists of exceptions, but the
CI step fails on any disagreement, so that it is investigated.

## Running on hardware

`translate/hw-session.sh` runs a fixed, checked-in set of hardware tests (`hwtests/`) on an
AArch64 Linux machine, and judges the results back here against both Kraken and the spec
(`translate/README.md`, "Running on hardware", for the steps on a Steam Frame and on an Apple
silicon Mac under Lima; "The `kvm` step" for EL0 under other EL1 configurations). The reports of
the sessions so far are in `hwresults/`.

```sh
bash bugfinders/KrakenASL/translate/hw-session.sh preflight    # on the machine: what is present or missing
bash bugfinders/KrakenASL/translate/hw-session.sh run          # on the machine: prints the tarball's path
bash bugfinders/KrakenASL/translate/hw-session.sh judge results-<host>-<time>.tar.gz   # back here
```

## Differences from KrakenSDM

KrakenASL follows KrakenSDM's structure (`bugfinders/KrakenSDM/`): the statement in one file, the
ledger `Instr.knownGap` with `scope_total`, the coverage table with witnesses, `Axioms.lean`, the
challenge for `lake comparator`, and two of its rules for proofs: no `sorry`, new axioms,
`native_decide` or `bv_decide` (`Axioms.lean`), and no added or raised `maxHeartbeats`,
`maxRecDepth` or `synthInstance.maxHeartbeats` (`translate/check-limits.py`). KrakenSDM's
quarter-heartbeat headroom check and its ban on unfolding the big matches with `simp` have no
counterpart here. It differs where the architecture or the spec does:

- **No `Placeable`.** Every A64 instruction is 4 bytes, so there is no length to fix. The headline
  is `MatchesASL i` alone, and `scope_encoded` is an iff: the encoder produces an encoding exactly
  when `Instr.inScope` and `Instr.isEncodable` hold.
- **No fetch.** KrakenSDM puts the encoding's bytes in the spec's code memory at the instruction's
  address (`Placed`), and the spec decodes them there. Here `step` is given the 32-bit word and does
  not read it from memory (`GAPS.md`, GAP-1), so instruction aborts, breakpoints, PC alignment
  faults and self-modifying code are outside the model.
- **Features are in the spec's state, and only soundness assumes them.** Arm's spec asks which
  features are implemented through the state (`oracle_IsFeatureImplemented`), so the theorems hold
  for every combination of features, constrained by `Inv` where needed (`Inv.hcxEl2`, a rule of
  Arm's feature model, checked against `Features.json` by `translate/featrule.py`) and by the
  features an encoding's class needs (`Cls.requires` in `Features.lean`, assumed by `FeaturesOK`;
  none today). KrakenSDM has a `Features` structure and `Instr.features`, and assumes them in
  soundness and in completeness. Here completeness does not assume them: on a processor without a
  feature a class needs, Arm's decode raises an Undefined Instruction exception, so completeness's
  premise (the spec does not fault) is false and it holds with nothing assumed. The theorem is
  stronger that way, and its proof shows that each listed feature only gates the decode. The table
  is keyed by the encoder's class, not by Kraken's instruction, because one mnemonic can have
  classes with different needs. `features_needed` proves each listed feature is needed (`GAPS.md`,
  GAP-15).
- **Decoding is part of the claim.** `decode_covered` proves that an encoder's word decodes only to
  classes proved for it, and `decode_unique_of_ne_nop` that it has a single class but for `NOP`,
  whose word is also the generic hint `HINT`'s, so it is proved under both.
- **No `Instr.proved`.** An instruction is proved exactly when it is in scope, encodable and not
  excluded; `kraken_matches_asl` splits on its constructor directly.
- **More theorems in the challenge.** KrakenSDM's challenge has the headline and the ledger's two
  theorems. Here it also has the unfolded `kraken_sound` and `kraken_complete`, so that every
  hypothesis is visible; `scope_encoded`, `decode_covered` and `decode_unique_of_ne_nop`;
  `witness_ok` and `witness_tbi_ok`, which show the hypotheses can be met (the second with
  top-byte-ignore on, as on Linux), by one processor for every encoding (KrakenSDM has a
  `witness_ok` too, but as a lemma that comparator does not check), and `witness_linux_ok` and
  `witness_linux_guest_ok`, the same on a processor with EL2, EL3 and recent features configured
  as a Linux host with VHE and as a KVM guest (`GAPS.md`, "The configuration the witnesses
  exhibit", lists what they leave out); `unpredictable_justified` and
  `unpredictable_unsound`, that each CONSTRAINED UNPREDICTABLE exclusion is needed: Kraken is
  unsound there; `features_needed`, that each feature assumed is needed; `completePre_needed`,
  that completeness's per-instruction assumption is needed wherever it is made; and
  `deadShape_not_encodable` and `encodable_of_not_deadShape` (KrakenSDM has no list of dead
  shapes).
- **Assumptions and findings are kept apart.** KrakenSDM's `GAPS.md` gives each entry a status and
  its upstream issue. Here `GAPS.md` lists the assumptions only, and what was found, with its
  handling, is in `ASL_FINDINGS.md`.
- **Arm's release is not committed.** `translate/prepare.py` downloads it and checks its SHA-256;
  `Generated/` is never committed.
