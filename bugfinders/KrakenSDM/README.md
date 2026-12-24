# KrakenSDM

Validation of Kraken's x64 semantics against Intel's machine-readable SDM spec
([intel/SDM](https://github.com/intel/SDM), pinned in `bugfinders/KrakenSDM/tool/get-sdm.sh`).
Optional: Kraken builds without it.

> [!IMPORTANT]
> **A bug finder, and an exception to Kraken's usual rigor**
> ([`bugfinders/README.md`](../README.md)). Almost all of KrakenSDM was written by an AI assistant
> and has not been reviewed line by line by a person. Nothing in Kraken depends on it. Its purpose
> is to find disagreements between Kraken's semantics, Intel's spec and hardware; its findings are
> listed in `GAPS.md`, with the upstream issues they led to.
>
> What that means for trusting it: Lean's kernel checks every proof, and `lake comparator` checks
> the headline against `bugfinders/KrakenSDMChallenge.lean` (below), so the proofs need no review
> (what a reviewer of a KrakenSDM diff should read instead: `CONTRIBUTING.md`, "Reviewing a pull
> request that touches KrakenSDM").
> What they prove is only as good as the parts that are trusted and machine-written: the statement
> (`Statement.lean`), the encoder (`Encode.lean`, `Encodable.lean`), the environment and the
> translator (`TRUST.md`), and the scope (`Instr.inScope`; the theorem says nothing outside it). A
> passing run means "no disagreement found" for the instructions in scope, not that Kraken's x64
> semantics are correct.

- `Statement.lean`: what is proved, in one file. Read with `TRUST.md` (what is hand-written rather
  than translated), `GAPS.md` (assumptions standing in for things Kraken does not model) and
  `RATCHET.md` (completeness, and disagreement with hardware).
- `Proofs/Headline.lean`: the headline theorem `kraken_matches_sdm` (below).
- `Encodable.lean`: the encoder's scope, `Instr.inScope` (with `AddrExpr.inScope` for memory
  operands) and `Instr.isEncodable`, which is what the headline covers.
- `Coverage.lean`: every Kraken x64 constructor and how far it is covered, and `Instr.proved`, the
  shape-by-shape case split behind the headline (`proved_matches`, `Proofs/Coverage.lean`).
- `Axioms.lean`: the build fails if `kraken_matches_sdm` or `proved_matches` depends on anything
  beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`): no `sorry`,
  `native_decide` or new axiom.
- `bugfinders/KrakenSDMChallenge.lean` and `bugfinders/KrakenSDM/comparator.json`: the headline
  stated apart from its proof, for `lake comparator` (below, "Checking the headline independently").
- `CONTRIBUTING.md`: how to check a Kraken change that adds an instruction, and how to connect a
  new instruction to the spec and prove it.

## What is claimed

```lean
theorem kraken_matches_sdm (i : Instr) (h : i.excluded = false) : MatchesSDM i ∧ Placeable i
```

Every Kraken x64 instruction outside a short exclusion list (`Instr.excluded`, `Statement.lean`;
today only `addr32 rep movs`/`stos`, GAP-14) agrees with Intel's spec. All terms are defined in
`Statement.lean`.

**The theorem is vacuous outside the encoder's scope, so read it with the scope.** `MatchesSDM i`
quantifies over the encodings of `i`, so it holds for an instruction with no encoding: one outside
`Instr.inScope`, or one no assembler accepts (`Instr.isEncodable`, `Encodable.lean`). Where `i` is
in scope and encodable, `Placeable i` says it has an encoding of a fixed length, wherever it is
placed, so there the theorem is not vacuous. What is claimed is therefore exactly what
`Instr.inScope` and `AddrExpr.inScope` admit. Every memory operand x86-64 encodes through ModRM is
in scope: a base register with or without an index, no base (an absolute address, or an index
alone), or `rip`, at a 64-bit address size; and `mov` between the accumulator and any 64-bit
absolute address, through the `moffs` forms (`A0`-`A3`, GNU as's `movabs`). Not covered:

- at a 32-bit address size (`incl 8(%esp)`, emitted with a `67` prefix), a `rip`-relative operand (`(%eip)`) or an absolute one (no base and no
  index), and a displacement in [2^31, 2^32), which GNU as wraps: Kraken's parser never produces
  the first two at that size, nor does its printer print them with `addr32`, so only an `Instr`
  built directly reaches them (`AddrExpr.inScope32`); the semantics appear to agree there too;
- by design, immediates whose value does not fit the operand, which the assembler truncates without
  a warning: an 8-bit operation's immediate up to 16 bits (`addb $65535, %al` is `04 ff`), a 16-bit
  one's up to 32 bits, an 8-bit shift count from -255. The encoder accepts only values that fit
  (`immOk`, `imm8Ok` in `Encodable.lean`);
- by design, a displacement that does not fit in 32 bits signed but lies in [-2^32, 2^32), with
  or without a base register (`lea 0x80000000, %edx`; `lea 0xffffffff(%r15), %esp`), which GNU as
  accepts without a warning and encodes as the 32-bit value it wraps to, sign-extended (`8d 14 25
  00 00 00 80`; `41 8d 67 ff`, that is `-1(%r15)`), as at a 32-bit address size above. The
  encoder accepts only a displacement that fits in 32 bits signed (`AddrExpr.ok`).

`bugfinders/KrakenSDM/tool/check-encodings.py` counts each of these apart.

**The complement of the claim is a ledger the build checks.** `Instr.knownGap` (`Scope.lean`)
lists the instructions outside `Instr.inScope`, one commented line per reason, each marked as having
no encoding at all, as a gap (`GAPS.md`), or as excluded by design (encodable, but from text Kraken
never writes, such as the `addr32` shapes above). `scope_total` and `knownGap_not_inScope`
(`Proofs/Scope.lean`) prove that it is exactly the complement of the scope, so a new constructor or
operand shape left out of scope without a reason breaks the build. So the headline covers every
instruction outside `Instr.knownGap` and `Instr.excluded`, for every value of its constants that an
assembler accepts. Which values those are (`Instr.isEncodable`) is not proved: it is checked against
GNU as by `bugfinders/KrakenSDM/tool/check-encodings.py`. Every place the claim is weaker than
"Kraken's semantics equal the SDM's" is listed in the index at the top of `GAPS.md`.

The proof (`Proofs/Headline.lean`) splits on whether `i` has an encoding: if not, both conjuncts
hold vacuously (`matches_of_no_encoding`); if so, `proved_of_encodable` shows that `i` is in
`Instr.proved`, and `proved_matches` gives the theorem for its constructor and shape.

### Checking the headline independently

A reader need not trust the proof files (`Proofs/`, about 70): `lake comparator` (built into Lean's
toolchain) checks the proof against a statement written apart from it.
`bugfinders/KrakenSDMChallenge.lean` states `kraken_matches_sdm`, and the ledger's `scope_total`
and `knownGap_not_inScope`, with `sorry`, and imports only `KrakenSDM.Statement` and
`KrakenSDM.Scope`; `bugfinders/KrakenSDM/comparator.json` names it as the challenge and
`KrakenSDM.Proofs.Headline` as the solution. Comparator builds and exports both in a `bwrap` sandbox
and accepts only if each theorem has the same statement in both, every constant the statement uses
(transitively: `MatchesSDM`, `Spec.step`, the generated forms, Kraken's `Instr.interp`, `encode`,
...) is identical in both, the proof uses only `propext`, `Classical.choice` and `Quot.sound`, and
the kernel accepts the exported proof. `--paranoid` also runs the independent kernels bundled with
the toolchain (`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) on the export.

```sh
python3 bugfinders/KrakenSDM/translate/generate.py    # after get-sdm.sh; outside the sandbox
lake comparator --config bugfinders/KrakenSDM/comparator.json   # needs bwrap (`apt-get install bubblewrap`)
lake comparator --config bugfinders/KrakenSDM/comparator.json --paranoid   # also the independent kernels
```

What a reader must still trust is the challenge's import closure:
`bugfinders/KrakenSDMChallenge.lean` itself, `Statement.lean`, `Scope.lean` and the modules they
import (listed in `TRUST.md`, "The trusted base"), the Lean toolchain, and the spec at the pinned
commit. CI runs `lake comparator` (about 5 minutes after the build; the solution's export is about
380 MB, 15 600 declarations).

`--paranoid` takes about 50 minutes and is not run in CI. At the last check, Lean's kernel,
`leanchecker-paranoid` (4 minutes), `lean4lean` (40 minutes, single-threaded; most of it on
`psBody_run`), `con-leche` and `con-ron` (under a minute each) accepted the solution. `nanoda`
does not complete: it aborts with a Rust stack overflow in a worker thread (not a rejection), first
on `Compute_Linear_Address_run` (`Proofs/Memory.lean`, closed by `rfl` through the generated
`Compute_Linear_Address`); with an unlimited stack it still had not finished that one theorem after
9 minutes and 13 GB. So `--paranoid` exits 1 for that reason alone; read its output kernel by kernel.

## Building

From the repository root, on Linux x86-64 with Python 3:

```sh
bugfinders/KrakenSDM/tool/get-sdm.sh                # fetch the spec at the pinned commit
python3 bugfinders/KrakenSDM/translate/generate.py  # generate bugfinders/KrakenSDM/Generated (never committed)
lake build KrakenSDM kraken_sdm_diff                # the proofs and the differential test
lake build krakenrunner_x64                         # for the tests fed by Kraken's fuzzer
```

## Testing

```sh
LEAN_ABORT_ON_PANIC=1 lake exe kraken_sdm_diff 1 2000                      # Kraken against the spec model
python3 bugfinders/KrakenSDM/tool/check-encodings.py 1 500                 # the encoder against as/objdump/ld
KRAKEN_SDM_FUZZ="1 2000" LEAN_ABORT_ON_PANIC=1 lake env lean bugfinders/KrakenSDM/tool/fuzz-feed.lean   # Kraken's fuzzer
python3 bugfinders/KrakenSDM/tool/check-encodings.py --source fuzz 1 2000  # the same, for the encoder
python3 bugfinders/KrakenSDM/translate/generate.py --check                 # generated files are current
(cd bugfinders/KrakenSDM/translate && python3 -m unittest test_lowering test_translate)
```

CI runs all of these, with these seeds, after the build (`.github/workflows/kraken_sdm.yml`):
nightly on main and on demand, and on pull requests that change KrakenSDM. The nightly and
on-demand runs also run the four randomized tests with a seed derived from the date (UTC,
`YYYYMMDD`, printed in the log), so that over time they draw instructions seed 1 never does; to
rerun one, put that seed in place of 1 above. A failing nightly run opens or updates one issue
labelled `kraken-sdm-nightly`, and the next passing run closes it, unless only the date's seed
failed: then the issue is also labelled `kraken-sdm-seed`, and a person closes it after rerunning
that seed (a later day's seed passing does not show the failure is gone). CI
also runs `python3 bugfinders/KrakenSDM/tool/check-limits.py`, which checks that no hand-written
file or `lakefile.toml` raises Lean's resource limits (`maxHeartbeats`, `maxRecDepth`,
`synthInstance.maxHeartbeats`), and that no proof unfolds the large matches (`FormName.run`,
`FormName.encoding`, `rows`, `Instr.inScope`, `Instr.isEncodable`) with `simp`.

Both tests run on instructions from two independent generators: the differential test's own
(`rndInstr`, `Diff.lean`), and Kraken's fuzzer (the `Gen` instances of `KrakenRunnerX64.lean`, fed
in by `bugfinders/KrakenSDM/tool/fuzz-feed.lean`). A shape goes unchecked only if both miss it. The
fuzzer draws every constructor with any operands, address sizes and constants, but no labels, `rip`
or `jcc`; the differential test's generator draws those, and only shapes it was written for.

## Running on hardware

`bugfinders/KrakenSDM/tool/hw-diff.py` compares Kraken, the spec model and the processor on
generated instructions (`--sde` runs under Intel SDE, installed by `tool/get-sde.sh`).
`bugfinders/KrakenSDM/tool/hw-probes/` holds probes for gaps the generator cannot reach (`GAPS.md`,
GAP-1 and GAP-7); they need only a C compiler:

```sh
bugfinders/KrakenSDM/tool/hw-probes/run.sh          # the probes
bugfinders/KrakenSDM/tool/hw-probes/run.sh --diff   # the probes, then hw-diff.py (needs the build above)
```

Each prints the processor's model name with its results. `bugfinders/KrakenSDM/probes/` holds probes
for specific divergences (GAP-14, kraken#302), with their own `README.md`.
