# Working with KrakenASL

Two guides: checking a Kraken change that adds or changes an AArch64 instruction, and connecting
such an instruction to Arm's spec once the Kraken change has landed. Both are written for a person
or an agent. Commands run from the repository root, after `translate/prepare.py` (`README.md`,
"Building").

## Checking a Kraken PR that adds an instruction

KrakenASL cannot prove a new instruction in the PR itself, but it forces the new constructor to be
classified, re-proves every instruction already covered against the changed semantics, and says
what is left out.

1. **Build.** `lake build KrakenASL kraken_asl_run kraken_asl_diff`. A new constructor of Kraken's
   `Operation` fails the build in two places until it is classified:
   - `check_coverage` (`Coverage.lean`): give it an entry in `opCoverage`. In the PR, `.gap` is the
     honest entry: nothing is claimed for it, so it needs no witness.
   - `Instr.knownGap` (`Scope.lean`), with "Missing cases": add a line for it, with its reason in
     the ledger's style. For an instruction the toolchain encodes, that is a **gap**, with a
     `GAPS.md` entry; **no encoding** and **by design** are the other kinds (`Scope.lean`, "The
     ledger").

   A new constructor of an operand type that `Instr.inScope` looks inside (`AddrOrLit`, `Literal`,
   `AddrOff`, `Index`, `ExtOrImmReg`) fails at the helper in `Scope.lean` that names its
   constructors; classify it the same way. `scope_total` then holds, since a constructor the
   encoder does not know is outside `Instr.inScope`.
2. **Existing claims still hold.** The build re-proves every theorem against the changed Kraken; a
   proof that breaks means the PR changed the semantics of an instruction already proved. Read
   which theorem failed: it is either a Kraken regression or a deliberate change that needs the
   proof updated. `Axioms.lean`, part of the build, fails if a theorem now depends on more than
   Lean's standard axioms. Then run the checks:
   ```sh
   lake exe kraken_asl_diff 1 3000                                            # 0 disagreements
   python3 bugfinders/KrakenASL/translate/check-encodings.py --seed 1 --count 4000   # 0 failures
   python3 bugfinders/KrakenASL/translate/check-scope.py --self-test
   python3 bugfinders/KrakenASL/translate/check-limits.py --self-test
   lake comparator --config bugfinders/KrakenASL/comparator.json              # "Your solution is okay!"
   ```
3. **The new instruction against the spec, before any proof.** The differential test runs only
   what the encoder accepts, so testing the new instruction means connecting it as far as step 3
   of the next guide (translate its class, encode it, add a generator branch), with it listed in
   `Instr.excluded` until it is proved (`kraken_matches_asl` fails otherwise). `lake exe
   kraken_asl_diff` then runs Kraken's semantics against the spec on random states, and
   `translate/hw-diff.py --qemu` against QEMU. A disagreement where Kraken claims something the
   spec does not allow is a bug in the PR (or, after checking, in the spec: `RATCHET.md`,
   "Disagreement with hardware"). Kraken being less precise than the spec is acceptable only with a
   reason, as an `imprecise` entry.
4. **What to look for when reading the result.** The headline is `kraken_matches_asl`
   (`Proofs/Headline.lean`); it holds vacuously outside `Instr.inScope`/`Instr.isEncodable`, so a
   change to those (`Encodable.lean`) changes what is claimed, as does a change to `Instr.excluded`
   or to the ledger `Instr.knownGap`. Any change to `Statement.lean`, `Step.lean`, `Asl/Env.lean`,
   `Asl/Runtime.lean`, the translator (`translate/ocaml/`, `translate/asl/`), `Encode.lean`,
   `Encodable.lean` or
   `imprecise` changes what the theorems mean: each needs an entry in `TRUST.md` or `GAPS.md` with
   evidence. An `imprecise` entry needs a comment naming what Kraken leaves undefined and the
   Kraken change that would remove it. A new `Inv`/`Rel` clause needs a `GAPS.md` entry, a negative
   control (`RATCHET.md`, "Negative controls") and review by a person.
5. **The headline against its challenge.** A change to the headline's statement must be made in
   `bugfinders/KrakenASLChallenge.lean` too, by hand, and reviewed there: `lake comparator` fails
   until the two agree. That file is the independent copy a reader checks the proof against, so
   updating it is the deliberate step that makes a change to what is claimed visible. A change to a
   definition the statement uses needs no edit there (both sides import it), but changes the trusted
   base (`TRUST.md`, "The trusted base"). The challenge must import only `KrakenASL.Statement` and
   `KrakenASL.Scope`, never a proof file, and nothing may import the challenge. The same holds for
   the ledger's theorems `scope_total` and `knownGap_not_inScope`, which the challenge states too:
   a change to `Instr.knownGap` is a change to what is claimed.

## Connecting an instruction after its Kraken version lands

The headline `kraken_matches_asl` (`Proofs/Headline.lean`) is proved by cases on the constructor
of every instruction in `Instr.inScope`. So once the encoder accepts a new instruction (step 2),
the build fails until its shapes are proved (step 4). To test it before it is proved, list it in
`Instr.excluded` on the working branch; such an entry does not land without a `GAPS.md` entry and
review by a person. The goal for each constructor is `.proved`. Work in this order, and keep the
checks green after each step.

### 1. Translate the spec's class

- Add the class's ASL function (`instr_<page>[_iclass_<c>]`) to `translate/roots.txt` and run
  `opam exec -- python3 bugfinders/KrakenASL/translate/prepare.py`, which regenerates `Generated/`.
  A spec function the class reaches that the slice should not contain goes in `translate/cuts.txt`
  (a model failure if reached); one that a replacement calls goes in `translate/extra-roots.txt`
  (`TRUST.md`). New architectural state, memory behaviour or a replacement in `translate/asl/` is a
  modelling decision for a person, not part of a mapping.
- `opam exec -- python3 bugfinders/KrakenASL/translate/difftest.py --seed 1 --per-class 5 --step`
  checks the translated class against Arm's reference interpreter (`translate/README.md`).

### 2. Encode it

- In `Encode.lean`: a word builder, the arm of `encode` and the class in `encoderClasses`; in
  `Encodable.lean`, arms of `Instr.inScope` and `Instr.isEncodable`. Encode only the words GNU as
  and clang emit for Kraken's printed text: the encoder is checked against them, so an extra
  encoding is a failure.
- Update the arm of `Instr.knownGap` (`Scope.lean`): the shapes now in scope leave the ledger
  (`knownGap_eq` fails until they do), and the constructor's label in `opCoverage` leaves `.gap`.
- In `Proofs/Decode.lean`: the class's case of `encode_classes`, and its cases of
  `decode_covered` and `decode_unique_of_ne_nop` (the word against every encoding in Arm's XML,
  following `instr_dsb_encodings_ok`). `encoderClasses_count` pins the number of classes; update it
  and the counts the documentation cites (`README.md`, `RATCHET.md`, `translate/README.md`).

### 3. Generate and test it

- Add a case to `rndInstr` (`Diff/Kraken.lean`), one class per case, and raise its count of
  cases (the hardware mode cycles through them).
- `python3 bugfinders/KrakenASL/translate/check-encodings.py --seed 1 --count 4000` must report 0
  failures, and must compare the new class at least once. An instruction an assembler accepts and
  the encoder rejects fails it unless it falls in a named category (`ACCEPTED_UNENCODED`, computed
  by `unencodedWhy` from the instruction); `RATCHET.md`, "Assembler forms with no encoding", lists
  them.
- `lake exe kraken_asl_diff 1 3000` must report no disagreement; try a few seeds. Then
  `python3 bugfinders/KrakenASL/translate/hw-diff.py --qemu --seed 1 --count 800 --min-per-class 4`,
  and `bash bugfinders/KrakenASL/translate/hw-session.sh export` to regenerate the checked-in
  hardware tests (`hw-session.sh check` fails until it is run).

### 4. Prove it

- For each shape, prove `MatchesASL` in a file of `Proofs/`, one per instruction family. The
  closest existing family is the best template: `Proofs/Carry.lean` for a small register
  instruction, `Proofs/LdUr.lean` for loads and stores, `Proofs/Dsb.lean` for a barrier.
- Add the constructor's case to `kraken_matches_asl` (`Proofs/Headline.lean`), and remove its
  temporary `Instr.excluded` entry, if it had one. A shape that cannot be proved because Kraken is
  unsound there goes in `Instr.excluded` (`Statement.lean`), which needs a `GAPS.md` entry, a
  Kraken issue, a proof that Kraken is unsound there (as `unpredictable_justified`), and review by
  a person.
- Set the constructor to `.proved` in `opCoverage` (`Coverage.lean`), or `.partial` if a shape
  the toolchain encodes stays out of scope with its reason in `Instr.knownGap`, and add one of its
  instructions to `provedWitnesses`: the build fails on such a label without a witness that is in
  scope, encodable and not excluded (`witnesses_ok`). Add it to `RATCHET.md`, "Current state".
- If completeness fails because Kraken is less precise than the spec, add an `imprecise` entry with
  its reason and a Kraken issue, rather than weakening anything else (`RATCHET.md`).

### When `scope_total` fails

`scope_total` (`Proofs/Scope.lean`) fails when some instruction is neither in `Instr.inScope` nor in
the ledger `Instr.knownGap` (`Scope.lean`); `knownGap_not_inScope` fails when one is in both. Both
follow from `knownGap_eq` (the ledger is exactly `!inScope`), whose failing case names the
constructor. This happens when Kraken adds a constructor or an operand shape, or when
`Instr.inScope` changes. Either bring the shape into scope (the steps above), or add it to the
ledger with its reason: a line in `Instr.knownGap`, or an arm in one of its helpers, whose
docstring says whether the shape has no encoding (and GNU as and clang reject it), is a gap (with
its `GAPS.md` entry; the constructor is then `.partial` if the toolchain encodes the shape), or is
out by design. No arm in `Scope.lean` may be a catch-all (`translate/check-scope.py`).

### Rules for proofs

- No `sorry`, new axioms, `native_decide` or `bv_decide`; `Axioms.lean` checks, as part of the
  build.
- Never add or raise `maxHeartbeats`, `maxRecDepth` or `synthInstance.maxHeartbeats`, here, in what
  the lowering emits, or in `lakefile.toml` (`translate/check-limits.py`). Refactor instead: split
  lemmas, state a lemma once for a general width rather than `cases w <;> simp`.

### Verification before committing

```sh
opam exec -- python3 bugfinders/KrakenASL/translate/prepare.py
python3 bugfinders/KrakenASL/translate/check-scope.py --self-test
python3 bugfinders/KrakenASL/translate/check-limits.py --self-test
lake build KrakenASL kraken_asl_run kraken_asl_diff    # includes Axioms.lean
lake comparator --config bugfinders/KrakenASL/comparator.json   # the headline against its challenge
lake exe kraken_asl_diff 1 3000
python3 bugfinders/KrakenASL/translate/check-encodings.py --seed 1 --count 4000
python3 bugfinders/KrakenASL/translate/negative-controls.py   # after a change to Statement.lean or Scope.lean
```

`.github/workflows/kraken_asl.yml` runs these and the rest of the evidence (`README.md`,
"Testing").
