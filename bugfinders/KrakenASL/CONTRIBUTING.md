# Working with KrakenASL

Four guides:

- [reviewing a pull request](#reviewing-a-pull-request-that-touches-krakenasl) that touches
  KrakenASL, for a person;
- [checking a Kraken PR that adds an instruction](#checking-a-kraken-pr-that-adds-an-instruction),
  which also says what such a PR must change in KrakenASL;
- [reviewing a Kraken PR that changes an instruction in
  scope](#reviewing-a-kraken-pull-request-that-changes-an-instruction-in-scope), which the
  workflow does not check;
- [connecting an instruction](#connecting-an-instruction-after-its-kraken-version-lands) to Arm's
  spec once the Kraken change has landed.

The second and the last are written for a person or an agent.
Commands run from the repository root, after `translate/prepare.py` (`README.md`, "Building").

## Reviewing a pull request that touches KrakenASL

Most often this is a Kraken change that renames, generalizes or adds an instruction and carries
KrakenASL along.
The proofs need no reading: Lean checks them.
What needs a person is three questions, in this order:

1. Is the KrakenASL check green?
2. Did the claim get smaller, and if so, is that acceptable?
3. Did the checks themselves change?

### 1. Is the check green?

The `KrakenASL` workflow runs on pull requests that change `bugfinders/KrakenASL/`.
Green means:

- every theorem is proved against the pull request's Kraken, from Lean's standard axioms only
  (`Axioms.lean`, `lake comparator`), with no raised limits (`check-limits.py`) and no catch-all
  arm in `Scope.lean` (`check-scope.py`);
- the headline, the scope ledger's theorems and the dead shapes' theorems are still the statements
  in `bugfinders/KrakenASLChallenge.lean`;
- the translation against `aslref` (`difftest.py`), Kraken against the spec (`kraken_asl_diff`),
  both against QEMU (`hw-diff.py --qemu`) and the encoder against GNU as and clang
  (`check-encodings.py`) pass with seeds 1, 2 and 3;
- the checks on the translation pass: the register-family fields (`famcheck.py`), the recursion
  limits (`check-recurselimit.py`), the feature rule the statement assumes (`featrule.py`), the
  features each class needs (`check-features.py`), the generated `NR` lemmas (`gen-noretired.py
  --check`) and the decode constraints (`check-constraints.py`);
- every negative control still applies (`negative-controls.py --list`; the controls themselves
  are not run);
- the checked-in hardware tests are what the generator makes, the session tooling works under QEMU
  (`hw-session.sh check`, `selftest`), and the `kvm` step's guest passes under QEMU's TCG.

The proofs cover every instruction in scope.
The tests are samples, and see only what their seed draws (see "New encoder words" below).

If it is red, look at the failing step before the diff.
A pull request that changes only `Kraken/` does not run the workflow, so it can break KrakenASL on
main unseen.
The nightly run then opens an issue labelled `kraken-asl-nightly`, and until that is fixed every
later pull request that touches KrakenASL fails in the same way.
A failure of `check_coverage`, or a missing case of `Instr.knownGap`, `Instr.deadShape` or
`Instr.literalOnly`, that names a constructor the pull request does not add is that case.

### 2. Did the claim get smaller?

Read the diff of these files.
In most pull requests the first two have no diff and the others a few lines:

```sh
git diff main... -- bugfinders/KrakenASLChallenge.lean \
  bugfinders/KrakenASL/{Statement,Features,Scope,Coverage,Encodable,Step}.lean \
  bugfinders/KrakenASL/Asl \
  bugfinders/KrakenASL/translate/{asl,ocaml,prepare.py,encodings.py} \
  bugfinders/KrakenASL/translate/{roots,extra-roots,cuts,replaced}.txt
```

- **`bugfinders/KrakenASLChallenge.lean`, `Statement.lean`: the statement itself.**
  A diff here is a new assumption (a clause of `Inv` or `Rel`, or a condition of `SoundFor` or
  `CompleteFor` such as `Low`, or an instance of `CompletePre`), an instruction left without a
  theorem
  (`Instr.excluded`, `Instr.unpredictable`), or one claimed sound only (`imprecise`).
  It is rare, and needs a `GAPS.md` entry with evidence and a person's agreement.
  A new assumption also needs a negative control (`RATCHET.md`, "Negative controls") where one can
  show that a proof uses it.
  Only the rows of the `Inv` clause table are checked mechanically: `negative-controls.py --list`
  (run by CI) reports each row with no control, and each control that no longer applies.
  For `Rel`, `Low` and `CompletePre`, check by hand that the diff brings its control.
  CI does not run the controls, so for any diff here run those of the clauses it touches:
  `python3 bugfinders/KrakenASL/translate/negative-controls.py --only REGEX`, where `REGEX` matches
  the control names that `--list` prints next to their clauses.
- **`Features.lean`: the processor features an encoding's class needs** (`Cls.requires`).
  More features is a weaker soundness theorem.
  A new entry needs the class's decode to test that feature before an Undefined Instruction
  exception (`translate/check-features.py` compares the two), and a witness in `features_needed`
  that soundness fails without it.
- **`Scope.lean`: the shapes no theorem covers, by name** (`Instr.knownGap` and its helpers).
  The build proves the list exact (`scope_total`, `knownGap_not_inScope`), so every shape that
  leaves the claim shows up here, with its kind in its docstring (`Scope.lean`, "The ledger").
  - A new **gap** is an instruction the toolchain encodes that is not proved yet.
    Ask whether that is acceptable for now, and whether a follow-up is planned.
  - A new **no encoding** arm is a shape A64 has no instruction word for.
    Ask whether that is true: GNU as and clang should reject Kraken's text for it.
  - A new **by design** arm is a shape the assembler turns into more than an instruction word.
    Ask whether that is so.
  - A new arm of `Instr.deadShape` is a shape in scope that the encoder rejects at every
    placement.
    The build proves that list exact for literal constants (`deadShape_not_encodable`,
    `encodable_of_not_deadShape`), so it follows `Instr.isEncodable`.
- **`Coverage.lean`: one label for each constructor** (`opCoverage`).
  A label that goes down (`.proved` to `.partial` or `.gap`) is coverage lost, and should match the
  change in `Scope.lean`.
- **`Encodable.lean`: what the encoder accepts** (`Instr.inScope`, `Instr.isEncodable`).
  The headline says nothing elsewhere.
  A narrowing of `Instr.inScope` must appear in `Scope.lean` too (`knownGap_eq` fails otherwise).
  A narrowing of `Instr.isEncodable` is checked against the assemblers, on the instructions the
  test draws: `check-encodings.py` fails if an assembler accepts an instruction the encoder
  rejects, unless it falls in a named category (`ACCEPTED_UNENCODED`; `RATCHET.md`, "Assembler
  forms with no encoding").
  A new category there is a narrowing too.
- **`Step.lean`, `Asl/`, `translate/asl/`, `translate/ocaml/`, `translate/prepare.py`,
  `translate/encodings.py`, `translate/*.txt`: the spec model.**
  That is the step glue, the spec's monad and memory and ASL's values, the replacement and
  interface ASL, the translator, and its lists of classes, extra roots, cuts and replacements.
  A rename on Kraken's side should not touch them; `TRUST.md` says what each is trusted for.

Then check that the prose says the same.
`GAPS.md` (its index lists every mechanism by which the claim is less than "Kraken equals Arm's
spec"), `RATCHET.md` ("Four lists", "Current state") and `TRUST.md` should agree with the Lean diff.
A new arm of `Instr.knownGap` or `Instr.excluded` has one new list item in `GAPS.md`'s index.
Where prose and Lean differ, the Lean is right and the prose needs fixing.

**New encoder words.**
The proofs show that each word of `encode` (`Encode.lean`) behaves as Kraken says the instruction
does, and `decode_covered` that Arm's XML decodes it only to classes proved for it.
They do not show that it is the word an assembler makes of Kraken's text: a wrong word that behaves
the same would pass every proof (`TRUST.md`, "Encoder").
What checks that is `check-encodings.py`, against GNU as and clang, on the instructions its seed
draws.
It fails unless every class the encoder emits is compared at least once (`NOT COMPARED`), so a new
class is reached with any seed; a new form of an existing class only if the seed draws it.
So when a pull request changes `Encode.lean`, confirm that the encoder check reached the new forms.
`kraken_asl_diff asm` prints the instructions it gets:

```sh
lake exe kraken_asl_diff asm 7 4000 | grep '"asm":"ldp'   # what check-encodings.py --seed 7 gets
python3 bugfinders/KrakenASL/translate/check-encodings.py --seed 7 --count 4000   # 0 failures
```

If a seed does not draw the new form, try others: seeds 1 to 3, the ones CI uses, may not.
The nightly run uses a different seed each day for the same reason.

### 3. Did the checks change?

The other scripts of `translate/` (`check-encodings.py`, `difftest.py`, `hw-diff.py`,
`check-scope.py`, `check-limits.py`, ...), `Axioms.lean`, `comparator.json` and
`.github/workflows/kraken_asl.yml`: a change to these changes what a green run means.
`comparator.json` names the theorems compared with the challenge: one dropped from it is no longer
checked.

### What needs no review

`Proofs/`, `Diff/` (the test generator), and the arms of `encode` in `Encode.lean` once the encoder
check has reached them.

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

   The build also fails, naming the constructor, at the other matches of `Scope.lean` with no
   catch-all arm. For a `.gap` constructor the places are:
   - `Coverage.lean`: its entry in `opCoverage`, with no witness in `provedWitnesses`;
   - `Scope.lean`: an arm of `Instr.knownGap` with its reason, and arms of `Instr.deadShape`
     (outside the scope its value says nothing) and `Instr.literalOnly`;
   - `GAPS.md`: for a gap, its entry, and one list item in the index, under "Out of scope".

   Nothing else should change: no `Statement.lean`, no `Encode.lean` or `Encodable.lean`, no
   `translate/`. `Instr.inScope` and `encode` end in catch-all arms, so the constructor is out of
   scope, and the headline needs no new case: it holds there vacuously (`matches_of_not_inScope`).

   So a Kraken PR that adds a constructor breaks KrakenASL's build at the ledger until the
   constructor is classified. There are two ways to land it:
   - the classification (the `.gap` entry, the arms of `Instr.knownGap`, `Instr.deadShape` and
     `Instr.literalOnly`, the `GAPS.md` entry) is part of the Kraken PR itself; or
   - where the Kraken PR must not touch `bugfinders/`, a KrakenASL follow-up PR with the
     classification is prepared before the Kraken PR merges, and merged right after it. Between
     the two merges KrakenASL is red on main, and the nightly issue is expected.
2. **Existing claims still hold.** The build re-proves every theorem against the changed Kraken; a
   proof that breaks means the PR changed the semantics of an instruction already proved. Read
   which theorem failed: it is either a Kraken regression or a deliberate change that needs the
   proof updated. `Axioms.lean`, part of the build, fails if a theorem now depends on more than
   Lean's standard axioms. Then run the checks:
   ```sh
   lake exe kraken_asl_diff 1 2000                                            # 0 disagreements
   python3 bugfinders/KrakenASL/translate/check-encodings.py --seed 1 --count 4000   # 0 failures
   python3 bugfinders/KrakenASL/translate/check-scope.py --self-test
   python3 bugfinders/KrakenASL/translate/check-limits.py --self-test
   lake comparator --config bugfinders/KrakenASL/comparator.json              # "Your solution is okay!"
   ```
3. **The new instruction against the spec, before any proof.** The differential test runs only
   what the encoder accepts, so testing the new instruction means connecting it as far as step 3
   of the last guide (translate its class, encode it, add a generator branch), with it listed in
   `Instr.excluded` until it is proved (`kraken_matches_asl` fails otherwise). `lake exe
   kraken_asl_diff` then runs Kraken's semantics against the spec on random states, and
   `translate/hw-diff.py --qemu` against QEMU. A disagreement where Kraken claims something the
   spec does not allow is a bug in the PR (or, after checking, in the spec: `RATCHET.md`,
   "Disagreement with hardware"). Kraken faulting where some configuration of the processor does
   not is a case of `CompletePre`; Kraken leaving undetermined something the spec determines is
   acceptable only with a reason, as an `imprecise` entry (last guide, "Prove it").
4. **What to look for when reading the result.** The headline is `kraken_matches_asl`
   (`Proofs/Headline.lean`); it holds vacuously outside `Instr.inScope`/`Instr.isEncodable`, so a
   change to those (`Encodable.lean`) changes what is claimed, as does a change to `Instr.excluded`
   or to the ledger `Instr.knownGap`. Any change to `Statement.lean`, `Step.lean`, `Asl/Env.lean`,
   `Asl/Runtime.lean`, the translator (`translate/ocaml/`, `translate/asl/`), `Encode.lean`,
   `Encodable.lean` or
   `imprecise` changes what the theorems mean: each needs an entry in `TRUST.md` or `GAPS.md` with
   evidence. An `imprecise` entry needs a comment naming what Kraken leaves undefined and the
   Kraken change that would remove it. A new assumption in `Statement.lean` needs a `GAPS.md` entry,
   review by a person, and a negative control (`RATCHET.md`, "Negative controls") where one can show
   that a proof uses it; a new row of the `Inv` clause table without one is reported by
   `negative-controls.py --list`.
5. **The headline against its challenge.** A change to the headline's statement must be made in
   `bugfinders/KrakenASLChallenge.lean` too, by hand, and reviewed there: `lake comparator` fails
   until the two agree. That file is the independent copy a reader checks the proof against, so
   updating it is the deliberate step that makes a change to what is claimed visible. A change to a
   definition the statement uses needs no edit there (both sides import it), but changes the trusted
   base (`TRUST.md`, "The trusted base"). The challenge must import only `KrakenASL.Statement` and
   `KrakenASL.Scope`, never a proof file, and nothing may import the challenge. The same holds for
   the ledger's theorems `scope_total` and `knownGap_not_inScope`, which the challenge states too:
   a change to `Instr.knownGap` is a change to what is claimed.

## Reviewing a Kraken pull request that changes an instruction in scope

The workflow does not run on a pull request that changes only `Kraken/`, as KrakenSDM's does not.
Such a pull request can still break a proof: the build re-proves every instruction in scope
against Kraken's semantics.
To check it, run at the pull request's head:

```sh
opam exec -- python3 bugfinders/KrakenASL/translate/prepare.py
lake build KrakenASL kraken_asl_run kraken_asl_diff    # about 20 min; includes Axioms.lean
lake comparator --config bugfinders/KrakenASL/comparator.json   # about 20 min
lake exe kraken_asl_diff 1 2000                        # the tests take a few minutes
python3 bugfinders/KrakenASL/translate/check-encodings.py --seed 1 --count 4000
python3 bugfinders/KrakenASL/translate/hw-diff.py --qemu --seed 1 --count 800 --min-per-class 4
```

For a branch of this repository, dispatching the workflow on it (`workflow_dispatch`) runs all of
CI instead.

A failure in the build names a theorem; the first one that fails names the instruction whose
Kraken semantics changed.
It is either a Kraken regression or a deliberate change that needs the proof updated.
The claim may shrink only through `Instr.excluded`, `Instr.knownGap`, `imprecise` or an instance
of `CompletePre`, and each of these is a diff to `Statement.lean` or `Scope.lean`, visible in
review (first guide, "Did the claim get smaller?").

Who fixes a broken proof, and whether a red KrakenASL blocks the Kraken pull request, is for the
maintainers to decide.
Until they do, the signal is the nightly run's issue (`kraken-asl-nightly`).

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
- After `lake build kraken_asl_run`,
  `opam exec -- python3 bugfinders/KrakenASL/translate/difftest.py --seed 1 --per-class 5 --step`
  checks the translated class against Arm's reference interpreter (`translate/README.md`).
- `python3 bugfinders/KrakenASL/translate/gen-noretired.py --check` fails if the new slice changes
  what the memory check and the stack alignment fault call, or the order of `Generated/Spec.lean`.
  `Proofs/NoRetired.lean` then no longer matches its generator: run `gen-noretired.py` without
  `--check`, rebuild, and commit the file (`translate/README.md`, "Our ASL").
- `python3 bugfinders/KrakenASL/translate/check-features.py` fails if the class's decode tests a
  processor feature before an Undefined Instruction exception and `Cls.requires` does not list it.
  That is handled in step 4 ("Features").

### 2. Encode it

- In `Encode.lean`: a word builder, the arm of `encode` and the class in `encoderClasses`; in
  `Encodable.lean`, arms of `Instr.inScope` and `Instr.isEncodable`. Encode only the words GNU as
  and clang emit for Kraken's printed text: the encoder is checked against them, so an extra
  encoding is a failure.
- Update the arm of `Instr.knownGap` (`Scope.lean`): the shapes now in scope leave the ledger
  (`knownGap_eq` fails until they do), and the constructor's label in `opCoverage` leaves `.gap`.
- In `Proofs/Decode.lean`: the class's case of `encode_classes`, and its cases of
  `decode_covered` and `decode_unique_of_ne_nop` (the word against every encoding in Arm's XML,
  following `instr_dsb_encodings_ok`). `encoderClasses_count` pins the number of classes; update it,
  its docstring, and the other places that cite the count: `README.md`, `RATCHET.md`,
  `translate/README.md` (the class count, and the calibration's 274 tests, twice the count),
  `ASL_FINDINGS.md` (the definition of "the slice"), the comment on the hardware tests in
  `Diff/Kraken.lean`, and the calibration's count of tests in `translate/hw-session.py` (274).

### 3. Generate and test it

- Add a case to `rndInstr` (`Diff/Kraken.lean`), one class per case, and raise its count of
  cases (the hardware mode cycles through them).
- `python3 bugfinders/KrakenASL/translate/check-encodings.py --seed 1 --count 4000` must report 0
  failures, and must compare the new class at least once. An instruction an assembler accepts and
  the encoder rejects fails it unless it falls in a named category (`ACCEPTED_UNENCODED`, computed
  by `unencodedWhy` from the instruction); `RATCHET.md`, "Assembler forms with no encoding", lists
  them.
- `lake exe kraken_asl_diff 1 2000` must report no disagreement; try a few seeds. Then
  `python3 bugfinders/KrakenASL/translate/hw-diff.py --qemu --seed 1 --count 800 --min-per-class 4`,
  and `bash bugfinders/KrakenASL/translate/hw-session.sh export` to regenerate the checked-in
  hardware tests (`hw-session.sh check` fails until it is run).

### 4. Prove it

- For each shape, prove `MatchesASL` in a file of `Proofs/`, one per instruction family. The
  closest existing family is the best template: `Proofs/Carry.lean` for a small register
  instruction, `Proofs/LdUr.lean` for loads and stores, `Proofs/Dsb.lean` for a barrier.
  No template exists yet for a class that needs a processor feature, or for an acquire or release
  access: the first such class (`LDAPR`, which needs FEAT_LRCPC, is the likely one) brings the
  first case of `features_needed` and its negative control (below, "Features").
- Add the constructor's case to `kraken_matches_asl` (`Proofs/Headline.lean`), and remove its
  temporary `Instr.excluded` entry, if it had one. A shape that cannot be proved because Kraken is
  unsound there goes in `Instr.excluded` (`Statement.lean`), which needs a `GAPS.md` entry, a
  Kraken issue, a proof that Kraken is unsound there (as `unpredictable_justified`), and review by
  a person.
- Set the constructor to `.proved` in `opCoverage` (`Coverage.lean`), or `.partial` if a shape
  the toolchain encodes stays out of scope with its reason in `Instr.knownGap`, and add one of its
  instructions to `provedWitnesses`: the build fails on such a label without a witness that is in
  scope, encodable and not excluded (`witnesses_ok`). Add it to `RATCHET.md`, "Current state".
- **Features.** If `check-features.py` fails because the class's decode needs a feature, add the
  class to `Cls.requires` (`Features.lean`) and prove its case of `features_needed`: a state
  without the feature where Kraken runs on and every behaviour of the spec is an Undefined
  Instruction exception.
  The build fails until that case is proved.
  Add a negative control: the class's soundness proof failing without the entry.
  This is a change to the statement: it needs the owner's approval (`GAPS.md`, GAP-15).
- **Kraken stricter than the processor.** If completeness fails only in states where Kraken faults
  and some configuration of the processor does not (SP alignment; the alignment of an acquire,
  release or atomic access), the remedy is an instance of `CompletePre` (`Statement.lean`).
  For a new load or store through SP, add it to `Instr.spBase`: it ends in a catch-all arm, so the
  build does not ask for it.
  Otherwise add a new instance to `CompletePre`, with its `GAPS.md` entry and Kraken issue, its
  case of `completePre_needed`, and a negative control.
  If the instance constrains Kraken's state, such as the alignment of an address, `Satisfiable`
  (`witness_ok`) must be restated: it asks, for every Kraken state, for one spec state that meets
  `CompletePre` of every instruction at once, and no choice of the spec state aligns an address
  of the Kraken state.
  That is a change to the statement and to the challenge, and needs the owner's approval.
- If completeness still fails, and only because Kraken leaves undetermined something the spec
  determines, add an `imprecise` entry with its reason and a Kraken issue, rather than weakening
  anything else (`RATCHET.md`).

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
T=bugfinders/KrakenASL/translate
python3 $T/check-scope.py --self-test
python3 $T/check-limits.py --self-test
opam exec -- python3 $T/prepare.py
python3 $T/check-limits.py
python3 $T/negative-controls.py --list
opam exec -- python3 $T/famcheck.py
opam exec -- python3 $T/check-recurselimit.py
python3 $T/featrule.py --self-test
python3 $T/check-features.py --self-test
lake build KrakenASL kraken_asl_run kraken_asl_diff krakenrunner_aarch64   # includes Axioms.lean
lake comparator --config bugfinders/KrakenASL/comparator.json   # the headline against its challenge
opam exec -- python3 $T/difftest.py --seed 1 --per-class 5
opam exec -- python3 $T/difftest.py --seed 1 --per-class 5 --step
python3 $T/check-encodings.py --seed 1 --count 4000
python3 $T/gen-noretired.py --check
python3 $T/check-constraints.py
lake exe kraken_asl_diff 1 2000
KRAKEN_ASL_FUZZ="1 2000" LEAN_ABORT_ON_PANIC=1 lake env lean $T/fuzz-feed.lean   # on Kraken's fuzzer's instructions
python3 $T/check-encodings.py --source fuzz --seed 1 --count 2000
python3 $T/hw-diff.py --qemu --seed 1 --count 800 --min-per-class 4
bash $T/hw-session.sh check
bash $T/hw-session.sh selftest
python3 $T/negative-controls.py   # or --only REGEX; after a change to Statement.lean or Scope.lean
```

`.github/workflows/kraken_asl.yml` runs these except the negative controls' builds, with seeds 1,
2 and 3, and also: `difftest.py` on `NOP`'s word (`--word d503201f`) and in the configurations
`--config depth2` and `depth3`, and the `kvm` step's guest under QEMU's TCG (`README.md`,
"Testing").
