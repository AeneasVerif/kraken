# Working with KrakenSDM

Three guides:

- [reviewing a pull request](#reviewing-a-pull-request-that-touches-krakensdm) that touches
  KrakenSDM, for a person;
- [checking a Kraken PR that adds an instruction](#checking-a-kraken-pr-that-adds-an-instruction),
  which also says what such a PR must change in KrakenSDM;
- [connecting an instruction](#connecting-an-instruction-after-its-kraken-version-lands) to Intel's
  spec once the Kraken change has landed.

The last two are written for a person or an agent.
Commands run from the repository root, after the build steps in `README.md`.

## Reviewing a pull request that touches KrakenSDM

Most often this is a Kraken change that renames, generalizes or adds an instruction and carries
KrakenSDM along.
The proofs need no reading: Lean checks them.
What needs a person is three questions, in this order:

1. Is the KrakenSDM check green?
2. Did the claim get smaller, and if so, is that acceptable?
3. Did the checks themselves change?

### 1. Is the check green?

The `KrakenSDM` workflow runs on pull requests that change `bugfinders/KrakenSDM/`.
At the time of writing it is not a required check.
Green means:

- every theorem is proved against the pull request's Kraken, from Lean's standard axioms only
  (`Axioms.lean`, `lake comparator`), with no raised limits (`check-limits.py`);
- the headline and the scope ledger are still the statements in
  `bugfinders/KrakenSDMChallenge.lean`;
- the differential test and the encoder check pass with seed 1.

The proofs cover every instruction in scope.
The two tests are samples, and see only what their seed draws (see "New encoder rows" below).

If it is red, look at the failing step before the diff.
A pull request that changes only `Kraken/` does not run the workflow, so it can break KrakenSDM on
main unseen.
The nightly run then opens an issue labelled `kraken-sdm-nightly`, and until that is fixed every
later pull request that touches KrakenSDM fails in the same way.
A failure of `check_coverage` or `witnesses_ok` that names a constructor the pull request does not
add is that case.

### 2. Did the claim get smaller?

Read the diff of these files.
In most pull requests the first two have no diff and the others a few lines:

```sh
git diff main... -- bugfinders/KrakenSDMChallenge.lean \
  bugfinders/KrakenSDM/{Statement,Scope,Coverage,Encodable,Features,Env,Isa}.lean \
  bugfinders/KrakenSDM/translate bugfinders/KrakenSDM/interim
```

- **`bugfinders/KrakenSDMChallenge.lean`, `Statement.lean`: the statement itself.**
  A diff here is a new assumption (`Inv`, `Rel`, `SoundFor`), an instruction left without a theorem
  (`Instr.excluded`), or one claimed sound only (`imprecise`).
  It is rare, and needs a `GAPS.md` entry with evidence and a person's agreement.
- **`Scope.lean`: the shapes no theorem covers, by name** (`Instr.knownGap` and its parts).
  The build proves the list exact (`scope_total`), so every shape that leaves the claim shows up
  here.
  - A new arm of `unmapped` is an instruction that exists and is not proved yet.
    Ask whether that is acceptable for now, and whether a follow-up is planned.
  - A new arm of `noLane`, `noWidth` or `noOperands` is a shape with no encoding.
    Ask whether it is true that no such instruction exists.
- **`Coverage.lean`: one label for each constructor** (`opCoverage`, `avxCoverage`).
  A label that goes down (`.proved` to `.partial`, `.tested` or `.unmapped`) is coverage lost, and
  should match the change in `Scope.lean`.
- **`Encodable.lean`: what the encoder accepts** (`inScope`, `isEncodable`).
  The headline says nothing elsewhere.
  A narrowing of `inScope` must appear in `Scope.lean` too.
  A narrowing of `isEncodable` is checked against the assembler, on the instructions the test
  draws: `check-encodings.py` fails if the assembler encodes an instruction the encoder rejects.
  The one exception is an instruction `Scope.lean` lists as `unmapped`, which is counted as
  "left out".
- **`Features.lean`: the processor features an instruction assumes.**
  More features is a weaker theorem.
- **`Env.lean`, `Isa.lean`, `translate/`, `interim/`: the spec model.**
  That is the hand-written environment, the translator and its list of forms.
  A rename on Kraken's side should not touch them; `TRUST.md` says what each is trusted for.

Then check that the prose says the same.
`GAPS.md` (its index lists every mechanism by which the claim is less than "Kraken equals the
SDM"), `RATCHET.md` ("Not proved, and why") and `TRUST.md` should agree with the Lean diff.
A new `unmapped`, `noLane`, `noWidth` or `noOperands` arm has one new list item in `GAPS.md`, under "Not mapped".
Where prose and Lean differ, the Lean is right and the prose needs fixing.

**New encoder rows.**
The proofs do not show that a row's bytes are the instruction's.
A row that pairs an instruction with the wrong form can still be proved when the two forms compute
the same thing: `vpternlogd` and `vpternlogq` differ only in `EVEX.W` when nothing is masked.
What checks the bytes is `check-encodings.py`, against GNU as, and only on the instructions its
seed draws.
So when a pull request adds rows to `Encode.lean`, confirm that both tests reached them.
Each prints what it drew:

```sh
lake exe kraken_sdm_diff 7 3000 | grep VPTERNLOGQ             # forms run, each with "0 bad"
lake exe kraken_sdm_diff encodings 7 3000 | grep vpternlogq   # instructions the encoder check gets
python3 bugfinders/KrakenSDM/tool/check-encodings.py 7 3000   # 0 failures, 0 not covered
```

The two tests draw different instructions for the same seed.
If a seed does not draw the new instruction, try others: seed 1, the one CI uses, may not.
The nightly run uses a different seed each day for the same reason.

### 3. Did the checks change?

`tool/`, `Axioms.lean`, `comparator.json` and `.github/workflows/kraken_sdm.yml`: a change to these
changes what a green run means.

### What needs no review

`Proofs/`, `Diff.lean` (the test generator), and the rows of `Encode.lean` once the tests have
reached them.

### An example

[kraken#422](https://github.com/AeneasVerif/kraken/pull/422) gave `vpternlog` a lane width, where
Kraken had only `vpternlogd` before.
The command in step 2 showed four files, 24 lines added and 21 removed:

- No change to the statement, the challenge or the spec model.
- `Scope.lean`: `vpternlog .W64` (`vpternlogq`) joined `unmapped`, a real instruction not proved
  yet.
  `.W8` and `.W16` joined `noLane`, which is right, since there is no `vpternlogb` or `vpternlogw`.
- `Coverage.lean`: `vpternlog` went from `.proved` to `.partial`.
- `Encodable.lean`, `Features.lean`: followed the rename, doubleword lanes only.

So `vpternlogd` stayed proved as before, and nothing was claimed about `vpternlogq` until a
follow-up proved it.
That is an honest state, and fine to merge.

## Checking a Kraken PR that adds an instruction

KrakenSDM cannot prove a new instruction in the PR itself, but it can say whether the PR's
semantics agree with the spec model, and it forces the new constructor to be classified.

1. **Build.** `lake build KrakenSDM kraken_sdm_diff`. A new constructor of `Operation` or
   `AvxOperation` fails `check_coverage` (`Coverage.lean`) until it has an entry in `opCoverage` or
   `avxCoverage`. In the PR, `.unmapped` is the honest entry (or `.noSpec` if Intel publishes no
   form for it, or `.directive` if it is not an instruction).
   The build then names, one at a time, the other places that enumerate constructors. For an
   `.unmapped` constructor they are:
   - `Scope.lean`: an arm of `Operation.unmapped` or `AvxOperation.unmapped` (without it
     `scope_total` fails: the instruction has no encoder rows, so it is out of scope, and the
     ledger must say why), and its memory operands in `memOperands` and `mem32?`;
   - `Features.lean`: an arm of `features`, with the other instructions of its encoding (legacy,
     VEX or EVEX);
   - `Encode.lean`: an arm of `AvxOperation.vex` or `Operation.vex`, if it is a VEX or EVEX
     instruction;
   - `Proofs/DecodeRun.lean`: for a legacy instruction, a case of `rows_ok64_regular` or
     `rows_ok64_avx` saying it has no rows;
   - `GAPS.md`: one list item in the index, under "Not mapped", "Not connected yet".

   Nothing else should change: no `Statement.lean`, no `translate/`, no new rows. A constructor
   that only gains a parameter (a lane width, say) keeps its old shapes proved, lists the new ones
   in `Scope.lean`, and becomes `.partial`
   ([kraken#422](https://github.com/AeneasVerif/kraken/pull/422) is an example).
2. **Existing claims still hold.** The build re-proves every theorem against the changed Kraken; a
   proof that breaks means the PR changed the semantics of an instruction already proved. Read
   which theorem failed: it is either a Kraken regression or a deliberate change that needs the
   proof updated. Then run the checks:
   ```sh
   lake env lean bugfinders/KrakenSDM/Axioms.lean                               # still only the standard axioms
   LEAN_ABORT_ON_PANIC=1 lake exe kraken_sdm_diff 63 3000                       # 0 UNSOUND, SPEC-FAIL, INCOMPLETE, OVERCLAIMED
   python3 bugfinders/KrakenSDM/tool/check-encodings.py 63 3000                 # 0 failures
   KRAKEN_SDM_FUZZ="63 3000" LEAN_ABORT_ON_PANIC=1 lake env lean bugfinders/KrakenSDM/tool/fuzz-feed.lean   # as above
   python3 bugfinders/KrakenSDM/tool/check-encodings.py --source fuzz 63 3000   # 0 failures
   python3 bugfinders/KrakenSDM/tool/check-limits.py
   ```
3. **The new instruction against the spec, before any proof.** Map it far enough to be
   differentially tested: steps 1 to 3 of the next guide (translate the spec's form, add encoder
   rows, add a generator branch), with the constructor `.tested` and, until it is proved, listed in
   `Instr.excluded` (`proved_of_encodable` fails otherwise). The differential test then runs
   Kraken's semantics against the spec model on random states. `UNSOUND` means Kraken claims
   something the spec does not allow: a bug in the PR (or, after checking, in the spec, then an
   errata override, `RATCHET.md`). `INCOMPLETE` or "Kraken-only fault" means Kraken is less precise
   than the spec: acceptable only with a reason, as an `imprecise` entry. Run several seeds, with
   both generators (`bugfinders/KrakenSDM/tool/fuzz-feed.lean` runs the same test on Kraken's
   fuzzer's instructions, which reach the new constructor with any operands); each sees only what it
   draws (`RATCHET.md`, "Current state").
4. **What to look for when reading the result.** The headline is `kraken_matches_sdm`
   (`Proofs/Headline.lean`); it holds vacuously outside `Instr.inScope`/`Instr.isEncodable`, so a
   change to those (`Encodable.lean`) changes what is claimed, as does a change to
   `Instr.excluded`. Any change to `Statement.lean`, `Env.lean`,
   `Isa.lean`, `manifest.py`, `Encode.lean`'s trusted parts or `imprecise` changes what the
   theorems mean: each needs an entry in `TRUST.md` or `GAPS.md` with evidence (`GAPS.md`, the
   index at the top, lists every mechanism). An `imprecise` entry needs a comment naming what
   Kraken leaves undefined and the Kraken change that would remove it. A new `Inv`/`Rel` clause or
   `SoundFor` hypothesis needs a `GAPS.md` entry and review by a person.
5. **The headline against its challenge.** A change to the headline's statement must be made in
   `bugfinders/KrakenSDMChallenge.lean` too, by hand, and reviewed there: `lake comparator` fails
   until the two agree. That file is the independent copy a reader checks the proof against, so
   updating it is the deliberate step that makes a change to what is claimed visible. A change to a
   definition the statement uses needs no edit there (both sides import it), but changes the trusted
   base (`TRUST.md`, "The trusted base"). The challenge must import only `KrakenSDM.Statement` and
   `KrakenSDM.Scope`, never a proof file, and nothing may import the challenge. The same holds for
   the ledger's theorems `scope_total` and `knownGap_not_inScope`, which the challenge states too:
   a change to `Instr.knownGap` is a change to what is claimed.

## Connecting an instruction after its Kraken version lands

The headline `kraken_matches_sdm` (`Proofs/Headline.lean`) covers every instruction the encoder
accepts, except `Instr.excluded`; its proof, `proved_of_encodable`, needs each of them to be in
`Instr.proved`, with a `MatchesSDM` and `Placeable` theorem. So once the encoder accepts a new
instruction (step 2), the build fails until its shapes are proved (step 4). To test it before it is
proved, list the constructor in `Instr.excluded` on the working branch; such an entry does not land
without a `GAPS.md` entry and review by a person. The goal for each constructor is `.proved`. Work
in this order, and keep the checks green after each step.

### 1. Translate the spec's form

- Add the instruction's XML file (`bugfinders/KrakenSDM/tool/sdm/data/instruction/*.xml`) to
  `SPIKE_FILES` in `translate/generate.py`. If Intel publishes no form at the pinned release, write
  an interim spec in `bugfinders/KrakenSDM/interim/` from the SDM PDF and add it to `INTERIM_FILES`
  (`TRUST.md`, "Interim specs"); generation fails once Intel publishes the form, so the interim file
  is then deleted.
- Run `python3 bugfinders/KrakenSDM/translate/generate.py` and `lake build KrakenSDM`. If the form
  uses a name the environment lacks, add it to `translate/manifest.py` and `Env.lean` or `Isa.lean`,
  as a faithful model with a comment, and add a line to `TRUST.md`. Never model a spec function more
  loosely than the spec, nor make one fail-free where the spec can fault. New architectural state,
  floating point or memory behaviour is a modelling decision for a person, not part of a mapping.
- A processor feature the form checks (`CPUID`, `XCR0`) becomes a field of `Features` with an `Inv`
  clause and an `Instr.features` arm, following `sha`, `adx` and `bmi2` (`Features.lean`, GAP-4).

### 2. Encode it

- Add rows to `rows` (`Encode.lean`), mirroring an existing family, only for the encodings GNU as
  emits: the encoder is checked against the assembler, so an extra encoding is a failure. Add arms
  to `Instr.inScope` and `Instr.isEncodable` (`Encodable.lean`).
- In `Proofs/Encodable.lean`, prove the `*_encodable` lemma (the encoder produces an encoding
  exactly when `inScope` and `isEncodable` hold) and add the case to `encodings_isEmpty_iff`.
- Set the constructor to `.tested` in `opCoverage`/`avxCoverage`.

### 3. Generate and test it

- Add a branch to the differential test's generator (`rndInstr`, `rndEvex` in `Diff.lean`) and
  arms to `AddrExpr.ofInstr` and `withSymbols` if it has a memory operand or a constant. Draw a
  memory operand with `rndAddr`, which produces every shape in scope (base register, no base,
  `rip`), and `placeMemory` aims it into the test's data memory.
- `python3 bugfinders/KrakenSDM/tool/check-encodings.py 63 3000` must report 0 failures and 0
  "assemblable but not covered by the encoder"; `lake exe kraken_sdm_diff 63 3000` must report 0
  `UNSOUND`, `SPEC-FAIL` and `INCOMPLETE`. Try a few seeds, and the same with Kraken's fuzzer as the
  source (`--source fuzz`, `bugfinders/KrakenSDM/tool/fuzz-feed.lean`): its "not covered" lines are
  shapes the encoder does not accept, and either belong in the encoder or are outside the claim
  (`Instr.inScope`). The fuzzer's instructions are normalized first (`normalize` in
  `bugfinders/KrakenSDM/tool/fuzz-feed.lean`): each is replaced by Kraken's parse of its printed
  text when that prints the same, so that the operation and address sizes are those Kraken's parser
  gives.

### 4. Prove it

- For each shape, prove `MatchesSDM` and `Placeable`. The glue in `Proofs/Glue.lean` reduces
  `MatchesSDM` to one spec step: `matches_of_step` (no memory), `matches_of_mem` (a memory read or
  read-modify-write), `matches_of_fault` (a store that faults on both sides or neither), the
  `*Some`/`*All` variants when undefined values are chosen on both sides, `matches_of_faultAll` and
  `matches_of_memFaultAllA` (`Proofs/Div.lean`) when the step may also raise an exception (`div`'s
  #DE), and `matches_of_stepVex`
  (`Proofs/DecodeVex.lean`) and `matches_of_stepEvex` (`Proofs/DecodeEvex.lean`) for VEX and EVEX.
  The closest existing family is the best template: `Proofs/Bswap.lean` for a small register
  instruction, `Proofs/Cmov.lean` for register and memory, `Proofs/Vpaddd.lean` for VEX.
- Add the arms to `opProved` or `avxProved` (`Coverage.lean`), one theorem per constructor in
  `Proofs/Coverage.lean`, and a named case for it in `proved_matches`.
- Last, add the constructor's case to `proved_of_encodable` (`Proofs/Headline.lean`). It shows
  that every shape the encoder accepts is in `Instr.proved`, and so forces each one to be proved;
  remove the constructor's temporary `Instr.excluded` entry, if it had one. A shape that cannot be proved because Kraken is unsound there goes in `Instr.excluded`
  (`Statement.lean`), which needs a `GAPS.md` entry, a Kraken issue, and review by a person.
- Set the constructor to `.proved` once that holds; the differential test also fails with
  `OVERCLAIMED` otherwise; `.partial` instead if a shape the toolchain encodes stays out of scope
  for a reason recorded in `GAPS.md` (as `xchg` with memory, GAP-3). Add one of its proved
  instructions to `provedWitnesses`
  (`Coverage.lean`): the build fails on such a label without a witness that is in scope,
  encodable and in `Instr.proved` (`witnesses_ok`). Remove the constructor from `RATCHET.md`'s
  list of constructors not proved.
- If completeness fails because Kraken is less precise than the spec, add an `imprecise` entry with
  its reason and a Kraken issue, rather than weakening anything else (`RATCHET.md`).

### At a 32-bit address size

An instruction with a memory operand also has a `67` form, at Kraken's `aw = .W32`. `inc`, `dec`,
`neg` and `not` (`Proofs/Unary.lean`, `un32_proved`) are the template. Bring one in like this:

- In `rows`, add `| .regular .W32 w (.op ..) => rows32 <memory operand?> <its rows at 64 bits>`.
- In `Instr.inScope`, add `memInScope32 <memory operand?>`. In `Instr.isEncodable`, add an arm
  equal to the one at 64 bits.
- Add its cases to `rows_ok32` (`rows32_ok`) and to `encodings_isEmpty_iff` (`encodings32_isEmpty`).
- State the memory proofs over the address size, with `(haw : AddrW aw)`:
  - the encoder inversion uses `encode_mem_rowA`;
  - the effective address uses `ea_mem_atNA`, on `Sdm.runAtA`;
  - the form step uses `mi_decodeA`;
  - Kraken's side uses `interp_addrA`, giving the address `memAddrA aw`;
  - the glue uses the `…A` lemmas (`matches_of_memA`, ...).
- A shape outside `memInScope32` has no rows: `matches_of_no_rows`.
- Add the arm to `Instr.proved`, and the cases to `proved_matches` and `proved_of_encodable`.
- Draw the address size with `rndAw` in `rndInstr` (`Diff.lean`).

### When `scope_total` fails

`scope_total` (`Proofs/Scope.lean`) fails when some instruction is neither in `Instr.inScope` nor in
the ledger `Instr.knownGap` (`Scope.lean`); `knownGap_not_inScope` fails when one is in both. This
happens when Kraken adds a constructor or an operand shape, or when `Instr.inScope` changes. First
list the new constructor in `Operation.memOperands` and `Operation.mem32?` (or the `AvxOperation`
ones; they have no catch-all arm, so the build names it). Then either bring the shape into scope
(the steps above), or add it to the ledger with its reason: a line in `Instr.knownGap`, or an arm in
one of its predicates, whose docstring says whether the shape has no encoding, is a gap (with its
`GAPS.md` entry; the constructor is then `.partial` if the toolchain encodes the shape), or is out
by design. The failing case of `knownGap_reg64` and its siblings names the constructor.

### Rules for proofs

- No `sorry`, new axioms, `native_decide` or `bv_decide`; `bugfinders/KrakenSDM/Axioms.lean` checks.
- Never add or raise `maxHeartbeats`, `maxRecDepth` or `synthInstance.maxHeartbeats`, here or in
  `lakefile.toml` (`bugfinders/KrakenSDM/tool/check-limits.py`). Refactor instead: split lemmas,
  state a lemma once for a general width or register class rather than `cases w <;> simp`. Every
  file should also elaborate at a quarter of the heartbeat default:
  `bugfinders/KrakenSDM/tool/headroom/headroom.sh /tmp/hr 50000 512 && python3
  bugfinders/KrakenSDM/tool/headroom/report.py /tmp/hr .`.
- Never put `FormName.run`, `FormName.encoding`, `rows`, `Instr.inScope` or `Instr.isEncodable` in
  a `simp`/`unfold` list: each is a match with one arm per form or constructor, and unfolding it
  gets slower as the development grows. Use `rw [FormName.run_<FORM>]`, `simp [form_encoding]`,
  `simp [instr_eqns]` or the `rows_<ctor>` lemmas (`check-limits.py` rejects the unfolds).
- `Inv` after a step: `hinv.congr rfl rfl` when the step changes neither the fields `Inv` reads nor
  `RFLAGS`; `Rel`: name only the clauses that change, `{ hrel with gpr := ?_, pc := rfl }`.

### Verification before committing

```sh
python3 bugfinders/KrakenSDM/tool/check-limits.py
python3 bugfinders/KrakenSDM/translate/generate.py && python3 bugfinders/KrakenSDM/translate/generate.py --check
lake build KrakenSDM kraken_sdm_diff
lake env lean bugfinders/KrakenSDM/Axioms.lean
lake comparator --config bugfinders/KrakenSDM/comparator.json   # the headline against its challenge
LEAN_ABORT_ON_PANIC=1 lake exe kraken_sdm_diff 63 3000
python3 bugfinders/KrakenSDM/tool/check-encodings.py 63 3000
(cd bugfinders/KrakenSDM/translate && python3 -m unittest test_lowering test_translate)
```

The differential test's summary ends with "of the N placed, K are covered by `proved_matches`";
`K` goes up when a proof lands.
