# The ratchet: completeness, and disagreement with hardware

`KrakenSDM` proves two things about each covered Kraken instruction `i` (definitions in
`Statement.lean`):

- `SoundWrtSDM i`: whatever Kraken proves about `i` holds of every behaviour Intel's spec allows.
- `CompleteWrtSDM i`: Kraken has no behaviour the spec lacks, and does not get stuck where the
  spec runs. Together with soundness, Kraken's semantics of `i` and the spec's are the same up to
  the state relation `Rel`.

Soundness is required of every covered instruction. Completeness is required of every covered
instruction except those listed in `imprecise` (in `Statement.lean`). The per-instruction headline
is

```lean
def MatchesSDM (i : Instr) : Prop :=
  ∀ F : Features, i.features ≤ F → SoundWrtSDM i F ∧ (¬ Imprecise i → CompleteWrtSDM i F)
```

where `F` ranges over the processor features assumed (`Features.lean`, GAP-4). The headline
theorem is `kraken_matches_sdm (i : Instr) (h : i.excluded = false) : MatchesSDM i ∧ Placeable i`
(`Proofs/Headline.lean`); it says something only for instructions the encoder accepts
(`Instr.inScope`, `Instr.isEncodable`), and holds vacuously for the others.

The list exists so that work on soundness never waits on a Kraken change. It is meant
to shrink over time to empty, one instruction at a time. This file says how, and what happens when
real processors disagree with the spec model.

## How the ratchet works

**In Lean.** `imprecise : Instr → Bool` is the list, and `Imprecise i` is `imprecise i = true`.
Removing an entry makes `MatchesSDM` strictly stronger for that instruction, and the build fails
until its completeness proof exists. When the list is empty, `imprecise` is deleted and the
headline becomes `SoundWrtSDM i F ∧ CompleteWrtSDM i F` (for every `F ≥ i.features`).

**In the differential test** (`lake exe kraken_sdm_diff`). Two verdicts are completeness failures:
*imprecise* (Kraken leaves undetermined a state component the spec determines) and *Kraken-only
fault* (Kraken faults or is unimplemented where the spec completes). For an instruction not listed
in `imprecise`, either one is a failure (`INCOMPLETE`), and the run exits nonzero. For a listed
instruction it is expected. A listed instruction that shows no imprecision in a run is reported
("listed in `imprecise` but precise in this run"), so that stale entries are noticed and removed.

**Per instruction.** Entries are independent. Each is closed as below, then removed, after which
the build and the differential test enforce it. No entry blocks any other, and none blocks
soundness work.

**Default.** Completeness costs a few lines per form once the shared lemmas exist, so it is proved
alongside soundness for each new instruction. An instruction is added to the list only when the
proof or the differential test shows a real divergence. The list therefore records findings; it
does not start full.

## How an entry is closed

It depends on why Kraken is weaker than the spec.

| Why Kraken is weaker | How it closes |
|---|---|
| An `unimplemented` path | Implement it in Kraken. |
| Kraken leaves undefined something the spec defines | Tighten Kraken. This cannot invalidate existing Kraken proofs semantically, since they already hold for a superset of outcomes, though proof scripts may need touching up. |
| Real processors differ from the SDM, and Kraken hedges to cover them | Not a Kraken bug, and not a reason for an entry. Amend the spec model instead (next section). |

Each entry in `imprecise` carries a comment saying which of the first two rows applies, what Kraken
leaves undefined or unimplemented, and the Kraken change that would close it. A change of that kind
goes through Kraken's normal review; `KrakenSDM` keeps the entry until it lands.

## Hardware divergence: errata overrides

Sometimes Kraken is deliberately less precise than the SDM because real processors do not all do
what the SDM says. The example known so far is `rep` string instructions at a 32-bit address size
with a zero count: the SDM writes no register, AMD processors clear nothing, older Intel processors
clear the upper half of `RCX`, and recent Intel processors clear the upper halves of `RCX` and the
pointer registers. Tightening Kraken to the SDM would make it wrong on real hardware. (Kraken today
allows only "nothing" and "`RCX` and the pointers", so it is unsound on older Intel processors until
kraken#252; that case is unproved, `GAPS.md`, GAP-14. With a nonzero count the override does nothing,
and `rep32_matches_ecx` (`Proofs/String.lean`) proves `SoundFor` and `CompleteFor` for `rep movs` and
`rep stos` at a 32-bit address size wherever `ECX` is nonzero; it is a standalone theorem, not part of
`Instr.proved`.)

**Scope (decided):** "hardware" means every x86-64 processor Kraken means to be sound on, Intel's
and other vendors' (AMD at least). Kraken's semantics must allow the union of the behaviours seen
on those processors, so an override may have to cover behaviour that no Intel processor shows.

**Decision (taken):** such cases are handled by weakening the spec model at that point, not by
listing the instruction in `imprecise`. An errata override replaces the spec's value by
`UNSPECIFIED` (or by the set of values hardware is seen to produce), so that completeness holds
against the amended model.

Each errata override:

- is the smallest change that covers the observed behaviour: one value, in one function or form;
- needs hardware evidence: a three-way fuzzing result (Kraken, model, hardware) or a documented
  erratum, naming the vendor and processor on which each behaviour was seen;
- is recorded in `TRUST.md` (section "Errata overrides"), next to the other hand-written parts of
  the model, with that evidence;
- is reviewed like any other trusted item: never changed only to make a proof go through.

The cost is a change in what the headline claims: Kraken matches *the SDM as amended by the
documented errata overrides*, not the SDM verbatim. The number of overrides is reported alongside
the other trust metrics. The benefit is that the disagreement is recorded where it actually is,
between the SDM and silicon, rather than as a Kraken shortcoming. It also lets the list reach
empty.

Without hardware evidence, an apparent divergence is treated as a Kraken imprecision (an entry in
`imprecise`) until the evidence exists.

## When hardware and the model disagree

The theorems relate Kraken to a model of Intel's spec. They say nothing about silicon. Hardware
enters through three-way fuzzing: `bugfinders/KrakenSDM/tool/hw-diff.py` runs instructions from the
differential test's generator natively or under Intel SDE and compares each determined component
with what Kraken and the model predict. Results so far (2026-12-04): 1,314 tests on an AMD processor
and 347 under Intel SDE 10.13.1, no disagreement. It does not compare values both Kraken and the
model leave unspecified, and it covers only what the generator produces, which excludes the gaps
(non-canonical branch targets, `RFLAGS.AC` set); those have probes in
`bugfinders/KrakenSDM/tool/hw-probes/` (`GAPS.md`, GAP-1 and GAP-7). No Intel processor has been
tested natively. This section says what is done with a disagreement.

Known disagreements that are not findings about Kraken or the model (2026-12-10):

- **Intel SDE 10.13.1 ignores `67` for a lone base register** (cause 1). In 64-bit mode at a 32-bit
  address size, for `lzcnt`, `tzcnt`, the SHA instructions and EVEX instructions, SDE forms the
  address from the full 64-bit base register when the operand is a base register with no index and a
  zero displacement. If the register's upper half is nonzero, SDE crashes or reads the wrong
  address, so `hw-diff.py --sde` reports a false `KRAKEN!=HW` and `SPEC!=HW` (about one test in
  4,000). Other instructions and operand shapes are correct, and an AMD processor truncates as the
  SDM says. Probe: `bugfinders/KrakenSDM/tool/hw-probes/addr32-base.c`; report and reproducers for
  Intel: `bugfinders/KrakenSDM/tool/hw-probes/sde-67-base/`.
- **Misaligned legacy SHA operands complete on an AMD processor** (open). `sha256msg1`, `sha256msg2`
  and `sha256rnds2` with a memory operand that is not 16-byte aligned complete, where the SDM, the
  model and Kraken raise #GP; `paddd` and `pshufb` fault there as expected. Kraken is stricter than
  this processor, which is not unsound (`hw-diff.py` reports `kraken-stricter`). SDE's own alignment
  checker stops the program, which restates the SDM and is not evidence about silicon. It is cause 4
  if Intel silicon faults, and cause 3 (an SDM error, needing an errata override) if Intel silicon
  also completes. Probe: `bugfinders/KrakenSDM/tool/hw-probes/sha-alignment.c`.
- **On a host without AVX-512**, every EVEX test is a disagreement (the processor raises #UD), which
  is cause 1. Read native results with that in mind, or use `--sde`.

A hardware result that the model allows, including any value where the model says `UNSPECIFIED`,
is agreement. A result the model does not allow has one of four causes. Assume the first until it
is ruled out, and work down:

| Cause | How to tell | What changes |
|---|---|---|
| 1. The test is wrong: the hardware state does not satisfy `Inv` at the instruction's features (`Instr.features`) or `Rel` (for example alignment checking is on, or the instruction is VEX and the machine lacks AVX-512), or the "hardware" is an emulator with its own bugs. | Re-run on a second machine or on silicon; check the harness's state setup. | The harness. |
| 2. The model mistranslates the spec: a translator bug, a wrong hand-written part of `Env.lean` or `Isa.lean`, or a wrong encoding. | Read the form's generated code against the spec's text; check `TRUST.md` items the form touches. | The translator or the environment. Proofs are re-run and may now fail, which is then a finding about Kraken. |
| 3. The model is faithful and Intel's processors differ from Intel's spec. | The generated code matches the spec's text, and the behaviour reproduces on Intel silicon (or is a published erratum). | An errata override (above). |
| 4. The model is faithful and a non-Intel processor differs. | As 3, on that vendor's silicon only (or a vendor's published documentation, such as AMD's manuals). | An errata override, as for 3, naming the vendor. Kraken is meant to be sound on these processors too (see "Scope" above). |

After an errata override the proofs are re-run against the amended model. There are two outcomes:

- **Kraken already allowed the behaviour** (it was hedging). The soundness proof still goes
  through, and completeness, which failed before, can now be proved. Nothing changes in Kraken.
- **Kraken did not allow the behaviour.** The soundness proof fails. Kraken is then unsound on
  real hardware, which is a Kraken bug however faithfully it followed the SDM. Until Kraken is
  fixed, the instruction is handled like any other gap: a hypothesis (or `Inv` clause) that excludes
  the situation, with an entry in `GAPS.md`.

The opposite case needs no action: where the SDM leaves a value undefined and hardware is seen to
be deterministic, Kraken keeps the value undefined. It promises no more than the SDM does.

## Current state

- Coverage by constructor: `opCoverage` and `avxCoverage` in `Coverage.lean` classify every
  Kraken x64 constructor, and `lake exe kraken_sdm_diff` prints the counts. A constructor is
  `.proved` when every shape of it the toolchain encodes in 64-bit mode is in scope and every
  instruction of it the encoder accepts is in `Instr.proved`; `.partial` when the second holds but
  some encodable shapes are out of scope (`xchg` with a memory operand, GAP-3). Each such label
  needs a witness the build checks (`provedWitnesses`, `witnesses_ok`), and the differential test
  fails on a placed instruction of a `.proved` or `.partial` constructor outside `Instr.proved`
  (`OVERCLAIMED`). That check is now also a theorem: `proved_of_encodable`
  (`Proofs/Headline.lean`) proves that every instruction the encoder accepts, except
  `Instr.excluded`, is in `Instr.proved`. The test keeps the check, as a cheap guard against the
  generator, the coverage table and the encoder drifting apart. `Instr.proved` is a proof detail of
  the headline `kraken_matches_sdm`; its docstring (`Coverage.lean`) and the cases of
  `proved_matches` (`Proofs/Coverage.lean`) name the theorem for each constructor and shape. Not
  proved, and why:
  - `movs`, `stos` (`.tested`): proved at a 64-bit address size, and without `rep` at a 32-bit one
    (`67`); `rep` at a 32-bit one is tested only, and listed in `Instr.excluded` (GAP-14,
    kraken#252). `rep32_matches_ecx`
    (`Proofs/String.lean`) proves that case wherever `ECX` is nonzero, as a standalone theorem.
  - `xchg` (`.partial`): between registers only; with a memory operand it locks implicitly, and
    the spec's locked access is not connected to Kraken's `rmw` effect (GAP-3).
  - The packed shifts `psll`, `psrl`, `vpsll`, `vpsrl` (`.proved`, kraken#350) at byte lanes, and
    `vpror` and `vpternlog` at byte and word lanes: no encoding (outside `Instr.inScope`; GAPS.md,
    "Not mapped").
    Every other lane width is proved.
  - `cbw` and `cwd` (`.proved`, kraken#409) at 8 bits: no encoding (outside `Instr.inScope`;
    GAPS.md, "Not mapped"). 16, 32 and 64 bits are proved.
  - `movbe` (`.proved`, kraken#429) at 8 bits, and between two registers or two memory operands:
    no encoding (outside `Instr.inScope`; GAPS.md, "Not mapped"). Loads and stores at 16, 32 and
    64 bits are proved, at both address sizes.
- Scope of operands. Every memory operand with a ModRM encoding is in scope (`AddrExpr.inScope`,
  `Encodable.lean`): a base register with or without an index, no base (an absolute address, or an
  index alone, such as `jmp *table(,%rax,8)`), or `rip` (which takes no index), with a
  displacement whose value fits in 32 bits (`AddrExpr.ok`). `mov` between the accumulator and an
  absolute address takes any 64-bit address, through the `moffs` forms (`A0`-`A3`, `movabs`;
  `moffsOk`). At a 32-bit address size (`67`, `incl 8(%esp)`), memory operands are in scope
  in every instruction that has one, when they name a register (`memInScope32`,
  `AddrExpr.inScope32`: not `rip` or an absolute address, which Kraken's parser never produces at
  that size). By design, an immediate whose
  value does not fit the operand is not in scope either, though the assembler truncates it without
  a warning (`addb $65535, %al` is `04 ff`): the encoder accepts only values that fit (`immOk`; an
  8-bit immediate from -128 to 255, `imm8Ok`). Nor, by design, is a displacement in [2^31, 2^32)
  of a memory operand with no base register, or at a 32-bit address size, which GNU as accepts
  without a warning and encodes as the 32-bit value it wraps to (`lea 0x80000000, %edx` is
  `8d 14 25 00 00 00 80`): the encoder accepts only a displacement that fits in 32 bits signed
  (`AddrExpr.ok`). `check-encodings.py` counts each apart. "Every instruction the encoder
  accepts" means every one in that scope.
- `imprecise` lists `shl` and `shr` at 8 and 16 bits, every form, at any address size (AeneasVerif/kraken#302): with a
  masked count of at least the operand size, Kraken leaves CF undefined; the spec defines it as the
  last bit shifted out, and hardware agrees (Intel N200, i7-7700K and Zen 3: 0 mismatches over 1128
  cases). Kind: Kraken leaves undefined something the spec defines; closes when Kraken defines CF
  there. These instructions get `SoundWrtSDM` only.
- `Rel` constrains `MXCSR`'s control bits to those of `0x1F80` (`Rel.mxcsr`, GAP-12), because
  Kraken's SSE semantics assume them; a hardware run satisfies it with the psABI's initial `MXCSR`.
- Features are per instruction (`Instr.features`, GAP-4): a hardware run counts for instruction
  `i` if the machine satisfies `Inv` at `i.features`. A machine without AVX-512 (`XCR0` = `0x7`)
  counts for every legacy and SSE instruction, but not for VEX/EVEX ones; one without SHA, not for
  `sha256*`.
- One errata override (`TRUST.md`, "Errata overrides"): zero-count `rep movs`/`rep stos` at a 32-bit
  address size. Hardware comparison exists (`bugfinders/KrakenSDM/tool/hw-diff.py`) and has found no
  disagreement on the instructions it generates.
- The tests are only as good as their generators. The differential test and
  `bugfinders/KrakenSDM/tool/check-encodings.py` each run on two: their own (`rndInstr`,
  `Diff.lean`) and Kraken's fuzzer (`bugfinders/KrakenSDM/tool/fuzz-feed.lean`), which draws every
  constructor with any operands, address sizes and constants but no labels, `rip` or `jcc`. A shape
  is checked by neither only if both miss it; "0 not covered" in `check-encodings` still means none
  of the generated instructions, not none of x86.
