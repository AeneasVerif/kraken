# KrakenASL translator

Turns Arm's machine-readable A64 specification (ASL) into KrakenASL's Lean model of it. Arm's
release may not be redistributed, so only this tooling is committed; every spec file, and everything
derived from one, is written to `KrakenASL/.cache/` and `KrakenASL/Generated/` (both git-ignored).

## Running it

```sh
KRAKEN_ASL_DIR=~/armasl python3 KrakenASL/translate/prepare.py
```

`KRAKEN_ASL_DIR` names a directory holding the three tarballs below; without it they are downloaded
from Arm's site. `KRAKEN_HERDTOOLS` may name a local herdtools7 clone to copy instead of cloning from
GitHub. `--offline` never downloads. Requirements: Python 3.12 (for `tarfile` filters), git, OCaml with dune, zarith and
menhir (herdtools7's own build requirements).

## Pinned inputs

| Input | Pin |
|---|---|
| `ISA_A64_xml_A_profile-2026-12_na.tar.gz` | SHA-256 `a056287c…` (full value in `prepare.py`) |
| `SysReg_xml_A_profile-2026-12_na.tar.gz` | SHA-256 `751f04d7…` |
| `AARCHMRS_A_profile-2026-12_na.tar.gz` | SHA-256 `a1c8c7b3…` |
| herdtools7 (`aslref`, `asllib`, `bundler.py`; BSD-3-Clause) | commit `ec1267466` |

The release is the one the Arm ARM DDI 0487 N.a (14 Dec 2026) documents.

## Pipeline

1. **Fetch and verify** the tarballs by SHA-256.
2. **Build** `aslref` and our slicer from the pinned herdtools7 with dune (a workspace in the cache).
3. **Bundle** the XML into ASL with herdtools7's `bundler.py`: the shared pseudocode, one function per
   instruction class (`instr_<page>[_iclass_<class>]`), the system registers and the feature list.
   Register options are herdtools7's own (`BUNDLER_REG_OPTIONS`). Two features the pseudocode tests are
   missing from `Features.json` and are added (`EXTRA_FEATURES`); one register type the shared
   pseudocode also declares is dropped from the register file.
4. **Slice** (`slicer/`): keep every declaration reachable from `roots.txt`, using asllib's own
   dependency analysis, as Arm's original text.
   - `replaced.txt`: left out; `asl/replacements.asl` defines them. **Trusted.**
   - `cuts.txt`: kept as a signature with an `unreachable` body. Every theorem must prove a cut is not
     reached, so a wrong cut makes a proof fail, never a theorem false. Not trusted. A cut `impdef`
     function loses `impdef`, so that it lowers to a model failure rather than to an oracle (a free
     input of the state, which a theorem would quantify over instead of having to avoid).
5. **Type-check** the slice, `asl/interface.asl` and `asl/replacements.asl` strictly with `aslref`.
6. **Lower** to Lean (`ocaml/lower.ml`, **trusted**): type-checks again with asllib exactly as `aslref`
   does, then translates construct by construct into `KrakenASL/Generated/Spec.lean`, which runs on
   `KrakenASL/Asl/Runtime.lean` and `Env.lean` (trusted). Bitvectors carry their width at run time.
   An `impdef` function with a result becomes an oracle, a field of the state; a recursive group
   gets fuel. Anything the lowering does not handle stops it.

## Checking the lowering against `aslref`

`--step` runs the Lean side through `KrakenASL.step`, the trusted step glue (encoding check, PC
advance unless the instruction branched); the `aslref` side advances the PC itself when `_PC` is
unchanged, so the glue is checked against an independent reference.

```sh
lake build kraken_asl_run
python3 KrakenASL/translate/difftest.py --seed 2 --per-class 20
```

For random words of every class in `roots.txt` and random registers, flags, memory, feature sets
and implementation-defined values, runs the class in `aslref` and in the Lean model from the same
state and compares the outcome (normal end, exception kind or failure), every register, SP_EL0,
NZCV, PC and memory. `ARBITRARY` takes `aslref`'s choices on both sides.

## Our ASL

- `asl/interface.asl`: what the release uses but never declares: `IsFeatureImplemented` (the feature
  parameter), two decode markers, eight register-family types (each given its EL1 layout; trusted),
  and implementation parameters as ASL `config` values.
- `asl/replacements.asl`: exception entry (ends in a fault), Kraken's flat data memory in place of
  the spec's translated single-copy access, and the memory-partitioning label (any value).

## Kraken against the spec, and against processors

- `lake exe kraken_asl_diff SEED COUNT` (`Diff/Kraken.lean`): random instructions in the encoder's
  scope, run through Kraken's `Instr.interp` and, encoded, through `KrakenASL.step` from the proved
  witness state; `UNSOUND`/`INCOMPLETE` verdicts as in `RATCHET.md`.
- `translate/hw-diff.py [--qemu | --native | --ssh HOST]`: the same tests run as a static AArch64
  Linux binary that executes the word and dumps the state from a signal handler. Native on an
  AArch64 host, `qemu-aarch64` otherwise, or on a remote machine. QEMU is not evidence about real
  processors, so a disagreement seen only under QEMU never changes the theorems or the lists of
  exceptions; the script still exits 1 on it, so that CI flags it for investigation.

### The hardware harness

`lake exe kraken_asl_diff hw SEED COUNT` cycles through the 133 classes, so `COUNT` tests give each
class `COUNT / 133`. Each test's word runs at the address the generator chose (`ADR`/`ADRP` see that
PC; the address is often the first or last word of a page), with a trapping landing pad (`brk`) at
the next address and at a branch's target, so the PC at the trap tells taken from fall-through and
the registers (X30 too) are compared. Register-indirect branches get a landing address in their
register. Everything the test touches stays in 0x08000000-0x18010000 (mapped in 64 KiB chunks, so
4, 16 and 64 KiB pages all work), clear of the harness (0x20000000) and the data memory (0x100000).
A load (literal) reaches only `±1 MiB` from its word, so it runs at 0x110010-0x1F0000 instead,
above the data memory's chunk: its label is a word of the data memory seven times in 8 (the load
completes) and otherwise an unmapped word below that chunk (every side faults). A prefetch's
address is any value (it touches nothing).
Binaries are not BTI-guarded (GAP-7). The script prints, per class, how many tests ran (`--classes`
for the full table), branch taken/fall-through counts and the `ADRP` page cases; it exits 1 on any
disagreement, on any test it could not run, or when a class has fewer than `--min-per-class N`
tests that ran.

Requirements: python3 and GNU as/ld for AArch64 (`aarch64-linux-gnu-as`/`-ld`, or the native
`as`/`ld` on an AArch64 host; `KRAKEN_AARCH64_PREFIX` overrides the prefix), plus `lake` to generate
the tests, or `--tests FILE` with saved output of `kraken_asl_diff hw`. The binaries are static and
need nothing on the machine that runs them but Linux (and `timeout`, for `--ssh`).

```sh
# Under QEMU (any host):
python3 KrakenASL/translate/hw-diff.py --qemu --seed 1 --count 800 --min-per-class 4
# On an AArch64 Linux machine, from a checkout there:
python3 KrakenASL/translate/hw-diff.py --native --seed 1 --count 800 --min-per-class 4
# Built here, run on HOST over ssh (all binaries copied at once, run in a loop, outputs fetched):
python3 KrakenASL/translate/hw-diff.py --ssh HOST --seed 1 --count 800 --min-per-class 4
```

What QEMU cannot show: it does not check SP alignment (`SCTLR_EL1.SA0`; Kraken's misaligned-SP fault
is only testable on a processor) or data alignment, and it is one implementation's reading of the
architecture, so its agreement is not evidence about processors and its disagreements never
justify an errata override. Instruction fetch and PC alignment faults are not exercised (GAP-1).

Negative controls (18 Dec 2026, under QEMU, seed 1 x 300, using `--tests` on a copy of the
generator's output with one prediction changed in both of Kraken's runs): N flipped in an
`ADDS` (immediate) test, and a `BL` target moved by 4, are both reported as `KRAKEN!=HW` (`nzcv:
kraken 0000 hw 1000`; `pc: kraken 0x146c2560 hw 0x146c255c`), exit status 1.

