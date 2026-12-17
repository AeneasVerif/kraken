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
     reached, so a wrong cut makes a proof fail, never a theorem false. Not trusted.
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
  AArch64 host, `qemu-aarch64` otherwise, or on a remote machine. QEMU disagreements are recorded
  only (plan decision 11.4).

