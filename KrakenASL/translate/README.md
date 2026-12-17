# KrakenASL translator

Turns Arm's machine-readable A64 specification (ASL) into the slice that KrakenASL's Lean model is
translated from. Arm's release may not be redistributed, so only this tooling is committed; every
spec file, and everything derived from one, is written to `KrakenASL/.cache/` (git-ignored).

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

## Our ASL

- `asl/interface.asl`: what the release uses but never declares: `IsFeatureImplemented` (the feature
  parameter), two decode markers, eight register-family types (each given its EL1 layout; trusted),
  and implementation parameters as ASL `config` values.
- `asl/replacements.asl`: exception entry (ends in a fault), Kraken's flat data memory in place of
  the spec's translated single-copy access, and the memory-partitioning label (any value).
