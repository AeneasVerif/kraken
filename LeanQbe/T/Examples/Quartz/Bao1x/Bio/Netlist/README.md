# `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist`: BIO Netlist Placeholder, Pins, and Confidentiality Guard

This directory holds the Tier-0 artifact pins ([`BioArtifacts.lean`](BioArtifacts.lean)) and the
checked-in **one-line placeholder** [`bio_netlist_redacted.v`](bio_netlist_redacted.v) for the
Baochip-1x BIO (`bio_bdma`) gate-level netlist.

## Why `bio_netlist_redacted.v` is a placeholder

The taped-out BIO gate-level netlist (`bio_netlist_redacted.v`) and its four non-public companion
files (`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`, `bio_bdma_netlist_wrapper.v`) are
**confidential external artifacts** and must **never** be committed to this repository — not as
files, not as excerpts, not temporarily, and not as unit-test fixtures.

To enforce this invariant visibly and fail-closed, `bio_netlist_redacted.v` in git is a single
newline-terminated line (`293` bytes, SHA-256
`855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad`) starting with
`PLACEHOLDER_REPLACE_ME:` that is deliberately invalid Verilog and explains how to supply the real
netlist.

## How to supply the real netlist

### Preferred: environment variable (`BAOCHIP_BIO_NETLIST_DIR`)

Keep the repository working tree untouched and point `BAOCHIP_BIO_NETLIST_DIR` at an external
directory containing `bio_netlist_redacted.v` and the four non-public companion files:

```bash
export BAOCHIP_BIO_NETLIST_DIR=/path/to/dir-with-bio-netlist-and-companions
```

All Tier-1 live targets locate the netlist and companions via
[`tier1/Bao1xBioNetlist/BioNetlistLocate.lean`](../../../../../../../tier1/Bao1xBioNetlist/BioNetlistLocate.lean)
using `$BAOCHIP_BIO_NETLIST_DIR/<filename>` when set.

### Alternative: local working-tree override (never stage)

If a workflow does not set `BAOCHIP_BIO_NETLIST_DIR`, `BioNetlistLocate.bioNetlistPath` falls back
to this directory's `bio_netlist_redacted.v`. You may overwrite the file locally, but:

- **Never** run `git add` on it (nor `git add -A`, `git add .`, or `git commit -a`).
- The four companion filenames (`stdcells_rtl.v`, `mbdff.v`, `oss_replacements.v`,
  `bio_bdma_netlist_wrapper.v`) are listed in the repository root
  [`.gitignore`](../../../../../../../.gitignore) under this directory so dropping them next to the
  placeholder cannot stage them accidentally. `bio_netlist_redacted.v` itself is **not** ignored
  because the one-line placeholder is tracked.
- Note that `scripts/check_bio_netlist_placeholder.sh` prints a non-fatal warning when the
  working-tree copy differs from the index, while `scripts/preflight.sh` step `1c` (the 100 KB
  non-`.lean` large-file guard) rejects a modified 9.99 MB working-tree file until you restore the
  placeholder with `git checkout -- LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v`.
  Using `BAOCHIP_BIO_NETLIST_DIR` avoids modifying the working tree altogether.

## Expected external artifacts (sizes and SHA-256 pins)

All five non-public external files are pinned in [`BioArtifacts.lean`](BioArtifacts.lean) and
checked fail-closed by `BioNetlistLocate`:

| File | Role | Size (bytes) | SHA-256 |
| :--- | :--- | ---: | :--- |
| `bio_netlist_redacted.v` | Redacted `bio_bdma` gate-level netlist (Yosys-0.9 writer, 488,952 lines, 968 modules, 11,849 FF bits) | `9,992,158` | `1e56326254cdbbb3218a21307ce172ca7f48705a3fd8f6a84440d6435004c7ef` |
| `stdcells_rtl.v` | Behavioural standard-cell models (`238` cells) | `78,181` | `652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531` |
| `mbdff.v` | Multi-bit scan flip-flop behavioural models | `4,658` | `a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff` |
| `oss_replacements.v` | Open-source bridge replacement models | `11,019` | `215393d6693735afe1697259da5d76aeb09ba663c430835f46ebcfb2725c9699` |
| `bio_bdma_netlist_wrapper.v` | Netlist integration wrapper around `bio_bdma` | `78,377` | `b93c4155473c00a7a78b31e61a575518deaf2e1d20aae5fd09ab40cb76bde28c` |

Checked-in placeholder (tracked in git):

| File | Role | Size (bytes) | SHA-256 |
| :--- | :--- | ---: | :--- |
| `bio_netlist_redacted.v` (in git) | One-line invalid-Verilog placeholder (`1` line) | `293` | `855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad` |

## Guard script and preflight enforcement

[`scripts/check_bio_netlist_placeholder.sh`](../../../../../../../scripts/check_bio_netlist_placeholder.sh)
is wired into [`scripts/preflight.sh`](../../../../../../../scripts/preflight.sh) as step `1d` and
self-tested by
[`scripts/test_check_bio_netlist_placeholder.py`](../../../../../../../scripts/test_check_bio_netlist_placeholder.py).
It fails closed (non-zero, including on any `git cat-file` / missing-object error) across `HEAD`,
the git index, and commit history (`--base <ref>..HEAD`, defaulting to
`andreser/experimental/lqbewip..HEAD` / `origin/andreser/experimental/lqbewip..HEAD` /
`@{upstream}..HEAD`, or `HEAD~20..HEAD` / full reachable `HEAD` on shallow or short histories;
optional `--all-refs` sweeps tags and all local refs) unless:

1. Both `HEAD` and the git index (stage `0`), as well as every historical commit touching the path,
   hold the exact canonical placeholder at
   `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v` with git mode `100644`,
   exact size `293` bytes, and exact SHA-256
   `855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad`.
2. `Bio/Netlist/` (case-insensitive) obeys an **allowlist**: only exact `bio_netlist_redacted.v`
   and non-hidden `.lean`/`.md` files (with no forbidden stems or embedded EDA/archive suffixes)
   are permitted; Verilog/EDA/archive extensions (`.v`, `.sv`, `.vh`, `.svh`, `.vg`, `.vp`,
   `.vlg`, `.verilog`, `.lib`, `.sdf`, `.sdc`, `.edif`, `.aig`, `.il`, `.rtlil`, `.blif`, `.gz`,
   `.xz`, `.zst`, `.bz2`, `.zip`, `.tar`, `.7z`, `.lz4`, `.b64`) are also forbidden anywhere under
   `Bio/` or `tier1/Bao1xBioNetlist/`.
3. No tracked file anywhere in the repository (outside exact `bio_netlist_redacted.v`) matches any
   of the five confidential stems (`bio_netlist_redacted`, `stdcells_rtl`, `mbdff`,
   `oss_replacements`, `bio_bdma_netlist_wrapper`) case-insensitively (including substring matches
   and leading-dot hidden files).
4. No tracked blob anywhere in the repository (in index, `HEAD`, or history, checked in both
   `git rev-list --objects` and `git log -m --root --raw`) matches any of the five pinned
   confidential `(size, SHA-256)` digests above, and non-`.lean`/non-`.md` blobs under `Bio/`,
   EDA/archive extensions repo-wide, or newly added/modified/historical blobs are free of
   confidential BIO netlist/cell content markers (`bio_bdma_I_rbif`, `CM7AAB_DW_640`, `MB4SRLSDF`,
   `MB2SRLSDF`, `CKLNQD`, etc.) and compressed archive payloads.
5. No tracked file under `Bio/` or `tier1/Bao1xBioNetlist/` (case-insensitive) exceeds `1 MiB`
   (`1,048,576` bytes) or uses a non-regular git mode (`120000` symlink, `160000` gitlink).

If only the working-tree copy of `bio_netlist_redacted.v` differs from the index (or is a symlink
or missing), the script prints a warning to `stderr` (reminding the user not to stage it and
recommending `BAOCHIP_BIO_NETLIST_DIR`) without failing.

## Recorded parser and loader rejection messages

The checked-in placeholder is verified to fail closed across every Verilog/netlist entry point
rather than returning an empty design:

- **Yosys 0.65** (`yosys -p "read_verilog LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v"`, exit code `1`):
  ```text
  LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v:1: ERROR: syntax error, unexpected TOK_ID
  ```
- **Lean structural-Verilog parser** (`LeanQbe.T.Examples.Cec.Netlist.parseDesign` — the entry point
  used by the main-chip Tier-1 flow `tier1/Bao1xNetlist/LiveWholeChip.lean` — and `parseModule`):
  ```text
  line 1: expected `module`, got identifier `PLACEHOLDER_REPLACE_ME`
  ```
- **Tier-1 BIO netlist loader** (`BioNetlistLocate.readBioNetlist` / `Bao1xBioNetlist.readBioNetlist`
  when `BAOCHIP_BIO_NETLIST_DIR` is unset):
  ```text
  BioNetlistLocate: `LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v` is the placeholder, not the BIO netlist; set BAOCHIP_BIO_NETLIST_DIR=<dir containing bio_netlist_redacted.v and its 4 companions> (expected 9992158 bytes, sha256 1e56326254cdbbb3218a21307ce172ca7f48705a3fd8f6a84440d6435004c7ef); see LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/README.md. NEVER commit the real netlist.
  ```

## Running the loader self-test

```bash
# Build Tier-1 loader library and CI-safe test executable (from tier1/):
cd tier1 && lake build --wfail Bao1xBioNetlist bio_netlist_locate_test

# Placeholder-only mode (CI-safe; asserts placeholder error, parser rejection, and NIST SHA-256 vectors):
env -u BAOCHIP_BIO_NETLIST_DIR .lake/build/bin/bio_netlist_locate_test

# Live mode (verifies exact size and SHA-256 of the real netlist and all 4 companions):
BAOCHIP_BIO_NETLIST_DIR=/path/to/external/rtl .lake/build/bin/bio_netlist_locate_test
```

See [`../README.md`](../README.md) for the overall BIO subsystem overview, RTL provenance,
licences, and verification layers.
