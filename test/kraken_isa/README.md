# Kraken ISA Validation Suite (`test/kraken_isa`)

Differential validation of Kraken's x86-64 and AArch64 semantics, printer, and
parser. Kraken's predictions (via the `krakenrunner_x64` / `krakenrunner_aarch64`
executables) are compared against native x86-64 hardware, `qemu-aarch64` (when
installed), GNU and LLVM assemblers/disassemblers, LeanQbe's `AsmV2` encoders,
vendor instruction tables, and Lean AST round-trip tests.

## Kraken runners

The suite drives the shared Kraken runners declared in `lakefile.toml`:

| `lean_exe` | Root module |
|---|---|
| `krakenrunner_x64` | [`KrakenRunnerX64.lean`](../../KrakenRunnerX64.lean) |
| `krakenrunner_aarch64` | [`KrakenRunnerAArch64.lean`](../../KrakenRunnerAArch64.lean) |

The third shared runner, `krakenrunner_riscv`
([`KrakenRunnerRISCV.lean`](../../KrakenRunnerRISCV.lean)), is not driven by
this suite; RISC-V validation lives in
[`Kraken/RISCV/Test`](../../Kraken/RISCV/Test/README.md) (`asm_tests.py`,
`fuzz_riscv.py`). These runners replaced the retired per-arch ISA fuzz runners
in KRAKEN-SYNC-6 (`435d23459`).

`run.sh` also needs `leanqbe`, `leanqbe-arm64`, and `att2intel`. Binaries are
looked up in the Lake build output directory (.lake/build/bin) of the
repository root, or of `$KISA_BIN_ROOT` for the two Kraken runners. Missing binaries are built with
`scripts/build_bounded.sh -j 2 -m 12G -t 900 --wfail`, unless `SKIP_BUILD=1` is
set, in which case `run.sh` fails instead.

## Directory layout

- `run.sh`: entry point (`tier1 x64 | tier1 arm64 | tier2 | diff-fuzz | all`;
  the default is `all`). It writes scratch output to a `mktemp -d`
  `${TMPDIR:-/tmp}/kisa.XXXXXX` directory, deletes it on exit, and wraps each
  stage in `timeout`.
- `common.py`: resolves the binary root (`ROOT`, falling back to `$KISA_BIN_ROOT`)
  and finds LLVM tools on `PATH` or in the google3 crosstool. It loads Kraken's
  `asm_tests` / `fuzz` modules from `Kraken/{X64,AArch64}/Test` and
  `Kraken/Test`, runs a `--batch` canary before each batch, and provides chunked
  parallel Kraken and hardware batch runners.
- `harvest.py`: runs `leanqbe` / `leanqbe-arm64` `--list`, emits every program,
  and deduplicates the instruction lines (straight-line versus control flow)
  and their register/immediate-abstracted shapes.
- `vectors.py`: seeded generators for boundary values, dirty upper bits, bit
  counts, safe division, and flag states.
- `wave2_diff_fuzz.py`: targeted differential fuzzing over 11 x86-64 and 8 AArch64
  instruction families (see its module docstring). It uses the Kraken runners,
  the Lean drivers `LeanQbeTest/T/IsaDiffFuzzX64Test.lean` and
  `LeanQbeTest/T/IsaDiffFuzzArm64Test.lean` (run with `lake env lean --run`),
  GNU/LLVM assemblers, Intel XED tables from `third_party/xed-v2026.08.23`, the
  Arm machine-readable spec's Instructions.json (read from an external google3
  path, not vendored here; skipped if absent), live x86-64 execution, and `qemu-aarch64` if installed.
- `x64/`: x86-64 Tier-1 coverage (`forms.py` lists templates and xfails,
  `tier1.py` holds the straight-line runner, and `branch_files.py` holds
  branch, call/ret, and push/pop files).
- `arm64/`: AArch64 Tier-1 coverage (`forms.py`, `tier1.py`, `branch_files.py`,
  `_bootstrap.py`).
- `tier2/`: GAS versus `llvm-mc` byte comparison and disassembler-to-Kraken
  equivalence (`asm_xcheck.py`, with `allow_x64.txt` as its allowlist).

## Running

```bash
# x86-64 Tier 1 (native hardware)
bash test/kraken_isa/run.sh tier1 x64

# AArch64 Tier 1 (skipped with a message if qemu-aarch64 is not installed)
bash test/kraken_isa/run.sh tier1 arm64

# Tier 2 (dual assembler/disassembler, then Lean round-trip test modules)
bash test/kraken_isa/run.sh tier2

# Wave-2 differential fuzzing (x86-64 + AArch64)
bash test/kraken_isa/run.sh diff-fuzz

# Everything above, in that order
bash test/kraken_isa/run.sh all
```

## Stages

| Stage | What runs | Oracle | `run.sh` timeouts |
|---|---|---|---|
| `tier1 x64` | `x64/tier1.py` (harvested straight-line lines + templates) and `x64/branch_files.py` (at most 120 `.S` files via Kraken's `asm_tests.py`, SDE disabled) | Native x86-64 (`as` + `ld`); per-form flag-definedness probe against `forms.SDM_FLAG_CLASSES`; memory checked by reload, defined flags captured via `setcc` before undefined flags are cleared | 900 s + 600 s |
| `tier1 arm64` | `arm64/tier1.py` and `arm64/branch_files.py` | `qemu-aarch64`; NZCV seeded via `ccmp` | 900 s + 600 s |
| `tier2` | `tier2/asm_xcheck.py`, then builds `LeanQbeTest.T.KrakenIsaRoundTripX64Test`, `LeanQbeTest.T.KrakenIsaRoundTripArm64Test`, `LeanQbeTest.T.IsaDiffFuzzX64Test`, and `LeanQbeTest.T.IsaDiffFuzzArm64Test` | GAS versus `llvm-mc` bytes (raw and with `.p2align` stripped); GNU/LLVM `objdump` output re-run through Kraken | 600 s + bounded build (900 s) |
| `diff-fuzz` | builds the two `IsaDiffFuzz*Test` modules, then runs `wave2_diff_fuzz.py` | See `wave2_diff_fuzz.py` above | bounded build (900 s) + 600 s |

## Notes

- Genuine Kraken bugs or parser gaps are recorded as xfails (`XFAILS` in
  `x64/forms.py` and `arm64/forms.py`), with minimized `.S` repros written under
  the scratch output directory.
- Python imports: avoid `import test.kraken_isa...`, because the Python
  standard library has a top-level `test` package. Put `test/` on `sys.path`
  and use `from kraken_isa import common, harvest, vectors`, or put
  `test/kraken_isa/` on `sys.path`.
