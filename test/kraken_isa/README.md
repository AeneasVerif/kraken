# Kraken ISA Validation Suite (`test/kraken_isa`)

Differential validation of Kraken's x86-64 and AArch64 semantics, printer, and parser against real x86-64 hardware, `qemu-aarch64` (when installed), dual assemblers (`as` / `llvm-mc` or `clang`), disassemblers (`objdump` / `llvm-objdump`), Lean `AsmV2` encoders/decoders, vendored Intel XED `v2026.08.23` & Arm `ISA_A64_xml` tables, and Lean AST round-trip checks.

## Directory Layout

- `run.sh` — top-level entry point (`tier1 x64 | tier1 arm64 | tier2 | diff-fuzz | all`), auto-provisioning `krakenrunner_{x64,aarch64}` via `IsaDiffFuzzRunner{X64,Arm64}` when absent, managing `/tmp/kisa.*` temp directories and bounded timeouts.
- `common.py` — binary root resolution (`ROOT` or fallback `KISA_BIN_ROOT`), crosstool LLVM tool discovery, `cwd=BIN_ROOT` canary check, `asm_tests`/`fuzz` loader, and chunked parallel Kraken/hardware runners.
- `harvest.py` — emits every `leanqbe` / `leanqbe-arm64` `--list` program into `$OUT`, deduplicates straight-line vs control-flow lines, and abstracts instruction shapes.
- `vectors.py` — seeded boundary/dirty-upper/bitcnt/safe-div/flag-state generators.
- `wave2_diff_fuzz.py` — targeted wave-2 differential fuzzing suite across 11 x86-64 and 8 AArch64 instruction families (`IsaDiffFuzz{X64,Arm64}Test`, Kraken, `AsmV2`, dual assemblers, vendor specs, live x86-64 CPU, and behavioral/QEMU references).
- `x64/` — x86-64 §1.1 coverage (`forms.py`, `tier1.py`, `branch_files.py`).
- `arm64/` — AArch64 §1.2 coverage (`forms.py`, `tier1.py`, `branch_files.py`, `_bootstrap.py`).
- `tier2/` — dual assembler & disassembler cross-checks (`asm_xcheck.py`, `allow_x64.txt`).

## Running

```bash
# x86-64 Tier 1 (native silicon, ~1-3 min)
timeout 1500 bash test/kraken_isa/run.sh tier1 x64

# Wave-2 differential ISA fuzzing (x86-64 + AArch64, ~2 min)
timeout 900 bash test/kraken_isa/run.sh diff-fuzz

# Full suite (Tier 1 x64 + Tier 1 arm64 [or skip if no QEMU] + Tier 2 + diff-fuzz)
timeout 2400 bash test/kraken_isa/run.sh all
```

## Oracle Matrix & Budgets

| Tier | Target | Oracle | Budget | Notes |
|---|---|---|---|---|
| Tier 1 (`x64`) | Straight-line harvested + §1.1 templates | Native x86-64 (`as`+`ld`) | ≤ 5 min | Memory compared via reload; defined flags via `setcc`; SDM probe checks undefined flags |
| Tier 1 (`x64` branches) | `jcc`/`jmp`/`call`/`ret`/`push`/`pop` | Native x86-64 + `att2intel` (`asm_tests.py --skip-sde`) | ≤ 3 min | ≤ 120 `.S` files |
| Tier 1 (`arm64`) | Harvested + §1.2 templates + branches | `qemu-aarch64` (`W2`) | ≤ 5 min | NZCV via `ccmp` |
| Tier 2 | Compiler round-trip, `gas` vs `llvm-mc`, disasm re-run | `Kraken.*.Parser`, `llvm-mc`, `objdump` (`W3`) | ≤ 3 min + Lean test build | `.p2align` stripped before byte diff |

## Policy

- **Zero edits** under `Kraken/`, `KrakenRunner*.lean`, `lakefile.toml`, or `LeanQbe/`.
- Genuine Kraken semantic bugs or parser gaps are minimized to `.S` repros under `$OUT` and tracked in `xfail` lists (`x64/forms.py`, etc.).
- Note on Python imports: avoid `import test.kraken_isa...` because Python stdlib has a top-level `test` package; put `test/` on `sys.path` and `from kraken_isa import common, harvest, vectors` (or put `test/kraken_isa/` on `sys.path`).
