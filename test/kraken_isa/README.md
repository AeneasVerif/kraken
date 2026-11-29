# Kraken ISA Validation Suite (`test/kraken_isa`)

Differential validation of Kraken's x86-64 and AArch64 semantics, printer, and parser against real x86-64 hardware, `qemu-aarch64`, dual assemblers (`as` / `llvm-mc`), disassemblers (`objdump` / `llvm-objdump`), and Lean AST round-trip checks.

## Directory Layout

- `run.sh` — top-level entry point (`tier1 x64 | tier1 arm64 | tier2 | all`), managing `/tmp/kisa.*` temp directories and timeouts.
- `common.py` — binary root resolution (`ROOT` or fallback prebuilt worktree), `cwd=BIN_ROOT` canary check, `asm_tests`/`fuzz` loader, and chunked parallel Kraken/hardware runners.
- `harvest.py` — emits every `leanqbe` / `leanqbe-arm64` `--list` program into `$OUT`, deduplicates straight-line vs control-flow lines, and abstracts instruction shapes.
- `vectors.py` — seeded boundary/dirty-upper/bitcnt/safe-div/flag-state generators.
- `x64/` — x86-64 §1.1 coverage (`forms.py`, `tier1.py`, `branch_files.py`).
- `arm64/` — AArch64 §1.2 coverage (`W2`, when landed).
- `tier2/` — dual assembler & decoder cross-checks (`W3`, when landed).

## Running

```bash
# x86-64 Tier 1 (native silicon, ~1-3 min)
timeout 1500 bash test/kraken_isa/run.sh tier1 x64

# Individual components (using an explicit temp $OUT)
OUT=$(mktemp -d /tmp/kisa.XXXXXX)
timeout 900 python3 -B test/kraken_isa/x64/tier1.py --seed 1 --out "$OUT" --vectors 16 --flags 4
timeout 600 python3 -B test/kraken_isa/x64/branch_files.py --out "$OUT/br"
rm -rf "$OUT"

# Full suite (once W1 + W2 + W3 are integrated)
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
