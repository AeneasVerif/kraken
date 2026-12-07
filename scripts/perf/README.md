# Performance & Static Assembly Census Tooling (`scripts/perf/`)

Zero-dependency Python 3 tools for dual-ISA (`x86_64` and `aarch64`) static assembly
analysis, layout auditing, 8-suite C0 compiler census orchestration, and bare-metal
DevRez A/B regression gating.

## Tools

### 1. `asm_census.py`
Parses `llvm-objdump -d` or GNU `objdump -d` output from `.o`, `.s`, or pre-dumped
disassembly files across both x86-64 and AArch64 and computes per-function and
suite-wide counts:

- `.text` bytes, active code bytes, alignment NOP bytes/insns, and `.text` literal-pool words/bytes
- Stack spills & reloads (`(%rsp` on x86-64, `[sp` on AArch64), callee `push`/`pop`, callee-SP saves
- `reg_mov` copies, `imm_mov` materializations, zero-idioms, and `ext_mov` sign/zero extensions
- Predicated operations (`cmov`/`setcc` on x86-64; `csel`/`csinc`/`cset`/`cinc`/`ccmp` on AArch64)
- Literal-pool loads (`(%rip)` on x86-64; PC-relative `ldr =imm` and `adrp`/`adr` on AArch64)
- AArch64 scratch `x16`/`x17` usage (`add x16`) and `stp`/`ldp` vs `str`/`ldr` slot pair ratio
- ISA idioms (`lea`, `adc`/`sbb`, bit ops; `madd`/`msub`, `ubfx`/`sbfx`, shifted-ALU, indexed mem)
- SIMD vector (`xmm`/`ymm`/`zmm`, NEON `v`/`q`) and scalar FP instructions
- Control-flow counts (`uncond_br`, `indirect_br`, `cond_br`, direct `calls`, `rets`)

**Examples:**
```bash
# Single object or assembly file
python3 -B scripts/perf/asm_census.py --per-fn path/to/suite_qbe.o

# Side-by-side clang -O3 vs LeanQbe comparison (with JSON export)
python3 -B scripts/perf/asm_census.py \
  --clang path/to/c/*.o --leanqbe path/to/qbe.o \
  --per-fn --top 20 --out-json /tmp/census.json
```

### 2. `dup_edge_blocks.py`
Builds intra-function basic-block layout graphs from `.s`, `.o`, or `objdump -d`
dumps on both x86-64 and AArch64 and reports layout/CFG inefficiencies:

- Pure jump trampolines (`0`-op targeted `jmp`/`b`) and jump-to-jump chains
- Copy-only edge-split trampolines (`1..4` register/imm moves + `jmp`/`b`)
- Constant-return trampolines (`mov imm` + `jmp exit` targeting `ret`)
- Redundant fallthrough `jmp`/`b` to the immediately following block
- Missed branch inversions (`jcc +1; jmp`) and loop-bottom unconditional backedges
- Identical duplicate basic-block bodies, duplicate edge splits, and duplicate `ret` epilogues
- Cold `ret`/`trap` blocks placed inline ahead of hot blocks
- Fallthrough alignment NOPs (`.p2align` padding executed on linear fallthrough edges)

**Example:**
```bash
python3 -B scripts/perf/dup_edge_blocks.py --top 15 path/to/suite_qbe.o
```

### 3. `c0_8suite_profile.py`
Orchestrates compiling all 8 verified C0 suites (`Collatz`, `LRAT`, `UnionFind`,
`BigNum`, `Arisca`, `Bitblast`, `Cec`, `Kissat`) with both `clang -O3` /
`aarch64-clang -O3` and LeanQbe (`x64Isa` / `armIsa`), runs `asm_census.py` and
`dup_edge_blocks.py`, and emits unified dual-ISA Markdown and JSON reports.

Supports compiler flag ablations (`--opt-flags`, `--no-loop-align`,
`--lrat-policy b5|const40`) and emitter binary caching (`--emit-bin-cache`).

**Example:**
```bash
PATH="$SCRATCH/bin:$PATH" python3 -B scripts/perf/c0_8suite_profile.py \
  --arch both --suites all -j 16 \
  --out-json /tmp/8suite_census.json --out-md /tmp/8suite_census.md
```

### 4. `devrez_ab_gate.py` & `bench_util.{py,sh}`
Automated dual-arch bare-metal DevRez A/B regression gate (`BLD-3`). Wraps
`scripts/perf/stage_c0_8suite_static.py` and `fi_suite_runner --lanes clang,leanqbe`
with the shared `bench_util.{py,sh}` 4-layer zero-leak DevRez lease & SmartNIC
(`DIORITE_ACC` / `0xd0c`) guard, runs paired interleaved `base` vs `cand` trials,
and emits `KEEP` / `DROP` / `INCONCLUSIVE` verdicts from bootstrap 95% CIs,
paired Wilcoxon signed-rank, and binomial sign tests. One-off R&D sweep/mining
scripts live under `scripts/perf/archive/`.

**Example (dry-run or offline stats):**
```bash
python3 -B scripts/perf/devrez_ab_gate.py --base-sha BASE --cand-sha HEAD --arch both --dry-run
python3 -B scripts/perf/devrez_ab_gate.py --arch x86_64 --base-json base.json --cand-json cand.json
```

### 5. Dual-Arch Zero-Dependency 8-Suite Runner Kit (`W2-DEVREZ-8SUITE`)
- `stage_c0_8suite_static.py`: Emits, links, and verifies standalone static ELF binaries (`clang -O3 -static` vs `LeanQbe`) across all 8 C0 suites (`Collatz`, `LRAT`, `UnionFind`, `BigNum`, `Arisca`, `Bitblast`, `Cec`, `Kissat`) for `x86_64` and `aarch64`, builds the static `fi_suite_runner`, stages fixtures, and writes `workloads.tsv` + `manifest.json`.
- `fi_suite_runner.c`: Unified zero-dependency static C99 2-lane/3-lane runner (runs inside minimal prod `gcontain` containers with no Python) that executes staged 6-column (`--lanes clang,leanqbe` / auto-detected ABBA) or 7-column (`clang`, `leanqbe`, `fastinterp` ABCCBA) manifests on a pinned Socket-0 physical core, checks 100% exit-code & checksum/verdict parity, and emits JSONL rows.
- `analyze_c0_8suite.py`: Summarizes 2-lane `fi_suite_runner` JSONL rows (x86_64 and/or aarch64) into Markdown + JSON tables (median, min, trimmed mean, LeanQbe/clang ratio, 8-suite geomean, parity counts).

**Example:**
```bash
PATH="$SCRATCH/bin:$PATH" python3 -B scripts/perf/stage_c0_8suite_static.py \
  --arch x86_64 --out-dir /tmp/w2_8suite_x64 -j 16
/tmp/w2_8suite_x64/bin/fi_suite_runner --lanes clang,leanqbe \
  --manifest /tmp/w2_8suite_x64/workloads.tsv --out /tmp/w2_8suite_x64/results.jsonl --rounds 5
python3 -B scripts/perf/analyze_c0_8suite.py /tmp/w2_8suite_x64/results.jsonl --format both
```

### 6. Unit Tests
- `test_asm_census.py`: unit tests for `asm_census.py`, `dup_edge_blocks.py`, and `c0_8suite_profile.py` helpers.
- `test_devrez_ab_gate.py`: unit tests for `devrez_ab_gate.py`, `bench_util.py`, and `bench/kissat/check_lockstep_table.py` (with mocked DevRez/SSH).
- `test_c0_8suite_kit.py`: unit and integration tests for `stage_c0_8suite_static.py`, `fi_suite_runner.c` (2-lane mode), `bench_util.py`, and `analyze_c0_8suite.py`.

```bash
python3 -m unittest scripts/perf/test_asm_census.py scripts/perf/test_devrez_ab_gate.py scripts/perf/test_c0_8suite_kit.py
```
