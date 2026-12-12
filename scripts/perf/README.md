# Performance, Static Census & DevRez Tooling (`scripts/perf/`)

Python 3 stdlib-only tools (plus two static C99 programs) for dual-ISA (`x86_64` and
`aarch64`) static assembly census, static benchmark bundle staging, DevRez A/B gating, and
cross-lane lockstep diffing. The unit tests run with `scripts/run_py_tests.sh --suite perf`.

## Static assembly census

| Script | Purpose |
| --- | --- |
| [`asm_census.py`](asm_census.py) | Parses `llvm-objdump -d` / GNU `objdump -d` output (from `.o`, `.s`, or dumps) and reports per-function and suite-wide counts: `.text`/alignment-NOP/literal-pool bytes, spills & reloads, callee saves, register/immediate/extension moves, predicated ops, ISA idioms, SIMD/FP, and control flow. Compares `clang -O3` against `leanqbe` / `leanqbe-arm64`. |
| [`dup_edge_blocks.py`](dup_edge_blocks.py) | Builds intra-function basic-block layouts and reports jump trampolines and chains, copy-only edge splits, redundant fallthrough jumps, missed branch inversions, duplicate blocks/epilogues, inline cold blocks, and fallthrough alignment NOPs. |
| [`c0_8suite_profile.py`](c0_8suite_profile.py) | Compiles all 8 C0 suites (`Collatz`, `LRAT`, `UnionFind`, `BigNum`, `Arisca`, `Bitblast`, `Cec`, `Kissat`) with `clang -O3` and LeanQbe on one or both ISAs, runs the two tools above, and writes unified Markdown/JSON reports. Supports `--opt-flags`, `--no-loop-align`, `--lrat-policy b5\|const40`, and `--emit-bin-cache`. |

```bash
python3 -B scripts/perf/asm_census.py --per-fn path/to/suite_qbe.o
python3 -B scripts/perf/asm_census.py --clang path/to/c/*.o --leanqbe path/to/qbe.o \
  --per-fn --top 20 --out-json /tmp/census.json
python3 -B scripts/perf/dup_edge_blocks.py --top 15 path/to/suite_qbe.o
python3 -B scripts/perf/c0_8suite_profile.py --arch both --suites all -j 16 \
  --out-json /tmp/8suite_census.json --out-md /tmp/8suite_census.md
```

## Static benchmark bundles and runner

All stagers emit statically linked ELF64 executables (no `PT_INTERP`, no `PT_DYNAMIC`) so the
bundles run inside minimal DevRez `gcontain` containers with no Python or Lean installed.

| Script | Purpose |
| --- | --- |
| [`stage_c0_8suite_static.py`](stage_c0_8suite_static.py) | 2-lane bundle (`clang -O3` vs LeanQbe) for the 8 C0 suites; builds `fi_suite_runner`, stages fixtures, writes `workloads.tsv` and a JSON manifest. |
| [`stage_fi_8suite_static.py`](stage_fi_8suite_static.py) | 3-lane bundle adding the `FastInterp` `Pack64VM` pure-bytecode interpreter (one static `fi_pack64` VM binary plus per-suite `.p64` bytecode files) across the 8 suites (29 workloads). Flags include `--vm-flags auto\|default\|fi6\|o3`, `--vm-engine raw`, `--vm-ir fi\|rb64`, `--fi-only`, and `--summarize <jsonl>`. |
| [`fi_pack64_rt.c`](fi_pack64_rt.c) | Static C99 runtime shim and driver that links the unmodified Lean-generated `Pack64VM` C objects and loads `.p64` bytecode at runtime. |
| [`fi_suite_runner.c`](fi_suite_runner.c) | Static C99 runner for 7-column 3-lane manifests (`ABCCBA` palindrome rounds) or 6-column 2-lane manifests (`--lanes clang,leanqbe`). Pins to one Socket-0 core, checks exit-code / `bench_rc` / verdict / checksum parity, emits JSONL rows. |
| [`analyze_c0_8suite.py`](analyze_c0_8suite.py) | Summarizes `fi_suite_runner` 2-lane JSONL into median / min / trimmed-mean tables, LeanQbe/clang ratios, 8-suite geomeans, and parity counts. |
| [`check_fi_raw_gate.py`](check_fi_raw_gate.py) | FI-ROAD-0 CI guard for raw unmodified-`leanc` FastInterp: stages via `stage_fi_8suite_static.py`, checks parity, FI/clang geomean regression vs per-suite baselines, and a `-Wl,--wrap` dynamic kernel/COW probe. |
| [`stage_sundance_static.py`](stage_sundance_static.py) | Sundance DevRez bundle: `sundance_{c,qbe}` solver CLIs, `sundance_chk_{c,qbe}` verified-checker CLIs, `bench/sundance/remote_sundance_runner.c`, optional pinned `z3`/`cvc5`/`bitwuzla`/upstream Sundance, plus `instances.tsv` / `lanes.tsv`. Tiers `dev\|micro\|smoke\|heldout`; `--checker checkcore` (default, unified `401`-fn `CheckCoreExt`; `legacy` accepted as alias). |

```bash
python3 -B scripts/perf/stage_c0_8suite_static.py --arch x86_64 --out-dir /tmp/w2_8suite_x64 -j 16
/tmp/w2_8suite_x64/bin/fi_suite_runner --lanes clang,leanqbe \
  --manifest /tmp/w2_8suite_x64/workloads.tsv --out /tmp/w2_8suite_x64/results.jsonl --rounds 5
python3 -B scripts/perf/analyze_c0_8suite.py /tmp/w2_8suite_x64/results.jsonl --format both
python3 -B scripts/perf/stage_sundance_static.py --arch both --tier dev --dry-run
```

## DevRez A/B gate and shared lease guard

- [`bench_util.py`](bench_util.py) / [`bench_util.sh`](bench_util.sh): shared static-ELF checks,
  idle-CPU selection, the 18-CNF Kissat fixture set, and the 4-layer zero-leak DevRez lease guard
  (rejects `DIORITE_ACC` / `0xd0c` SmartNIC hosts). `bench_util.sh` is sourced by
  `bench/kissat/run_fi_76k_devrez.sh` and `bench/sundance/run_devrez.sh`.
- [`devrez_ab_gate.py`](devrez_ab_gate.py) (`BLD-3`): paired interleaved `base` vs `cand` runs on
  DevRez x86-64 and/or AArch64 nodes via `stage_c0_8suite_static.py` + `fi_suite_runner`, with
  `KEEP` / `DROP` / `INCONCLUSIVE` verdicts from bootstrap 95% CIs, Wilcoxon signed-rank, and
  binomial sign tests.

```bash
python3 -B scripts/perf/devrez_ab_gate.py --base-sha BASE --cand-sha HEAD --arch both --dry-run
python3 -B scripts/perf/devrez_ab_gate.py --arch x86_64 --base-json base.json --cand-json cand.json
```

## Lockstep diff harnesses

- [`kissat_lockstep_diff.py`](kissat_lockstep_diff.py) (`KIS-2` / `FID-COMPACT-3`): builds
  C0-direct Kissat and upstream Kissat 4.0.4 with symmetric trace/state hooks and reports the
  first divergent event on one CNF (`--cnf`) or a suite (`--suite 107|42|<dir>`).
- [`sundance_lockstep_diff.py`](sundance_lockstep_diff.py) (`SUN-ROAD-8` / `SUN-FID-4`):
  compiles `Sundance.Src.Driver.sundanceSolverMod` into lanes `c0`, `asan`, `qbe_x64`,
  `qbe_arm64`, checks `"SUND"` output parity and FNV-64 event-trajectory lockstep, and bisects the
  first divergence. `--smoke` and `--tier1` run gates over `bench/sundance/manifest_dev.json`;
  `--inject-fault` validates localization.
- [`_lockstep_common.py`](_lockstep_common.py): shared FNV-1a-64 and trace-diff helpers.

## Related DevRez orchestrators (outside `scripts/perf/`)

- [`bench/kissat/run_fi_76k_devrez.sh`](../../bench/kissat/run_fi_76k_devrez.sh): full-archive
  (76,239-CNF) `Pack64VM` Kissat runner with `--mode A` (flat @15 s), `B1` (C1-solved CNFs
  @150 s), and `B2` (@150 s on C1-solved + @15 s on C1 timeouts), plus `--sample N`, `--local`,
  `--summarize-only`, and `--strict-silicon`. Since `3bbd0ea40` it streams worker JSONL live
  through `gzip -1 -c` over SSH stdout (rows survive a disconnect) with `-o LogLevel=VERBOSE`.
- [`bench/sundance/run_devrez.sh`](../../bench/sundance/run_devrez.sh): dual-arch Sundance
  harness (`--arch both` / `--dual-arch`) for staged tiers and streaming `.smt2.xz` sweeps
  (`--tier strat10k|full73k`).
- Both scripts stage inputs over K parallel `tar+ssh` streams (`--tar-streams`). Since
  `9cb1c6379` those streams pass `-o ControlMaster=no -o ControlPath=none -o Compression=no`, so
  each one opens its own TCP connection rather than sharing one ControlMaster channel. The commit
  message reports staging dropping from about 20 min to about 3 min.

No full-archive `Pack64VM` Mode B2 results are checked in; published Kissat full-archive numbers
(native lanes) are in [LeanQbe-README.md](../../LeanQbe-README.md).

## Tests

| Test | Covers |
| --- | --- |
| [`test_asm_census.py`](test_asm_census.py) | `asm_census.py`, `dup_edge_blocks.py`, `c0_8suite_profile.py` |
| [`test_c0_8suite_kit.py`](test_c0_8suite_kit.py) | `stage_c0_8suite_static.py`, 2-lane `fi_suite_runner.c`, `bench_util.py`, `analyze_c0_8suite.py` |
| [`test_fi_8suite_kit.py`](test_fi_8suite_kit.py) | `stage_fi_8suite_static.py`, 3-lane `fi_suite_runner.c`, `fi_pack64_rt.c` |
| [`test_check_fi_raw_gate.py`](test_check_fi_raw_gate.py) | `check_fi_raw_gate.py` raw-mode manifest, parity/GM, and `--wrap` probe checks |
| [`test_devrez_ab_gate.py`](test_devrez_ab_gate.py) | `devrez_ab_gate.py` and `bench/kissat/check_lockstep_table.py` (DevRez/SSH mocked) |
| [`test_sundance_devrez_kit.py`](test_sundance_devrez_kit.py) | `remote_sundance_runner.c`, `stage_sundance_static.py`, `run_devrez.sh` guards |
| [`test_sundance_devrez.py`](test_sundance_devrez.py) | `bench/sundance/run_devrez.sh` pre-launch hardening (no leases acquired) |
| [`test_kissat_lockstep_diff.py`](test_kissat_lockstep_diff.py) / [`test_sundance_lockstep_diff.py`](test_sundance_lockstep_diff.py) | The two lockstep harnesses |

```bash
scripts/run_py_tests.sh --suite perf
```
