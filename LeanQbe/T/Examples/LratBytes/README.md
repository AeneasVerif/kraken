# Verified Binary LRAT Proof Checker (`LratBytes`)

**`LratBytes`** is a formally verified, self-contained **Binary LRAT** unsatisfiability (UNSAT)
proof checker for ASCII DIMACS CNF formulas, supporting **RUP** clause additions, full **RAT**
additions (including 0-hint pure/blocked RAT and active-clause exhaustiveness checks), and clause
deletions (`'d'`).

Unlike the larger C0 solvers in this repository, `LratBytes` is written directly in **typed QBE
SSA IR** (`tqbe` / `LeanQbe.T.Notation`) in [`../LratBytesProg.lean`](../LratBytesProg.lean)
(`969` LOC, `8` acyclic functions in callee-first order, `0` externs, `0` exits — zero C0-to-IR
elaboration in its TCB). *(The docstring in [`Spec/Lib/Module.lean`](Spec/Lib/Module.lean) still
cites the pre-RAT `6` functions before `lb_rat_exhaustive` and `lb_rat_check` were added.)*

- **Entry ABI (`lrat_check_bytes`):**
  `(cnf_ptr, cnf_len, prf_ptr, prf_len, work_ptr, work_len) -> {0, 1}`. Treats both `cnf` and `prf`
  as untrusted read-only byte slices (guaranteed byte-for-byte unchanged on return) and keeps all
  mutable state inside caller-provided `[work_ptr, work_ptr + work_len)`. Returns `1` only when
  `cnf` parses as a valid DIMACS CNF and the Binary LRAT stream derives the empty clause `[]`, and
  `0` on any malformed input, invalid/incomplete hint, or undersized workspace.
- **Format & workspace bounds ([`Ref/Format.lean`](Ref/Format.lean), [`Spec/Prog/Base.lean`](Spec/Prog/Base.lean)):**
  Parses standard ASCII DIMACS (`p cnf <mv> <nc>` with `mv, nc < 2^28 = 268,435,456`, `'c'` comment
  lines, 1-based literals `1..mv`) and Binary LRAT `'a'` (`0x61`) / `'d'` (`0x64`) records using
  1–4 byte unsigned LEB128 (`u < 2^28`, so encoded clause IDs and literal variables are `< 2^27 =
  134,217,728`; 5+ byte encodings return `0`). Requires `work_len ≥ 128` bytes and
  `work_len ≥ 80 + v_bytes + t_bytes` (with `v_bytes = ((mv + 8) & -8)`,
  `t_bytes = ((4 * (mv + 1) + 7) & -8)`), partitioning the scratch buffer into an `80`-byte header,
  `values` (`i8[mv + 1]`), `trail` (`i32[mv + 1]`), `clause_ptr` (`u64[cap]`, `cap = min((work_len
  - fixed) / 16, nc + (prf_len & 0x0fffffff) + 32) > nc`), and a `0`-terminated `i32` literal pool.
- **Null- and alignment-agnostic:** Needs no base-0 wrapper in `FastInterp` (`8` functions
  directly). *(A separate `5`-function IR port of Kraken's `lrat-trim` kernel lives in
  [`../LratTrimProg.lean`](../LratTrimProg.lean) as a compiler/lowering benchmark; it is not part
  of the verified `LratBytes` checker.)*

---

## All Ways to Use It

| Mode | Entrypoint / Script | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. Standalone native CLI & ELF64 `.o`** | `leanqbe` / `leanqbe-arm64` (`lrat_bytes`), [`tools/lrat/build_lrat_check.sh`](../../../../tools/lrat/build_lrat_check.sh), [`stage_c0_8suite_static.py`](../../../../scripts/perf/stage_c0_8suite_static.py) | Linux x86-64 / AArch64 (`.s`, `AsmV2` ELF64 `.o`, or Rust `lrat_check` CLI) | Verified IR compiled by `LeanQbe.T` (Kraken Assembly + `AsmV2` `byteSem` certs cover `lratCert`; CLI driver, live driver passes, & linking are outside the proof) |
| **2. In-Lean native JIT / `runExec`** | [`tier1/Examples/NativeLrat.lean`](../../../../tier1/Examples/NativeLrat.lean), [`NativeLratX64.lean`](../../../../tier1/Examples/NativeLratX64.lean) / [`NativeLratArm64.lean`](../../../../tier1/Examples/NativeLratArm64.lean), [`Native/LratBytes.lean`](../Native/LratBytes.lean), [`Amd64`](../../Amd64/Examples/NativeLratBytes.lean) / [`Arm64`](../../Arm64/Examples/NativeLratBytes.lean) `NativeLratBytes` | Linux x86-64 / AArch64 `byteSem` JIT or `.interp` / `.kernelOnly` fallback | Closed host-free `byteSem` `Realization` (`≤ std3`, `0` `hbuild`) over Intel XED / Arm XML; `runExec` mints 1 narrow observation axiom on accept (`.kernelOnly`: `0`) |
| **3. Verified bytecode VM (`FastInterp`)** | `fastinterp_bench lrat` ([`BenchMain.lean`](../../FastInterp/BenchMain.lean)), [`stage_fi_8suite_static.py`](../../../../scripts/perf/stage_fi_8suite_static.py) | Pure-Lean `Pack64VM` (`8`-fn `lrat.p64`, `0` wrappers) | Exact return-code equality with `runLratCheckBytes` & `detOutcome` + DIMACS UNSAT soundness (`≤ std3`), zero C/CPU-ISA assumptions on the checker IR |
| **4. Pure-Lean spec, C++20 diff, & `Claims/` audit** | [`scripts/build_bounded.sh`](../../../../scripts/build_bounded.sh), [`test/t_lrat/run.sh`](../../../../test/t_lrat/run.sh), [`LratAudit{Spec,X64,Arm64}`](../../../../LeanQbeTest/T/LratAuditSpec.lean) | Lean 4 kernel (`Claims.{Core,X64,Arm64}.*`) / C++20 ASan+UBSan | Kernel-checked pure, IR, Kraken Assembly, and `AsmV2` `byteSem` theorems (`≤ std3`, `0` `sorry`, inline `#guard_msgs`) |

### 1. Standalone Compiled Native Binary & `lrat_check` CLI (`x86-64` and `AArch64`)

Emit assembly (`.s`) or a pure-Lean `AsmV2` ELF64 relocatable object (`.o`) directly from
`leanqbe` / `leanqbe-arm64`, or build the standalone Rust wrapper
[`tools/lrat/lrat_check.rs`](../../../../tools/lrat/lrat_check.rs) (which peeks at the DIMACS
header to size scratch memory, supports `--work-bytes`, `-q`, `-v`, stdin `-`, and exits `0` =
`s VERIFIED`, `1` = `s NOT VERIFIED`, `2` = CLI/I/O error):

```bash
# Build native compiler drivers and emit x86-64 / AArch64 ELF64 objects (or omit --emit=obj for .s)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- leanqbe leanqbe-arm64
.lake/build/bin/leanqbe       --emit=obj -o /tmp/lrat_x64.o   lrat_bytes
.lake/build/bin/leanqbe-arm64 --emit=obj -o /tmp/lrat_arm64.o lrat_bytes

# Build and run the standalone lrat_check CLI (x86-64 host; add --qbe for stock-QBE differential build)
bash tools/lrat/build_lrat_check.sh --out /tmp/lrat_check
/tmp/lrat_check [-v] [--work-bytes <N>] formula.cnf proof.lrat

# Run CLI unit + 5,000-step chain differential tests, guarded-page C harness, & ELF64 checks
bash tools/lrat/test_lrat_check.sh
python3 -B test/asm_elf64/verify_x64_m0.py   # includes lrat_bytes + test/lrat_bytes_main.c
python3 -B test/asm_elf64/verify_arm64_m0.py # AArch64 ELF64 + qemu-aarch64

# Stage zero-dependency static clang -O3 vs LeanQbe benchmark bundle for LRAT (lrat_chain x50)
python3 -B scripts/perf/stage_c0_8suite_static.py --arch x86_64 --suites LRAT --out-dir /tmp/c0_lrat
/tmp/c0_lrat/bin/c0_suite_runner --manifest /tmp/c0_lrat/workloads.tsv --out /tmp/c0_lrat/res.jsonl --rounds 5
```

### 2. In-Lean Native JIT / `runExec` (`tier1/` & `examples/native_lrat/`)

[`../Native/LratBytes.lean`](../Native/LratBytes.lean) packages `lratBytesModule` once as an
arch-free `QbeUnit` (`lratUnit`) and `NativeProc` (`lratProc workLen`), while
[`Amd64/Examples/NativeLratBytes.lean`](../../Amd64/Examples/NativeLratBytes.lean) and
[`Arm64/Examples/NativeLratBytes.lean`](../../Arm64/Examples/NativeLratBytes.lean) register closed
host-free `byteSem` `@[native_realization]` images (`lratReal`) for `LeanQbe.Attest.runExec`.
Hosted in [`tier1/`](../../../../tier1/lakefile.toml) with static `Tier1.Host.{X64,Arm64,None}`
bundles, [`tier1/Examples/NativeLrat.lean`](../../../../tier1/Examples/NativeLrat.lean)
(zero-ISA `.interp` fallback) and
[`tier1/Examples/NativeLratX64.lean`](../../../../tier1/Examples/NativeLratX64.lean) /
[`NativeLratArm64.lean`](../../../../tier1/Examples/NativeLratArm64.lean) expose the
`native_lrat_unsat <workLen> <cnfBytes> <prfBytes>` tactic, proving both RUP+deletion
(`rup_del_unsat`) and genuine non-RUP RAT (`non_rup_rat_bytes_unsat`, `nvRatCnf_unsat_attested`):

```bash
# Build and run native JIT (x86-64; or NativeExamplesArm64 / NativeLratArm64.lean) or zero-ISA .interp fallback
(cd tier1 && lake build --wfail NativeLrat NativeExamplesX64)
(cd tier1 && lake lean Examples/NativeLratX64.lean)
(cd tier1 && lake lean Examples/NativeLrat.lean)  # zero-ISA Tier1.Host.None .interp fallback
timeout 600 bash scripts/native_ci.sh   # full native JIT + W^X fallback CI (includes native_lrat)
```

### 3. Verified Bytecode Interpreter (`FastInterp` `Pack64VM`)

Because `lrat_check_bytes` accepts arbitrary non-wrapping addresses including base `0`, `FastInterp`
runs the `8`-function `lratBytesModule` directly (with verified `InlinePolicy.b5` prepass
`lratFiPlan` in [`SolverFiPrepass.lean`](../FastInterp/SolverFiPrepass.lean)) with zero wrapper
code. `runExec`'s `.interp` fallback also routes `lratProc` through `Pack64VM` via
[`AttestBridge.lean`](../../FastInterp/AttestBridge.lean) (`canon3BufNoOutAbi`):

```bash
# Run fastinterp_bench directly (built-in nvDimacsBytes/nvLratAcceptBytes if --cnf/--lrat omitted)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- fastinterp_bench
.lake/build/bin/fastinterp_bench lrat --cnf formula.cnf --lrat proof.lrat --work-bytes 2097152 --iters 1

# Or stage a zero-dependency static 3-lane bundle (clang -O3, LeanQbe native, Pack64VM lrat.p64)
python3 -B scripts/perf/stage_fi_8suite_static.py --arch x86_64 --suites LRAT --out-dir /tmp/fi_lrat
```

### 4. Pure-Lean Specification, C++20 Differential Suite, & `Claims/` Verification

```bash
# Build all LRAT, DIMACS, and AsmV2 Claims/ audit hubs + per-arch audit & FastInterp tests
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.Dimacs LeanQbe.Claims.X64.Lrat LeanQbe.Claims.Arm64.Lrat \
  LeanQbe.Claims.X64.AsmV2 LeanQbe.Claims.Arm64.AsmV2 \
  LeanQbeTest.T.LratAuditSpec LeanQbeTest.T.LratAuditX64 LeanQbeTest.T.LratAuditArm64 \
  LeanQbeTest.T.FastInterpCheckersTest LeanQbeTest.T.FastInterpMemKernelTest

# Run the 26-case x 5-target C++20 differential & ASan/UBSan suite against runLratCheckBytes
bash test/t_lrat/run.sh
```

---

## Proven Guarantees by Usage Mode

Every Lean theorem in `LeanQbe/Claims/`, `LratBytes/`, `Native/`, and `FastInterp/` below is
kernel-checked using only Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`; `0` `sorry`, `0` custom axioms).

| Mode / Artifact | Level | Stack Bound (`x64 / arm64`) | Headline Theorems & `Claims/` Entrypoints | What Is Proved |
| :--- | :---: | :---: | :--- | :--- |
| **Pure spec & DIMACS TCB** | **QBE** (arch-free) | — | [`Core/Dimacs`](../../../Claims/Core/Dimacs.lean) (`parseDimacs_def`, `encodeDimacs_def`, `ValidDimacsCnf_def`, `parseDimacs_encodeDimacs`), [`CheckSound`](Proofs/Lib/CheckSound.lean) (`runLratCheckBytes_sound`), [`RatSound`](Proofs/Lib/RatSound.lean) (`ratExhaustivePure_sound`, `clauseCheckPure_sound`), [`LegacyEnv`](Proofs/LegacyEnv.lean) (`lratBytesEnv_moduleOk`, `lratCheckBytes_correct`, `lratCheckBytes_encoded_correct`, `nvRatAccept_run`, `nvRatCnf_unsat`) | `ValidDimacsCnf` round-trip (`< 2^28`), full RUP+RAT+deletion pure soundness (`runLratCheckBytes = true → ∃ cnf, parseDimacs = some cnf ∧ cnf.Unsat`), exact QBE-IR `ModuleOk` & `Func.spec` (`exits = []`), plus RUP+del & non-RUP RAT non-vacuity |
| **Compiled Kraken Assembly (`lratCert`)** | **Assembly** (closed, `∀ Host`) | `≤ 2,048 B` / `≤ 2,048 B` | [`X64/Lrat`](../../../Claims/X64/Lrat.lean), [`Arm64/Lrat`](../../../Claims/Arm64/Lrat.lean) (`compiled_check`, `lrat_bytes_module_fnspec`, `lrat_check_bytes_{x64,arm64}_correct`, `lrat_check_bytes_{x64,arm64}_unsat`, `lrat_check_bytes_{x64,arm64}_{accepts,rejects}`) | Total termination, callee-saved & 3-buffer/frame separation (`nX = 0`), `ret ∈ {0, 1}`, `ret = 1 → ∃ cnf, parseDimacs = some cnf ∧ cnf.Unsat`, parser-free `ValidDimacsCnf` + `encodeDimacs` corollary, and concrete `compiled.host` accept/reject runs |
| **Fetched machine bytes (`byteSem`)** | **Assembly** (closed, host-free `stepB`) | `≤ 2,048 B` / `≤ 2,048 B` | [`X64/AsmV2`](../../../Claims/X64/AsmV2.lean), [`Arm64/AsmV2`](../../../Claims/Arm64/AsmV2.lean) (`lrat{X64,Arm64}_spec`, `lrat{X64,Arm64}_returns_accept`, `lrat{X64,Arm64}_returns_rat_accept`, `lrat{X64,Arm64}_returns_reject`, `lrat{X64,Arm64}_consistent`, `lratProc_{x64,arm64}_returns_rat_accept`); [`Amd64`](../../Amd64/Examples/NativeLratBytes.lean) / [`Arm64`](../../Arm64/Examples/NativeLratBytes.lean) `NativeLratBytes` (`lratReal`, `lrat_abiClean`) | Fetched-byte soundness grounded in `296` Intel XED blocks / `173` Arm `ISA_A64_xml` rows (`19` groups, `0` `hbuild`, `abiClean` checked), operational `ByteSteps` `Returns` witnesses for RUP+del accept (`1#64`), non-RUP RAT accept (`1#64`), & reject (`0#64`), plus non-vacuity *(note: `Claims/*/ByteSem.lean` exports standalone `Arisca`; LRAT's `byteSem` claims are exported in `Claims/*/AsmV2.lean`)* |
| **In-Lean `runExec` (`tier1/Examples/`)** | **Assembly** (`byteSem`) / **QBE** / **Kernel** | `≤ 2,048 B` (native) | [`Native/LratBytes`](../Native/LratBytes.lean) (`lratUnit`, `lrat_callSpec`, `lratProc`), [`NativeLrat`](../../../../tier1/Examples/NativeLrat.lean) & [`NativeLratX64`](../../../../tier1/Examples/NativeLratX64.lean) / [`NativeLratArm64`](../../../../tier1/Examples/NativeLratArm64.lean) (`rup_del_unsat`, `non_rup_rat_bytes_unsat`, `nvRatCnf_unsat_attested`) | Combines `≤ std3` `lratProc` + `lratReal` through `LeanQbe.Attest.runExec`: mints 1 narrow `_native_obs` or `_interp_obs` axiom on accepting runs (`0` axioms on rejections or `.kernelOnly`) |
| **`FastInterp` (`Pack64VM`)** | **QBE** + VM soundness | Heap-allocated VM frames | [`LratFiLemmas`](../FastInterp/LratFiLemmas.lean) (`lrat_check_bytes_base0_{wp,unsat_wp,detOutcome,detOutcome_unsat,encoded_unsat}`), [`SolverInstances`](../FastInterp/SolverInstances.lean) (`lratBytes_spec6At`, `lratBytes_verified6`, `lratBytes_runFastInterpRc_{exact,unsat,encoded_unsat,eq_detOutcome}`, `lratBytes_runFastInterpPackedRc_{exact,eq_detOutcome}`) | Fuel-free `Pack64VM` exact functional agreement with `runLratCheckBytes` and `detOutcome` (`1` iff `runLratCheckBytes = true`, conditional on runtime `FastInterp.compile = .ok P` and `hFit < USize.size`) plus DIMACS UNSAT soundness, with `0` base-0 wrapper functions |
| **Standalone CLI & benchmark binaries** | **Mixed** (verified IR + unverified wrapper) | Host stack | Same verified `lratBytesFns` IR | `tools/lrat/lrat_check.rs`, `test/lrat_bytes_main.c`, and live driver `.s`/`.o` linking are outside `lratCert`/`lratImg` proofs |

### Trusted Computing Base & Explicit Non-Claims

- **Soundness only — no completeness or speed guarantee:** Returning `0` is always permitted
  (malformed DIMACS/LRAT, invalid or omitted RUP/RAT hints, `mv` or `nc ≥ 2^28`, 5+ byte LEB128,
  or insufficient `work_len`). In addition, `want` computes `nc + (prf_len & 0x0fffffff) + 32`, so
  proofs with `prf_len ≥ 256 MiB` wrap that capacity estimate and may fail with `0` (soundly).
- **Binary LRAT only (not ASCII LRAT; no strict/forward/trimming modes):** Only non-strict Binary
  LRAT (`'a'`/`'d'` with zig-zag LEB128 `u < 2^28`, i.e., IDs and variables `< 2^27`) is checked.
  ASCII LRAT is not parsed, and `tools/lrat/lrat_check.rs` rejects `-S`/`--strict`/`-f`/`--forward`.
- **Trusted DIMACS specification (`parseDimacs`):** `lrat_check_bytes_*_correct` states UNSAT of
  `parseDimacs cnfBytes` (restated and round-tripped in [`Claims/Core/Dimacs.lean`](../../../Claims/Core/Dimacs.lean);
  trailing non-comment bytes return `none`). `lrat_check_bytes_*_unsat` bypasses `parseDimacs` for
  any `ValidDimacsCnf` encoded with `encodeDimacs`.
- **Kraken directives (`step1`) vs. fetched bytes (`stepB`) vs. CLI binaries:**
  `Claims/{X64,Arm64}/Lrat.lean` prove directive-level Kraken execution (`step1 Host.exe`), while
  `Claims/{X64,Arm64}/AsmV2.lean` lift `lratCert` to host-free fetched bytes (`byteSem` `stepB`)
  over relocation-free non-ELF `CodeImage`s assuming `Kraken.{X64,AArch64}` + `XedSpec`/`ArmXmlSpec`
  (with an inline readable literal pool on Arm64). Standalone CLI binaries built via
  `leanqbe lrat_bytes` / `tools/lrat/build_lrat_check.sh` / `stage_c0_8suite_static.py` additionally
  trust live driver lowering, ELF64 serialization, host linker/OS loader, and the Rust/C wrapper
  (`lrat_check.rs` checks slice non-overlap at runtime before FFI).
- **In-Lean execution & `FastInterp` runtime TCB:** `runExec` mints one observation axiom per
  accepting call (`attest/LeanQbeAttest.lean`); native JIT trusts the `23`-line `W^X` C loader
  ([`native/LeanQbeNative.lean`](../../../../native/LeanQbeNative.lean)) and OS `mmap`/`mprotect`/icache,
  while `.interpOnly` trusts Lean's compiler/runtime (`interpFlatCallBA`, with arbitrary `.interp`
  hooks permanently sealed out of `LeanQbeAttest`; direct `pack64InterpHook` calls outside
  `runExec` mint `0` axioms and depend on `Pack64VM` + `ByteArrayLE`). Compiled `Pack64VM`
  runs (`fastinterp_bench` / staged static bundles) also trust Lean's compiler/runtime,
  `ByteArrayLE`, out-of-kernel `opt_pack64_c.py` C rewrites, and `fi_pack64_rt.c`. `.kernelOnly`
  adds `0` extra axioms. Lean's kernel is trusted in all modes; C0 elaboration is **not** in
  `LratBytes`'s TCB.

---

## Relevant Performance Metrics

Performance is empirical only (not formally proved). Full raw tables and provenance live in
[`compiler_8suite_dual_arch_census.md`](../../../../docs/reports/compiler_8suite_dual_arch_census.md),
[`fastinterp_arm64_readiness.md`](../../../../docs/reports/fastinterp_arm64_readiness.md),
[`fi_clang_dispatch_sweep.md`](../../../../docs/reports/fi_clang_dispatch_sweep.md), and
[`fi_superop_8suite_census.md`](../../../../docs/reports/fi_superop_8suite_census.md).

### 1. Dual-Arch Native `.text` & Runtime (`8` Matched Fns vs. `clang -O3` on `lrat_bytes_c.c`)

Workload `lrat_chain` ([`gen_c0_workloads.py`](../../../../bench/fastinterp/gen_c0_workloads.py)) is
a deterministic `M = 2,000`-step RUP+deletion chain run `× 50` iterations (`2 MiB` work buffer,
`rc = 1`), compared against the 1-for-1 C99 mirror [`bench/fastinterp/lrat_bytes_c.c`](../../../../bench/fastinterp/lrat_bytes_c.c):

| Measurement | Architecture / Commit | LeanQbe | `clang -O3` | Ratio (`LeanQbe / clang`) | Notes |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **Static `.text` census** (`8` matched fns) | x86-64 (`6f898710a`) | `4,720 B` (`1,275` insns) | `5,058 B` (`1,385` insns) | **`0.933×`** `.text` / **`0.921×`** insns | Hot checkers beat `clang`: `lb_rup_check` `0.73×`, `lb_rat_check` `0.83×`, `lb_read_add_lits` `0.68×` |
| **Static `.text` census** (`8` matched fns) | AArch64 (`6f898710a`) | `4,532 B` (`1,042` insns) | `5,328 B` (`1,332` insns) | **`0.851×`** `.text` / **`0.782×`** insns | `stp`/`ldp` pair ratio `43.2%` vs. `37.1%`; `--no-loop-align` cuts another `-7.24%` (`364 B` NOPs) |
| **3-lane `lrat_chain` ×50** (local pinned x64) | x86-64 (`37596ed12`) | Native: `1.114×` C | `1.000×` | **`1.114×`** native (`21.860×` `FastInterp`) | `lrat.p64`: `8` fns, `948` insns, `7,768 B`, `0` cold escapes, `6/6` `rc = 1` parity |

### 2. Subsequent Compiler & `FastInterp` Optimization Highlights (Recorded on `HEAD`)

- **Backend `W2-R1` (`06be1a284` / `c73ee2621`, `sh = 0` byte-SIB folding + `P4` two-`lea` `×{6,10,12}`):**
  Trimmed x86-64 LRAT by `-32 B` `.text` (`-4` insns) and **`-4.7%` raw** pinned runtime (`-0.5%`
  `.p2align 5`-normalized median) and AArch64 LRAT by `-16 B` `.text` (`-32 B` active code, `-8`
  insns, `add x16: 21 → 13`). Earlier **`X4`** (`7d18de0ba`, profile-free `BlockLayout`) reduced
  LRAT ELF size by `-0.73%`. *(Measured in commit summaries, not yet re-run in a separate report.)*
- **`FastInterp` (`Pack64VM`) progression on `lrat_chain` (`2,272,263` raw `VM.stepSafe` steps/iter;
  `113,613,150` dispatches ×50):** Pre-`PR-V1` `fi_clang_dispatch_sweep.md` measured `359.108 ms`
  (`46.22×` C vs. `7.769 ms` `clang -O3`, `3.161 ns/op`); **`PR-V1`** (`3329d90af`, `254`-site
  128-way threaded `Pack64VM`) accelerated LRAT by **`2.34×`** (down to **`21.860×` vs. C /
  `19.626×` vs. LeanQbe** at `37596ed12`). **`FI-3` `MemKernel`** (`db464d9ee`,
  [`FastInterpMemKernelTest.lean`](../../../../LeanQbeTest/T/FastInterpMemKernelTest.lean)) matches
  **`2`** bulk-zero kernels in `lrat_check_bytes` (`memzero1` on `values`, `memzero8`/`memset8` on
  `clause_ptr`; dispatched via opcode `130` in `Pack64VMStep`), and **`W3-FI-SLOTALLOC-HOT04`** (`0d95d33c9`) packs
  **`77.4%`** of LRAT virtual slots into low slots `0..7`. *(Note: `scripts/opt_pack64_c.py` now
  defaults to `--mode 256` 256-way direct-threaded computed-goto on GCC/Clang with ISO C `switch`
  fallback; the `37596ed12` AArch64 report measured the earlier `switch`-dispatch build.)*

---

## Layout & Further Reading

| Path | Contents |
| :--- | :--- |
| [`../LratBytesProg.lean`](../LratBytesProg.lean) (`969` LOC) & [`../LratBytes.lean`](../LratBytes.lean) | `8`-fn typed QBE SSA IR checker (`lratBytesFns`) and compatibility re-export shell (plus `5` legacy shell files `LratBytes{Spec,DimacsLemmas,RupLemmas,CheckLemmas,Lemmas}.lean`) |
| [`LeanQbe/T/Examples/LratBytes/`](.) (`34` `.lean` files, `8,189` `.lean` LOC; `35` files total w/ README) | `Ref/` (`1`: [`Format.lean`](Ref/Format.lean)), `Spec/` (`12`: `Lib/{Module,TopContracts}` + `Prog/{Base,8 fn specs}`), `Proofs/` (`21`: `LegacyEnv.lean` + `Lib/` `11` DIMACS/LEB128/RUP/RAT/workspace soundness modules + `Prog/` `8` per-function WP proofs) |
| [`../Native/LratBytes.lean`](../Native/LratBytes.lean), [`../../Amd64/LratBytes.lean`](../../Amd64/LratBytes.lean), [`../../Arm64/LratBytes.lean`](../../Arm64/LratBytes.lean), [`../../Amd64/Examples/NativeLratBytes.lean`](../../Amd64/Examples/NativeLratBytes.lean), [`../../Arm64/Examples/NativeLratBytes.lean`](../../Arm64/Examples/NativeLratBytes.lean) | Arch-free `lratUnit`/`lratProc`, dual-arch Kraken `lratCert` certificates, and closed host-free `byteSem` `lratReal` realizations |
| [`NativeLrat.lean`](../../../../tier1/Examples/NativeLrat.lean), [`NativeLratX64.lean`](../../../../tier1/Examples/NativeLratX64.lean) / [`NativeLratArm64.lean`](../../../../tier1/Examples/NativeLratArm64.lean), [`examples/native_lrat/README.md`](../../../../examples/native_lrat/README.md), & [`tools/lrat/`](../../../../tools/lrat/) (`3` files) | In-Lean `runExec` showcases hosted in [`tier1/`](../../../../tier1/lakefile.toml) using static `Tier1.Host.{X64,Arm64,None}` bundles in [`tier1/Tier1/Host/`](../../../../tier1/Tier1/Host/) and standalone Rust CLI (`build_lrat_check.sh`, `lrat_check.rs`, `test_lrat_check.sh`) |
| [`test/lrat_bytes_main.c`](../../../../test/lrat_bytes_main.c), [`test/t_lrat/run.sh`](../../../../test/t_lrat/run.sh), [`LeanQbeTest/T/LratBytesTest.lean`](../../../../LeanQbeTest/T/LratBytesTest.lean), [`bench/fastinterp/lrat_bytes_c.c`](../../../../bench/fastinterp/lrat_bytes_c.c) | Guarded-page C harness, `26`-case × `5`-target C++20 ASan/UBSan differential suite, and 1-for-1 C99 benchmark baseline |

**Further reading:** [LeanQbe-README.md](../../../../LeanQbe-README.md) ·
[Kissat/README.md](../Kissat/README.md) · [bv_decide_qbe/README.md](../../../../bv_decide_qbe/README.md) ·
[Arisca/README.md](../Arisca/README.md) · [Cec/README.md](../Cec/README.md) ·
[docs/details_and_claims.md](../../../../docs/details_and_claims.md) ·
[docs/benchmark_provenance.md](../../../../docs/benchmark_provenance.md) ·
[docs/claims.d/lrat.json](../../../../docs/claims.d/lrat.json) ·
[docs/claims.d/amd64_asm_v2.json](../../../../docs/claims.d/amd64_asm_v2.json) ·
[docs/claims.d/arm64_asm_v2.json](../../../../docs/claims.d/arm64_asm_v2.json) ·
[docs/reports/t_lrat.md](../../../../docs/reports/t_lrat.md).
