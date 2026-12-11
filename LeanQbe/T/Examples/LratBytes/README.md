# Verified Binary LRAT Proof Checker (`LratBytes`)

**`LratBytes`** is a formally verified, self-contained **Binary LRAT** unsatisfiability (UNSAT)
proof checker for ASCII DIMACS CNF formulas. It supports **RUP** clause additions, full **RAT**
additions (including 0-hint pure/blocked RAT and active-clause exhaustiveness checks), and clause
deletions (`'d'`).

`LratBytes` is written directly in **typed QBE SSA IR** (`LeanQbe.T.Notation`) in
[`../LratBytesProg.lean`](../LratBytesProg.lean) (`969` lines). `lratBytesFns` lists `8` acyclic
functions in callee-first order (`lb_parse_dimacs_header`, `lb_parse_dimacs_body`,
`lb_read_add_lits`, `lb_rat_exhaustive`, `lb_rat_check`, `lb_rup_check`, `lb_check_prf`,
`lrat_check_bytes`). [`Spec/Lib/Module.lean`](Spec/Lib/Module.lean) packages them as
`lratBytesModule` with `externs = []` and `exits = []`. *(That file's docstring still says
"6 functions"; the list has `8`.)*

- **Entry ABI (`lrat_check_bytes`):**
  `(cnf_ptr, cnf_len, prf_ptr, prf_len, work_ptr, work_len) -> {0, 1}`. `cnf` and `prf` are
  untrusted read-only byte slices that are unchanged on return. All mutable state lives in the
  caller-provided `[work_ptr, work_ptr + work_len)`. Returns `1` only when `cnf` parses as DIMACS
  and the Binary LRAT stream derives the empty clause. Returns `0` on malformed input, an invalid or
  incomplete hint, or an undersized workspace.
- **Format and workspace bounds ([`Ref/Format.lean`](Ref/Format.lean),
  [`Spec/Prog/Base.lean`](Spec/Prog/Base.lean)):** ASCII DIMACS `p cnf <mv> <nc>` with
  `mv, nc < dimacsBound = 2^28`, `'c'` comment lines, and literals `1..mv`. Binary LRAT `'a'`
  (`0x61`) / `'d'` (`0x64`) records use 1–4 byte unsigned LEB128 (`u < 2^28`; 5+ byte encodings
  are rejected). `runLratCheckBytes` requires `work_len ≥ 128` and
  `work_len ≥ fixed = 80 + v_bytes + t_bytes` (`v_bytes = ((mv + 8) / 8) * 8`,
  `t_bytes = ((4 * (mv + 1) + 7) / 8) * 8`). The workspace is split into an `80`-byte header,
  `values`, `trail`, a `u64[cap]` clause table
  (`cap = min((work_len - fixed) / 16, nc + prf_len % 2^28 + 32)`, which must exceed `nc`), and an
  `i32` literal pool.
- **Base-address agnostic:** `FastInterp` runs the `8` functions directly at base address `0`,
  with no wrapper.

A separate `5`-function IR port of the `lrat-trim` checking kernel (`br_*` functions) lives in
[`../LratTrimProg.lean`](../LratTrimProg.lean). It is a compiler test program and is not part of
the verified `LratBytes` checker.

---

## Ways to Use It

| Mode | Entrypoint / Script | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. Standalone native `.s` / ELF64 `.o` / CLI** | `leanqbe` / `leanqbe-arm64` (program `lrat_bytes`), [`build_lrat_check.sh`](../../../../tools/lrat/build_lrat_check.sh), [`stage_c0_8suite_static.py`](../../../../scripts/perf/stage_c0_8suite_static.py) | Linux x86-64 / AArch64 | The IR is verified and compiled by `LeanQbe.T` (`lratCert`). The CLI wrapper, driver lowering, ELF serialization, and linking are outside the proofs |
| **2. In-Lean `runExec`** | [`NativeLrat.lean`](../../../../tier1/Examples/NativeLrat.lean), [`NativeLratX64.lean`](../../../../tier1/Examples/NativeLratX64.lean) / [`NativeLratArm64.lean`](../../../../tier1/Examples/NativeLratArm64.lean) in `tier1/` | Native `byteSem` JIT, `.interp`, or `.kernelOnly` | Closed host-free `byteSem` realizations (`lratReal`, `≤ std3`, `0` `hbuild`). `runExec` adds one observation axiom per accepting run |
| **3. Verified bytecode VM (`FastInterp`)** | `fastinterp_bench lrat` ([`BenchMain.lean`](../../FastInterp/BenchMain.lean)), [`stage_fi_8suite_static.py`](../../../../scripts/perf/stage_fi_8suite_static.py) | Pure-Lean `Pack64VM` | Return code exactly equals `runLratCheckBytes`, plus DIMACS UNSAT soundness (`≤ std3`) |
| **4. Pure spec, `Claims/` audit, C++20 differential** | [`build_bounded.sh`](../../../../scripts/build_bounded.sh), [`test/t_lrat/run.sh`](../../../../test/t_lrat/run.sh) | Lean kernel / C++20 (ASan+UBSan under `clang++`) | Kernel-checked pure, IR, Kraken Assembly, and `byteSem` theorems (`≤ std3`) |

### 1. Standalone Native Code and the `lrat_check` CLI

`leanqbe` / `leanqbe-arm64` emit assembly by default, or an ELF64 relocatable object with
`--emit=obj -o <out.o>`. [`tools/lrat/`](../../../../tools/lrat/) has three files:

- `build_lrat_check.sh [--qbe] [--rebuild] [--out <path>]` builds the Rust wrapper.
- `lrat_check.rs` is the wrapper. It sizes scratch memory from the DIMACS header and accepts
  `-q`, `-v`, `--work-bytes <N>`, and `-` for stdin. It rejects `-S`/`--strict` and
  `-f`/`--forward`. Exit codes: `0` = `s VERIFIED`, `1` = `s NOT VERIFIED`, `2` = CLI/I/O error.
- `test_lrat_check.sh` runs the wrapper's unit tests, CLI edge cases, a differential check against
  stock QBE, and a synthetic 5000-step chain.

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- leanqbe leanqbe-arm64
.lake/build/bin/leanqbe       --emit=obj -o /tmp/lrat_x64.o   lrat_bytes
.lake/build/bin/leanqbe-arm64 --emit=obj -o /tmp/lrat_arm64.o lrat_bytes

bash tools/lrat/build_lrat_check.sh --out /tmp/lrat_check   # add --qbe for the stock-QBE build
/tmp/lrat_check [-q] [-v] [--work-bytes <N>] formula.cnf proof.lrat
bash tools/lrat/test_lrat_check.sh

# Link lrat_bytes against the guarded-page C harness test/lrat_bytes_main.c (and other programs)
python3 -B test/asm_elf64/verify_x64_m0.py
python3 -B test/asm_elf64/verify_arm64_m0.py   # runs under qemu-aarch64

# Static clang -O3 vs LeanQbe bundle for the LRAT suite (lrat_chain x50)
python3 -B scripts/perf/stage_c0_8suite_static.py --arch x86_64 --suites LRAT --out-dir /tmp/c0_lrat
/tmp/c0_lrat/bin/fi_suite_runner --manifest /tmp/c0_lrat/workloads.tsv --out /tmp/c0_lrat/res.jsonl --rounds 5
```

### 2. In-Lean `runExec` (`tier1/`)

[`../Native/LratBytes.lean`](../Native/LratBytes.lean) packages `lratBytesModule` as the
arch-free `QbeUnit` `lratUnit` and proves `lrat_callSpec` / `lratProc` once at the QBE-IR level.
[`Amd64/Examples/NativeLratBytes.lean`](../../Amd64/Examples/NativeLratBytes.lean) and
[`Arm64/Examples/NativeLratBytes.lean`](../../Arm64/Examples/NativeLratBytes.lean) register
closed host-free `@[native_realization]` images (`lratReal`). In `tier1/`, `NativeLrat.lean`
(`Tier1.Host.None`, `.interp`) defines the `native_lrat_unsat <workLen> <cnf> <prf>` tactic.
It and `NativeLratX64.lean` / `NativeLratArm64.lean` (`Tier1.Host.{X64,Arm64}` in
[`tier1/Tier1/Host/`](../../../../tier1/Tier1/Host/)) all use the tactic to prove `rup_del_unsat`,
`non_rup_rat_bytes_unsat`, and `nvRatCnf_unsat_attested`, and to check rejection
(`invalid_rup_rejected`, `omitted_rat_hint_rejected`).
[`examples/native_lrat/README.md`](../../../../examples/native_lrat/README.md) is a pointer to
these `tier1/` files.

```bash
(cd tier1 && lake build --wfail NativeLrat NativeExamplesX64)   # or NativeExamplesArm64
(cd tier1 && lake lean Examples/NativeLratX64.lean)
(cd tier1 && lake lean Examples/NativeLrat.lean)                # Tier1.Host.None .interp
timeout 600 bash scripts/native_ci.sh                           # includes NativeLrat{X64,Arm64}
```

### 3. Verified Bytecode Interpreter (`FastInterp` `Pack64VM`)

`fastinterp_bench lrat` runs `lratBytesModule` with the verified `InlinePolicy.b5` prepass plan
`lratFiPlan` ([`SolverFiPrepass.lean`](../FastInterp/SolverFiPrepass.lean)). It uses built-in
vectors when `--cnf`/`--lrat` are omitted.
[`AttestBridge.lean`](../../FastInterp/AttestBridge.lean) (`canon3BufNoOutAbi`) proves that
`Pack64` returns the same `(rc, outs)` as `interpFlatCallBA`, the evaluator behind `runExec`'s
`.interp` path, for no-output 6-argument procedures such as `lratProc`.

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- fastinterp_bench
.lake/build/bin/fastinterp_bench lrat --cnf formula.cnf --lrat proof.lrat --work-bytes 2097152 --iters 1
python3 -B scripts/perf/stage_fi_8suite_static.py --arch x86_64 --suites LRAT --out-dir /tmp/fi_lrat
```

### 4. Pure Specification, `Claims/` Hubs, and C++20 Differential Suite

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.Dimacs LeanQbe.Claims.X64.Lrat LeanQbe.Claims.Arm64.Lrat \
  LeanQbe.Claims.X64.AsmV2 LeanQbe.Claims.Arm64.AsmV2 \
  LeanQbeTest.T.LratAuditSpec LeanQbeTest.T.LratAuditX64 LeanQbeTest.T.LratAuditArm64 \
  LeanQbeTest.T.FastInterpCheckersTest LeanQbeTest.T.FastInterpMemKernelTest

# 26 diffCases (LeanQbeTest/T/LratBytesTest.lean) x 5 targets (pre, aarch64, scalar64, avx2, avx512)
bash test/t_lrat/run.sh
```

---

## Proven Guarantees

The Lean theorems below in `LeanQbe/Claims/`, `LratBytes/`, `Native/`, and `FastInterp/` use only
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The exception is the
`runExec` row, which explicitly adds observation axioms.

| Artifact | Level | Stack Bound | Headline Theorems | What Is Proved |
| :--- | :---: | :---: | :--- | :--- |
| **Pure spec & DIMACS TCB** | QBE (arch-free) | — | [`Core/Dimacs`](../../../Claims/Core/Dimacs.lean) (`parseDimacs_def`, `encodeDimacs_def`, `ValidDimacsCnf_def`, `parseDimacs_encodeDimacs`), [`CheckSound`](Proofs/Lib/CheckSound.lean) (`runLratCheckBytes_sound`), [`RatSound`](Proofs/Lib/RatSound.lean) (`ratExhaustivePure_sound`, `clauseCheckPure_sound`), [`LegacyEnv`](Proofs/LegacyEnv.lean) (`lratBytesEnv_moduleOk`, `lratCheckBytes_correct`, `lratCheckBytes_encoded_correct`, `nvRatAccept_run`, `nvRatCnf_unsat`) | DIMACS round-trip, RUP+RAT+deletion pure soundness (`runLratCheckBytes = true → ∃ cnf, parseDimacs = some cnf ∧ cnf.Unsat`), QBE-IR `ModuleOk`, and RUP and non-RUP RAT non-vacuity |
| **Kraken Assembly (`lratCert`)** | Assembly (`∀ Host`) | `2048` (x64 / arm64) | [`X64/Lrat`](../../../Claims/X64/Lrat.lean), [`Arm64/Lrat`](../../../Claims/Arm64/Lrat.lean) (`compiled_check`, `lrat_bytes_module_fnspec`, `lrat_check_bytes_{x64,arm64}_{correct,unsat,accepts,rejects}`) | Termination, callee-saved and buffer separation, return value in `{0, 1}`, return `1` implies `parseDimacs = some cnf ∧ cnf.Unsat`, the parser-free `ValidDimacsCnf` / `encodeDimacs` corollary, and concrete accept/reject runs |
| **Fetched machine bytes (`byteSem`)** | Assembly (host-free `stepB`) | `2048` | [`X64/AsmV2`](../../../Claims/X64/AsmV2.lean), [`Arm64/AsmV2`](../../../Claims/Arm64/AsmV2.lean) (`lrat{X64,Arm64}_{spec,returns_accept,returns_rat_accept,returns_reject,consistent}`, `lratProc_{x64,arm64}_returns_rat_accept`); `NativeLratBytes` (`lratReal`, `lrat_abiClean`) | Byte-level soundness over the Intel XED (`XedSpec`) and Arm `ISA_A64_xml` (`ArmXmlSpec`) decode tables, plus `ByteSteps` witnesses that return `1` for RUP+deletion and non-RUP RAT accepts and `0` for a reject. `Claims/*/ByteSem.lean` covers other programs; the LRAT `byteSem` claims live in `AsmV2.lean` |
| **In-Lean `runExec`** | Assembly / QBE / kernel | `2048` (native) | [`Native/LratBytes`](../Native/LratBytes.lean) (`lratUnit`, `lrat_callSpec`, `lratProc`); tier1 `NativeLrat*` (`rup_del_unsat`, `non_rup_rat_bytes_unsat`, `nvRatCnf_unsat_attested`) | `lratProc` + `lratReal` through `LeanQbe.Attest.runExec`. Each accepting run adds one `_native_obs` / `_interp_obs` axiom; rejecting runs and `.kernelOnly` add none |
| **`FastInterp` (`Pack64VM`)** | QBE + VM soundness | VM frames | [`LratFiLemmas`](../FastInterp/LratFiLemmas.lean) (`lrat_check_bytes_base0_{wp,unsat_wp,detOutcome,detOutcome_unsat,encoded_unsat}`), [`SolverInstances`](../FastInterp/SolverInstances.lean) (`lratBytes_spec6At`, `lratBytes_runFastInterpRc_{exact,unsat,encoded_unsat,eq_detOutcome}`, `lratBytes_runFastInterpPackedRc_{exact,eq_detOutcome}`) | `rc = if runLratCheckBytes cnf prf n then 1 else 0`, given `FastInterp.compile lratBytesModule = .ok P` and `cnf.size + prf.size + n < USize.size`, plus DIMACS UNSAT soundness |
| **CLI and benchmark binaries** | Mixed | Host stack | Same `lratBytesFns` IR | `tools/lrat/lrat_check.rs`, `test/lrat_bytes_main.c`, and driver `.s`/`.o` linking are not covered by the proofs |

### Trusted Computing Base and Non-Claims

- **Soundness only:** returning `0` is always allowed: malformed input, bad or missing hints,
  `mv`/`nc ≥ 2^28`, 5+ byte LEB128, or too little workspace. The capacity estimate uses
  `prf_len % 2^28`, so proofs of 256 MiB or more can fail (soundly).
- **Binary LRAT only:** non-strict `'a'`/`'d'` records only. ASCII LRAT is not parsed, and there
  are no strict, forward, or trimming modes.
- **Trusted DIMACS spec:** `lrat_check_bytes_*_correct` concludes UNSAT of `parseDimacs cnfBytes`
  (restated in [`Claims/Core/Dimacs.lean`](../../../Claims/Core/Dimacs.lean)).
  `lrat_check_bytes_*_unsat` avoids `parseDimacs` for any `ValidDimacsCnf` encoded with
  `encodeDimacs`.
- **Assembly vs. bytes vs. binaries:** `Claims/{X64,Arm64}/Lrat.lean` prove Kraken execution at
  the directive level (`step1`). `Claims/{X64,Arm64}/AsmV2.lean` lift this to fetched bytes
  (`stepB`) over relocation-free, non-ELF `CodeImage`s, trusting the Kraken ISA semantics and the
  XED / Arm XML specs. Standalone binaries also trust driver lowering, ELF64 serialization, the
  linker and loader, and the Rust/C wrapper.
- **Runtime TCB:** `runExec` (`attest/LeanQbeAttest.lean`) is the only code that mints observation
  axioms. The native path trusts the `W^X` loader in
  [`native/LeanQbeNative.lean`](../../../../native/LeanQbeNative.lean) and OS
  `mmap`/`mprotect`. The `.interp` path trusts Lean's compiler and runtime. Compiled `Pack64VM`
  runs (`fastinterp_bench`, staged bundles) also trust unmodified `leanc` C and
  `scripts/perf/fi_pack64_rt.c`. The Lean kernel is trusted in all modes.

---

## Performance (empirical, not proved)

Sources: [`compiler_8suite_dual_arch_census.md`](../../../../docs/reports/compiler_8suite_dual_arch_census.md)
(`6f898710a`), [`fastinterp_arm64_readiness.md`](../../../../docs/reports/fastinterp_arm64_readiness.md)
(`37596ed12`), [`fi_clang_dispatch_sweep.md`](../../../../docs/reports/fi_clang_dispatch_sweep.md),
and [`fi_superop_8suite_census.md`](../../../../docs/reports/fi_superop_8suite_census.md). Workload
`lrat_chain` is generated by [`gen_c0_workloads.py`](../../../../bench/fastinterp/gen_c0_workloads.py)
and runs `× 50` with a `2 MiB` work buffer. The baseline is the C mirror
[`bench/fastinterp/lrat_bytes_c.c`](../../../../bench/fastinterp/lrat_bytes_c.c).

| Measurement | Source | LeanQbe | `clang -O3` | Ratio |
| :--- | :--- | :---: | :---: | :---: |
| x86-64 `.text`, `8` matched fns | census (`6f898710a`) | `4,720 B` / `1,275` insns | `5,058 B` / `1,385` insns | `0.933×` bytes / `0.921×` insns |
| AArch64 `.text`, `8` matched fns | census (`6f898710a`) | `4,532 B` / `1,042` insns | `5,328 B` / `1,332` insns | `0.851×` bytes / `0.782×` insns |
| x86-64 `lrat_chain` ×50 runtime (smoke run) | readiness report §5 (`37596ed12`) | native `1.114×` C; `FastInterp` `21.860×` C (`19.626×` native) | `1.000×` | `6/6` parity |

- **Static census details (`6f898710a`):** `lb_rup_check` `0.73×`, `lb_rat_check` `0.83×` (x64),
  `lb_read_add_lits` `0.68×` (x64). `--no-loop-align` cuts AArch64 LRAT `.text` by `7.24%`.
- **`lrat.p64` bytecode (`37596ed12`):** `8` functions, `948` instructions, `7,768 B`, `0` cold
  escapes.
- **Commit-message results:** W2-R1 (`c73ee2621`, merged in `06be1a284`): x86-64 LRAT `-32 B`
  `.text` (`-4` insns) and `-4.7%` raw pinned runtime; AArch64 LRAT `-16 B` `.text` (`-8` insns,
  `add x16` `21 → 13`). X4 (`7d18de0ba`): LRAT ELF `-0.73%`. PR-V1 (`3329d90af`, 128-way threaded
  `Pack64VM`): LRAT `2.34×`. FI-3 (`db464d9ee`): `2` `MemKernel` hits in LRAT, `memzero1` +
  `memzero8` raw and `memzero1` + `memset8` after the prepass (per
  [`FastInterpMemKernelTest.lean`](../../../../LeanQbeTest/T/FastInterpMemKernelTest.lean)).
  W3-FI-SLOTALLOC-HOT04 (`0d95d33c9`): `77.4%` of LRAT slots packed into `0..7`.
- **Pre-PR-V1 dispatch sweep** (`fi_clang_dispatch_sweep.md`, base `85e13ad97`): `lrat_chain`
  makes `113,613,150` dispatches (`2,272,263 × 50`). The best flag set took `359.108 ms`
  (`46.22×` the C run of `7.769 ms`, `3.161 ns/op`).
- The `37596ed12` report measured an earlier 128-way `switch` build from the retired
  `scripts/opt_pack64_c.py` rewriter (unmodified `leanc` raw mode is now canonical).

---

## Layout and Further Reading

| Path | Contents |
| :--- | :--- |
| [`../LratBytesProg.lean`](../LratBytesProg.lean), [`../LratBytes.lean`](../LratBytes.lean) | The `8`-function IR (`lratBytesFns`) and a re-export shell. `5` other legacy re-export shells: `../LratBytes{Spec,DimacsLemmas,RupLemmas,CheckLemmas,Lemmas}.lean` |
| This directory (`34` `.lean` files, `8,212` lines) | `Ref/` (`1`: [`Format.lean`](Ref/Format.lean)); `Spec/` (`12`: `Lib/{Module,TopContracts}`, the `Prog.lean` hub, `Prog/Base.lean`, and `8` per-function specs); `Proofs/` (`20`: `LegacyEnv.lean`, the `Prog.lean` hub, `10` `Lib/` soundness modules, and `8` per-function `Prog/` proofs); `Build/Flat.lean` (materialized `TFlatFn` data) |
| [`../Native/LratBytes.lean`](../Native/LratBytes.lean), [`../../Amd64/LratBytes.lean`](../../Amd64/LratBytes.lean), [`../../Arm64/LratBytes.lean`](../../Arm64/LratBytes.lean), [`../../Amd64/Examples/NativeLratBytes.lean`](../../Amd64/Examples/NativeLratBytes.lean), [`../../Arm64/Examples/NativeLratBytes.lean`](../../Arm64/Examples/NativeLratBytes.lean) | `lratUnit`/`lratProc`, the dual-arch `lratCert` certificates, and the `byteSem` `lratReal` realizations |
| [`test/lrat_bytes_main.c`](../../../../test/lrat_bytes_main.c), [`test/t_lrat/run.sh`](../../../../test/t_lrat/run.sh), [`LeanQbeTest/T/LratBytesTest.lean`](../../../../LeanQbeTest/T/LratBytesTest.lean), [`bench/fastinterp/lrat_bytes_c.c`](../../../../bench/fastinterp/lrat_bytes_c.c) | Guarded-page C harness, `26`-case × `5`-target C++20 differential suite, and the C benchmark baseline |

**Further reading:** [LeanQbe-README.md](../../../../LeanQbe-README.md) ·
[docs/details_and_claims.md](../../../../docs/details_and_claims.md) ·
[docs/benchmark_provenance.md](../../../../docs/benchmark_provenance.md) ·
[docs/claims.d/lrat.json](../../../../docs/claims.d/lrat.json) ·
[docs/reports/t_lrat.md](../../../../docs/reports/t_lrat.md) (historical design note).
