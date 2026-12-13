# Verified SAT Solvers (`Kissat` & `Vibesat`)

This component provides formally verified, self-contained C0 SAT solvers compiled by
LeanQbe without external proof logging (Zero-LRAT):

- **`Kissat` (`KissatFidelity`):** A `418`-function C0 port of Kissat 4.0.4 across `41` source
  modules ([`Src/Full.lean`](Src/Full.lean) `#guard`s `418` functions, `0` externs, `0` exits;
  the `41` modules total `22,642` lines by `wc -l`, including Lean wrappers), proved sound for
  both UNSAT and SAT verdicts directly on parsed DIMACS CNF bytes.
  Intentional deviations from upstream Kissat 4.0.4 (such as local fixes to upstream bugs, formal
  memory-safety guards, and non-behavioral prefetch hints) as well as replicated upstream quirks
  are documented inline in `Src/*.lean` and tracked in
  [`docs/kissat_deviation_ledger.md`](../../../../docs/kissat_deviation_ledger.md).
  *(Trimmed from `454` to `418` live functions in merge `37596ed12` (`5ecd798af`: delete the
  `17`-fn M7 fallback solver and `19` uncalled functions). Older benchmark baselines and some
  docstrings, e.g. in `Claims/{X64,Arm64}/KissatFidelity.lean` and
  `../FastInterp/SolverInstances.lean`, still say `454`/`455`.)*
- **`Kissat` `--plain` (`cfgIdPlain`):** Exact 13-option `set_plain_options` preset
  ([`Src/Config.lean`](Src/Config.lean), [`Src/PlainMode.lean`](Src/PlainMode.lean); `462`-fn
  `kissatCfgModule`, `0` externs, `0` exits) disabling all `12` advanced preprocessing/inprocessing
  and OTFS heuristics (`stable = 2`), wired to `--plain` on the unified native CLI and verified for
  dual SAT + UNSAT soundness on both ISAs.
- **`Vibesat`:** Extends `413` frozen Kissat leaf functions ([`../Vibesat/Src/Full.lean`](../Vibesat/Src/Full.lean))
  with a `2`-function root AMO-clique pigeonhole cardinality refuter
  ([`../Vibesat/Src/Cardinality.lean`](../Vibesat/Src/Cardinality.lean)), an `18`-function GF(2)
  `VXG1` witness checker and host driver ([`../Vibesat/Src/XorGaussWasm.lean`](../Vibesat/Src/XorGaussWasm.lean)),
  and `5` search wrappers (`438` host C0 functions total) calling `1` Wasm extern
  (`vibesat_wasm_xorgauss`, shipped as an `11`-function C++20-compiled `.wasm` guest in
  [`../Vibesat/Wasm/GuestBytes.lean`](../Vibesat/Wasm/GuestBytes.lean)).

All three share the 5-argument byte-buffer ABI
`(cnf_ptr, cnf_len, work_ptr, work_len, fuel) -> u64`, consuming raw ASCII DIMACS CNF bytes and a
caller-owned work buffer, and returning `20` (UNSAT), `10` (SAT, after in-solver
`kissat_check_model`), or `0` (UNKNOWN — malformed input, insufficient workspace, or fuel
exhausted).

---

## All Ways to Use It

| Mode | Entrypoint / Script | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. Certified native CLI (`.o`)** | [`bench/kissat/build_solver.sh`](../../../../bench/kissat/build_solver.sh) `--emit obj-certified` | Linux x86-64 / AArch64 (`AsmV2` ELF64 `.o` + `kissat_cli.c`) | Closed Kraken assembly cert + kernel `emit_eq` + conditional `.text`-only `obj_sound_aligned` (`lm.relocs = []`; ELF64 serialization, `kissat_cli.c`, & linking sit outside proofs; `KissatFidelity` only) |
| **2. Native CLI (`.s` assembly)** | [`bench/kissat/build_solver.sh`](../../../../bench/kissat/build_solver.sh) `--emit asm` | Linux x86-64 / AArch64 (`KissatFidelity` or `Plain`) | Closed Kraken assembly cert at default `--inline-max 0` (uncertified if `--inline-max > 0` or `--debug`) |
| **3. Unverified C99 (`C0-direct`)** | [`bench/kissat/build_c0_direct.sh`](../../../../bench/kissat/build_c0_direct.sh) | Host `clang -O3` / ASan+UBSan | **None** — differential benchmarking, sanitizer testing, and lockstep debugging only |
| **4. Verified bytecode VM (`FastInterp`)** | `fastinterp_bench` ([`BenchMain.lean`](../../FastInterp/BenchMain.lean)) or [`stage_fi_8suite_static.py`](../../../../scripts/perf/stage_fi_8suite_static.py) | Pure-Lean `Pack64VM` (`419`-fn `kissatFiMod`, `vibesatFiAllMod`) | Fuel-free QBE-IR + VM soundness (`<= std3`), zero C/CPU-ISA assumptions on the solver binary |
| **5. In-Lean audit, `FlatInterp` & linking** | [`scripts/build_bounded.sh`](../../../../scripts/build_bounded.sh), `audit_axioms`, [`InterpKissatTest.lean`](../../../../LeanQbeTest/T/InterpKissatTest.lean) | Lean 4 kernel / `FlatInterp` / downstream certs | Kernel-checked `Claims/` theorems (`<= std3`); links into `Bitblast`, `Cec`, `AigerBmc`, `Vibesat` |

### 1 & 2. Standalone Native Binaries (`x86-64` and `AArch64`)

[`bench/kissat/build_solver.sh`](../../../../bench/kissat/build_solver.sh) compiles the solver via
LeanQbe and links it with [`bench/kissat/kissat_cli.c`](../../../../bench/kissat/kissat_cli.c).
The CLI maps both the input CNF (read-only) and workspace (read-write) between `PROT_NONE` guard
pages, grows the workspace automatically on OOM up to `--work-mb` (default `512` MiB,
`KISSAT_WORK_DEFAULT_MB` in `bench/kissat/work_sizing.h`), checks
`RLIMIT_STACK >= 65536 B`, and follows SAT Competition exit codes (`20` = `s UNSATISFIABLE`, `10` =
`s SATISFIABLE` with DIMACS `v ... 0` lines unless `-n`/`--no-model`, `0` = `s UNKNOWN`, `1` =
usage/I/O/stack-limit error):

```bash
# Certified ELF64 .o emission via AsmV2 (writes <out>.text.sha256; KissatFidelity only)
bash bench/kissat/build_solver.sh --emit obj-certified --arch x64   -o /tmp/kissat-x64
bash bench/kissat/build_solver.sh --emit obj-certified --arch arm64 -o /tmp/kissat-arm64

# Assembly (.s) emission for KissatFidelity (supports --plain and --default at runtime; --module Plain sets --plain as default)
bash bench/kissat/build_solver.sh --module KissatFidelity --arch x64 -o /tmp/kissat-x64
bash bench/kissat/build_solver.sh --module Plain --arch x64 -o /tmp/kissat-plain-x64

# Run on a DIMACS file or stdin (`-`)
/tmp/kissat-x64 [--work-mb 512] [--fuel 1000000000000000] [-n|--no-model] [--stats] input.cnf
qemu-aarch64 -L /usr/aarch64-linux-gnu /tmp/kissat-arm64 input.cnf

# End-to-end CLI smoke suite (Plain + KissatFidelity .s + obj-certified, x64 & arm64)
bash test/kissat/test_cli_solver.sh
# Differential suite (pure-Lean model, C++20/ASan/UBSan, x64/arm64 asm, stock QBE, upstream kissat)
bash test/kissat/run.sh
```

### 3. Unverified C99 Extraction (`C0-direct`)

[`bench/kissat/build_c0_direct.sh`](../../../../bench/kissat/build_c0_direct.sh) and
[`bench/kissat/extract_c0_direct.py`](../../../../bench/kissat/extract_c0_direct.py) extract the
same `418` (`--target fidelity`) or `462` (`--target plain`) C0 functions as strict C99 and compile
them with `clang` (`-O3` or `--asan` for ASan+UBSan). See
[`bench/kissat/C0_DIRECT.md`](../../../../bench/kissat/C0_DIRECT.md):

```bash
bash bench/kissat/build_c0_direct.sh --target fidelity --out-dir /tmp/c0direct
bash bench/kissat/build_c0_direct.sh --target fidelity --out-dir /tmp/c0direct --asan
python3 -B bench/kissat/check_canaries.py --include-c11 --poison-work \
  --fid-c0d /tmp/c0direct/bench_c0direct_fidelity_asan
```

### 4. Verified Bytecode Interpreter (`FastInterp` `Pack64VM`)

`FastInterp` runs `kissatFiMod` (`418` Kissat functions + `1` base-0 wrapper `kissat_solve_fi` =
`419` functions) inside a proved, fuel-free packed-bytecode VM without compiling the solver to
native machine code. (Standalone Kissat does **not** yet have a closed `byteSem` / `runExec` native
JIT realization; see [`docs/reports/kissat_bytesem_feasibility.md`](../../../../docs/reports/kissat_bytesem_feasibility.md).)

```bash
# Build and run the Lean FastInterp CLI directly on DIMACS files
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- fastinterp_bench
.lake/build/bin/fastinterp_bench kissat --work-mib 4 --check-model input.cnf

# Or stage a zero-dependency static Pack64VM + .p64 bundle (x86_64, aarch64, or both)
python3 -B scripts/perf/stage_fi_8suite_static.py --arch x86_64 --suites kissat --out-dir /tmp/fi_kissat
```

### 5. In-Lean Verification, `FlatInterp` & Downstream Consumers

```bash
# Build Kissat, Vibesat, DIMACS, and Determinism audit hubs (axioms checked inline via #guard_msgs)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.Dimacs LeanQbe.Claims.Core.VibesatGf2 LeanQbe.Claims.Core.Determinism \
  LeanQbe.Claims.X64.KissatFidelity LeanQbe.Claims.X64.KissatFidelityNv \
  LeanQbe.Claims.X64.Vibesat LeanQbe.Claims.X64.VibesatClosed \
  LeanQbe.Claims.X64.Determinism LeanQbe.Claims.X64.DeterminismVibesat \
  LeanQbe.Claims.Arm64.KissatFidelity LeanQbe.Claims.Arm64.KissatFidelityNv \
  LeanQbe.Claims.Arm64.Vibesat LeanQbe.Claims.Arm64.VibesatClosed \
  LeanQbe.Claims.Arm64.Determinism LeanQbe.Claims.Arm64.DeterminismVibesat

# Fast non-kernel dual-arch developer preflight (~0.2s warm) + FlatInterp / Vibesat FI tests
bash scripts/kissat_fast_check.sh --arch both
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbeTest.T.InterpKissatTest LeanQbeTest.T.FastInterpVibesatFiTest
```

Downstream verified modules link `kissatModule` modularly without recompiling it:
**Bitblast + Kissat** (`kbCert`, [`Claims/X64/Bitblast.lean`](../../../Claims/X64/Bitblast.lean)),
**Zero-LRAT CEC & AIGER 1.9 front doors** ([`Claims/X64/Cec.lean`](../../../Claims/X64/Cec.lean),
[`Claims/X64/CecFrontDoor19.lean`](../../../Claims/X64/CecFrontDoor19.lean)),
**`k`-step BMC** ([`Claims/X64/AigerBmc.lean`](../../../Claims/X64/AigerBmc.lean)), and
**Vibesat** ([`../Vibesat/Src/Full.lean`](../Vibesat/Src/Full.lean)).

---

## Proven Guarantees by Usage Mode

Every listed Lean theorem is kernel-checked with only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`; `0` `sorry`, `0` custom axioms).

| Variant / Mode | Level | Stack Bound (`x64 / arm64`) | Headline Theorems & `Claims/` Entrypoints | What Is Proved |
| :--- | :---: | :---: | :--- | :--- |
| **`KissatFidelity`** (`.s` / `--emit obj-certified`) | **Assembly** (closed, `∀ Host`) | `1,768 B` / `1,664 B` | [`X64/KissatFidelity`](../../../Claims/X64/KissatFidelity.lean), [`Arm64/KissatFidelity`](../../../Claims/Arm64/KissatFidelity.lean) (`entry_bound`, `module_fnspec`, `solve_bytes_unsat_{x64,arm64}`, `unsat_correct`); [`X64/KissatFidelityNv`](../../../Claims/X64/KissatFidelityNv.lean), [`Arm64/KissatFidelityNv`](../../../Claims/Arm64/KissatFidelityNv.lean) (`run_unsat`, `run_unsat_php`, `run_unsat_cdcl`, `run_sat`, `fid_{x64,arm64}_emit_eq`, `fid_{x64,arm64}_obj_sound{,_aligned}`) | Total termination, callee-saved & heap framing, `ret ∈ {0, 10, 20}`, `20 → ∃ cnf, parseDimacs = some cnf ∧ cnf.Unsat`, `10 → ∃ cnf α, parseDimacs = some cnf ∧ cnf.Sat α`; concrete unit, `PHP(3,2)`, `3v8c` CDCL (`conflicts=5, decisions=3, learned=2`) & SAT witnesses; kernel `compileModule` equality and conditional `.o` `.text` refinement (`relocs = []`) |
| **`Kissat` `--plain`** (`462` fns, `cfgIdPlain`) | **Assembly** (closed, `∀ Host`) | `1,736 B` / `1,536 B` (`1,784 B` / `1,680 B` `cfg`) | [`X64/KissatFidelity`](../../../Claims/X64/KissatFidelity.lean), [`Arm64/KissatFidelity`](../../../Claims/Arm64/KissatFidelity.lean) (`plain_preset_13_options`, `cfg_module_fnspec`, `solve_bytes_plain_{x64,arm64}`, `plain_unsat_correct`, `solve_bytes_cfg_plain_{x64,arm64}`, `run_plain_unsat`) | Exact 13-option `set_plain_options` preset (`PlainOptions13Ok`), total termination, ABI/heap framing, dual SAT + UNSAT soundness, concrete `fullCfgCert.host` UNSAT run |
| **`Vibesat`** (`438` host fns + Wasm extern) | **QBE** (closed host) + **Assembly** (guest-parametric) | `1,816 B` / `1,648 B` (guest `≤ 1,048 B` / `≤ 864 B`) | [`Core/VibesatGf2`](../../../Claims/Core/VibesatGf2.lean) (`vibesatHostModule_ok`, `vibesat_solve_bytes_unsat`, `vibesat_verify_vxg1_wp`, `vibesat_verify_vxg1_accept_nv`, `vibesat_commit_vxg1_accept_nv`, `unsat_of_xorVars_nil`, `xorVarsSound_of_parityMask`, `valid_wasm_semScc`), [`../Vibesat/Proofs/Cardinality.lean`](../Vibesat/Proofs/Cardinality.lean) (`cert`), [`X64/Vibesat`](../../../Claims/X64/Vibesat.lean), [`Arm64/Vibesat`](../../../Claims/Arm64/Vibesat.lean), [`X64/VibesatClosed`](../../../Claims/X64/VibesatClosed.lean), [`Arm64/VibesatClosed`](../../../Claims/Arm64/VibesatClosed.lean) | Host `ModuleOk`, GF(2) `3..5`-XOR parity extraction, `VXG1` verifier soundness (+ accepting `3v8c` `212 B` witness), root AMO-clique pigeonhole refuter soundness, dual SAT + UNSAT soundness when linked with any validated acyclic Wasm `XorGauss` guest (`wm.auxBytes = 0`, `LinkedCert`) |
| **Determinism** (`Kissat` & `Vibesat`) | **QBE** + **Assembly** (`∀ Host`) | Same as above | [`Core/Determinism`](../../../Claims/Core/Determinism.lean) (`kissat_reloc_checked_420`, `kissat_solve_bytes_det_ir`, `vibesat_reloc_extendRegions`, `vibesat_solve_bytes_det_ir`), [`X64/Determinism`](../../../Claims/X64/Determinism.lean), [`Arm64/Determinism`](../../../Claims/Arm64/Determinism.lean), [`X64/DeterminismVibesat`](../../../Claims/X64/DeterminismVibesat.lean), [`Arm64/DeterminismVibesat`](../../../Claims/Arm64/DeterminismVibesat.lean) | Existence of a noncomputable (`Classical.choose`) buffer-address-independent pure function `F` predicting return code, SAT model (`extractSolverModel`), and masked scalar work bytes across all `DetBuffersOk` placements (`411` phase fns + `6` entry wrappers + `kissat_init_ptrs` = `418/418` live Kissat fns; Vibesat leaves `hGuestReloc` uninstantiated on any concrete Wasm guest) |
| **`FastInterp`** (`Pack64VM`) | **QBE** + VM soundness | Heap-allocated VM frames | [`../FastInterp/SolverInstances.lean`](../FastInterp/SolverInstances.lean) (`Verified6` bundle `kissatFiDual_full_verified6`, `kissatFiDual_full_runFastInterpRc_sound`), [`../FastInterp/KissatFiPrepass.lean`](../FastInterp/KissatFiPrepass.lean) (`kissatFiOptDual_pkg_runFastInterpRc_sound`) | Dual SAT + UNSAT soundness and `detOutcome` agreement for runtime-compiled `Pack64VM` bytecode (conditional on runtime `FastInterp.compile = .ok P` and `hFit < USize.size`); Vibesat `FastInterp` theorems remain guest-parametric ([`FastInterpVibesatFiTest.lean`](../../../../LeanQbeTest/T/FastInterpVibesatFiTest.lean)) |
| **`ExportCnf`** (experimental) | **QBE** (`ir_conditional`) | — | [`ExportCnfSummary.lean`](ExportCnfSummary.lean) (`kissat_simplify_export_bytes_sound`) | `12`-fn IR wrapper proving UNSAT preservation (`cnfOut.Unsat → F0.Unsat`) **conditional** on unlinked `hMemInit` and `hLoaded` (not compiled to assembly) |
| **`C0-direct`** (`clang -O3`) | **Unverified** | Host stack | None | None — relies on unverified `extract_c0_direct.py` and `clang` |

### Trusted Computing Base & Explicit Non-Claims

- **Kraken assembly directives vs. fetched machine bytes (`byteSem`):** `KissatFidelity`
  (default and `--plain`) and `Vibesat` execution theorems operate over symbolic Kraken assembly directives
  (`step1 Host.exe`), not raw fetched bytes (`stepB`). Under `--emit obj-certified`,
  `fid_{x64,arm64}_emit_eq` and `fid_{x64,arm64}_obj_sound_aligned` tie `fullCert.code` to `AsmV2`
  `.text` bytes (conditional on `lowerDirectives = .ok lm` and `relocs = []`), while ELF64
  serialization, `kissat_cli.c`, the host linker, and the OS loader remain outside the proof.
- **Soundness only — no completeness or speed guarantee:** Returning `0` (`UNKNOWN`) is always
  allowed. A `10` (SAT) verdict proves `∃ α, cnf.Sat α`; reading and printing the `v ... 0`
  assignment in `kissat_cli.c` is outside the Lean theorem.
- **Parsers, C0 frontend, ISA models & runtimes:** `parseDimacs` (restated and round-tripped in
  [`Claims/Core/Dimacs.lean`](../../../Claims/Core/Dimacs.lean), capped at `< 2^28` vars/clauses),
  C0-to-IR elaboration (no independent C99 semantics), hand-written `Kraken.{X64,AArch64}` models,
  and Lean's kernel are trusted. Running `FastInterp` via `fastinterp_bench` additionally trusts
  Lean's compiler/runtime (and `fi_pack64_rt.c` in staged static bundles) to execute the verified
  VM faithfully.
- **Guest-parametric `Vibesat` certificates:** `Claims/{X64,Arm64}/Vibesat.lean` carry `16`
  undischarged Wasm guest hypotheses and `Claims/{X64,Arm64}/VibesatClosed.lean` is parametric over
  a validated guest `LinkedCert` (no concrete `XorGauss` `LinkedCert` is instantiated yet), and `vibesat_{x64,arm64}_run_unsat` uses a `6,144 B < 1 MiB` workspace that skips Wasm/GF(2).
- **`ExportCnf` & `C0-direct`:** `ExportCnfSummary.lean` assumes `kissatSimplifyExportLoadedSpec`
  (which already carries `cnfOut.Unsat → F0.Unsat`), proves UNSAT preservation only (not
  equisatisfiability), and has no native certificate or execution witnesses. `C0-direct` is
  completely unverified.
- **Determinism assumptions:** `F` in `Core/Determinism.lean` is noncomputable (`Classical.choose`),
  not an explicit pure reference solver. `DetBuffersOk` requires non-null buffers, 64-byte aligned
  `workPtr` (`workPtr.toNat % 64 = 0`), `2^40` address headroom (`< 2^64`), and
  `inLen + workLen < 2^56`, and compares scalar work bytes with the `42` `FullHdr` absolute pointer
  slots (plus `WasmVmCtx.mem_base` in Vibesat) masked. All `418/418` live Kissat functions are
  discharged, whereas `vibesat_solve_bytes_det_ir` / `Claims/*/DeterminismVibesat` leave
  `hGuestReloc` uninstantiated for `Vibesat`'s `11`-fn Wasm guest.

---

## Relevant Performance Metrics

Performance is empirical only (not formally proved). Full methodology, commit pins, and raw tables
live in [`docs/details_and_claims.md`](../../../../docs/details_and_claims.md) and
[`docs/benchmark_provenance.md`](../../../../docs/benchmark_provenance.md).

### Full-Archive Dual-Arch Native Benchmark (`N = 76,239 @ 15.0 s`, commit `43629c2d1`, `418`-fn `AsmV2`)

`W-GM` is the geometric mean of per-instance wall-time ratios on mutually solved instances (`20 ms`
floor; lower is faster), and `W-AM` is the total wall-time ratio on mutually solved instances.
Across all `457,434` solver executions (`76,239 × 3 solvers × 2 architectures`, `512 MiB` adaptive
workspace, `loopAlign = true`, `0` relocations), there were `0` solver-vs-solver disagreements, `0`
I/O errors, and **`100.000%` bit-exact search parity** (identical conflicts, decisions, and search
ticks) between `C4` and `C0-direct` (`63,130 / 63,130` on AMD EPYC Zen 5; `62,445 / 62,445` on Arm
Neoverse-V2). All numbers below are from
[`docs/benchmark_provenance.md`](../../../../docs/benchmark_provenance.md). The `43629c2d1` `C4`
binaries were emitted directly via `AsmV2` without re-stamping the `fid_{x64,arm64}_emit_eq`
certificates, which were last refreshed at `05e693bb3`
([`docs/details_and_claims.md`](../../../../docs/details_and_claims.md)).

![Verified Kissat Dual-Architecture Survival Curves — Full Archive (N = 76,239)](../../../../img/kissat_dual_arch_survival.svg)

| Hardware | Pipeline | Solved / 76,239 (`%`) | `PAR-2` | vs. `C1` (`W-GM / W-AM`) | vs. `C0-direct` (`W-GM / W-AM`) | Solver `.text` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **x86-64** (AMD EPYC Zen 5) | `C1` (upstream 4.0.4 `clang -O3`) | `63,239` (`82.95%`) | `5.388 s` | `1.0000× / 1.0000×` | `1.0038× / 0.9874×` | `1,008,161 B` *(bin)* |
| | `C0-direct` (`clang -O3`, unverified) | `63,137` (`82.81%`) | `5.424 s` | `0.9962× / 1.0127×` | `1.0000× / 1.0000×` | `791,869 B` *(bin)* |
| | **`C4` (`LeanQbe` native `AsmV2`)** | **`63,159`** (`82.84%`) | **`5.418 s`** | **`0.9992× / 1.0075×`** | **`1.0030× / 0.9940×`** | **`292,049 B`** |
| **AArch64** (Arm Neoverse-V2) | `C1` (upstream 4.0.4 `clang -O3`) | `62,390` (`81.83%`) | `5.708 s` | `1.0000× / 1.0000×` | `1.0350× / 1.1415×` | `712,536 B` *(bin)* |
| | `C0-direct` (`clang -O3`, unverified) | `62,490` (`81.97%`) | `5.663 s` | `0.9662× / 0.8761×` | `1.0000× / 1.0000×` | `560,120 B` *(bin)* |
| | **`C4` (`LeanQbe` native `AsmV2`)** | **`62,493`** (`81.97%`) | **`5.668 s`** | **`0.9761× / 0.8800×`** | **`1.0109× / 1.0146×`** | **`253,428 B`** |

- **Hard-bucket (`5–15 s` `C1` time) and algorithmic parity:** On `5–15 s` instances, `C4` runs at
  `0.9742× W-GM` vs. `C1` (`0.9870×` vs. `C0-direct`, `N = 1,345`) on AMD EPYC Zen 5 and
  `0.8218× W-GM` vs. `C1` (`0.9911×` vs. `C0-direct`, `N = 1,201`) on Arm Neoverse-V2. Against
  upstream `C1`, `C4` matches exact conflict counts on `61,832 / 63,012` mutual solves on Zen 5
  (conflicts GM `1.0013×`, median `1.0000×`) and `61,374 / 62,217` on Neoverse-V2 (conflicts GM
  `1.0011×`, median `1.0000×`). `C4` and `C0-direct` return `UNKNOWN` (`147`/`141` on Zen 5;
  `47`/`52` on Neoverse-V2) on instances exceeding the `512 MiB` bounded workspace.
- **Prior `obj-certified` Suite A Reconciled (`N = 1,120 @ 30.0 s`, commit `05e693bb3`, `418`-fn;
  [`docs/details_and_claims.md`](../../../../docs/details_and_claims.md)):**
  `C4 obj-certified` (`loopAlign = true`, matching `fid_{x64,arm64}_emit_eq`) solved `1,070 / 1,120`
  on Zen 5 (`PAR-2 4.258 s`, `1.0038× W-GM` vs. `C0-direct`, `1.0062× W-GM` vs. `C1` `1,075`) and
  `1,069 / 1,120` on Neoverse-V2 (`PAR-2 4.631 s`, `0.9349× W-GM` vs. `C1` `1,068`).
- **Verified `FastInterp` (`Pack64VM`, commit `37596ed12`, `419`-fn `kissat.p64`, `514,832 B`):**
  In a local x86-64 `18`-CNF smoke run (`8` PHP/3SAT + `10` canaries), `FastInterp` ran at
  `13.143×` `clang -O3` (`11.933×` LeanQbe native) with `108/108` SAT/UNSAT model parity
  ([`docs/reports/fastinterp_arm64_readiness.md`](../../../../docs/reports/fastinterp_arm64_readiness.md)).
  *(That historical report built the generated `Pack64VM` C with an earlier 128-way `switch`
  rewrite via `opt_pack64_c.py`, now retired in favor of unmodified `leanc` raw mode.)*
- **Lockstep fidelity vs. upstream Kissat 4.0.4:** On `106` deduplicated test CNFs, historical
  baseline `6f898710a` matched upstream in `83 / 99` commonly solved exact `(status, conflicts,
  search_ticks)` lockstep (`85 / 99` ticks lockstep, `0` verdict disagreements; diagnosed in
  [`docs/reports/kissat_fid_compact3_spec.md`](../../../../docs/reports/kissat_fid_compact3_spec.md)).
  Commit `a45990035` subsequently patched [`Src/Eliminate.lean`](Src/Eliminate.lean)
  (`+1/-6` LOC) and achieved **`106 / 106` exact 8-hash lockstep** with upstream Kissat 4.0.4 (`0`
  divergences).

---

## Source Layout & Further Reading

The `41` C0 source modules in `Src/` (`418` live functions, `22,642` lines by `wc -l`) share one
internal header ([`Src/Header.lean`](Src/Header.lean): `KissatDimacs` `32 B`, `FullHdr` `1,152 B`,
`M6HdrExt` `2,304 B`, `FullM6Hdr` `3,456 B`) and concatenate flatly in topological order in
[`Src/Full.lean`](Src/Full.lean) (`0` `PatchModule` layers, `0` dead slots):

| Subsystem Group (`Src/*.lean`) | Upstream Kissat Source Mirror (`.c` basenames) | Files | Live Fns |
| :--- | :--- | ---: | ---: |
| `Float64`, `Dimacs`, `Limits`, `Arena`, `Watch`, `Heap`, `Backtrack`, `Clause`, `Tiers`, `Bump`, `Internal`, `Parse` | Soft IEEE-754 + `parse`, `check`, `kimits`, `smooth`, `reluctant`, `arena`, `watch`, `vector`, `heap`, `assign`, `backtrack`, `clause`, `tiers`, `bump`, `queue`, `internal`, `flags`, `resize` | 12 | 123 |
| `PropSearch`, `Collect`, `Compact`, `Reduce`, `Deduce`, `Minimize`, `Learn`, `Analyze`, `Decide`, `Restart`, `Extend`, `Lucky` | `propsearch`, `proplit`, `trail`, `collect`, `compact`, `reduce`, `deduce`, `strengthen`, `minimize`, `shrink`, `learn`, `analyze`, `decide`, `restart`, `mode`, `extend`, `weaken`, `lucky` | 12 | 84 |
| `Vivify`, `Backbone`, `Transitive`, `Substitute`, `Dense`, `Probe` | `vivify`, `backbone`, `transitive`, `substitute`, `dense`, `propdense`, `probe` | 6 | 53 |
| `Congruence`, `Kitten`, `Sweep` | `congruence`, `kitten`, `sweep` | 3 | 74 |
| `Forward`, `Gates`, `Definition`, `Eliminate`, `Factor`, `Reorder`, `Walk` | `forward`, `gates`, `ands`, `equivalences`, `ifthenelse`, `definition`, `eliminate`, `resolve`, `factor`, `reorder`, `walk`, `warmup`, `rephase` | 7 | 79 |
| `Search` | `preprocess`, `search`, `internal` (`kissat_solve_bytes{,_seeded}`) | 1 | 5 |
| **Total (`Src/Full.lean`)** | **`kissatModule`** (`0` externs, `0` exits, acyclic) | **41** | **418** |

Directory overview: `Src/` (`46` files, incl. `Header.lean`, `HeaderElab.lean`, `Config.lean`,
`InlPolicy.lean`, `Full.lean`), `Spec/` (`527` files), `Proofs/` (`852` files), `Build/` (`699`
files — x86-64/AArch64 certificates, inlining plans, oracles), `DetReloc/` (`50` files,
address-independent determinism; `Det.RelocBoundary` `.olean` cut `-93.9%` in `333fddbc4`), `NvCdcl/` (`23` files, concrete CDCL non-vacuity run), `Ref/`
(`4` files, DIMACS & CNF specs), `Plain*.lean` (`59`-fn minimal solver), `ExportCnf*.lean`
(`ir_conditional` simplify-export wrapper), and [`../Vibesat/`](../Vibesat/) (GF(2) + cardinality
extensions).

Recent `Src/` changes:

- **`FID-R69-1`** (`53a3a73de`, merged in `f5e23d8c4`): `kissat_reduce` in
  [`Src/Reduce.lean`](Src/Reduce.lean) now jumps straight to `first_reducible` in `O(1)` instead of
  re-walking the irreducible prefix in `O(first_reducible)`, matching upstream Kissat's reduce.c.
  The new `FirstReducibleOk` invariant ([`Spec/Reduce/Base.lean`](Spec/Reduce/Base.lean),
  [`Spec/Dense/Base.lean`](Spec/Dense/Base.lean)) is established and preserved across the Kissat
  specs/proofs up to `Proofs.Full`, `DetReloc`, and `ExportCnfEntryProof0`;
  [`Proofs/Reduce/kissat_reduce.lean`](Proofs/Reduce/kissat_reduce.lean) shrank by `142` net lines.
- **`FID-R69-2`** (`912ca7418`, listed in the deviation ledger): `kissat_classify` in
  [`Src/Internal.lean`](Src/Internal.lean) intentionally fixes upstream Kissat classify.c's `0.99%`
  `bigbig` threshold to the intended `99.0%`.

**Further reading:**
- [LeanQbe-README.md](../../../../LeanQbe-README.md) — repository overview and top-level TCB summary.
- [docs/kissat_deviation_ledger.md](../../../../docs/kissat_deviation_ledger.md) — inline-annotated
  ledger of intentional deviations from upstream Kissat 4.0.4 (local bugfixes, formal memory-safety
  guards, non-behavioral prefetch hints) and replicated upstream quirks.
- [docs/details_and_claims.md](../../../../docs/details_and_claims.md) &
  [docs/benchmark_provenance.md](../../../../docs/benchmark_provenance.md) — full certificate table,
  reproduction commands, and raw benchmark provenance.
- [docs/claims.d/](../../../../docs/claims.d/) — machine-checked claim manifests
  (`kissat_fidelity.json`, `kissat.json`, `vibesat_gf2.json`).
- [bench/kissat/C0_DIRECT.md](../../../../bench/kissat/C0_DIRECT.md) — `C0-direct` extraction and
  canary workflow.
- [docs/reports/kissat_bytesem_feasibility.md](../../../../docs/reports/kissat_bytesem_feasibility.md),
  [docs/reports/fastinterp_arm64_readiness.md](../../../../docs/reports/fastinterp_arm64_readiness.md),
  and [docs/reports/kissat_fid_compact3_spec.md](../../../../docs/reports/kissat_fid_compact3_spec.md)
  — engineering notes on `byteSem` feasibility, `FastInterp` dispatch, and lockstep diffs.
