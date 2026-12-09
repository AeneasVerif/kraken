# Hardware Equivalence & Bounded Model Checking (`Cec`, `AigerWitness`, `AigerBmc`)

This component provides five formally verified, zero-LRAT dual-arch Assembly C0 hardware checkers
compiled by LeanQbe to x86-64 and AArch64, plus pure-C0 inductive-invariant and Wasm-SFI IC3/PDR
checkers (`IndInv/` / `WasmPdr/`) and pure-Lean sequential circuit and structural-Verilog lowering
theories:

- **`Cec` (combinational FRAIG/SAT equivalence, `cec_check_bytes`):** A `39`-function acyclic C0
  core ([`Src/Module.lean`](Src/Module.lean): `Header` `6` + `AigStrash` `4` + `ConeSat` `13` +
  `ConeSim` `4` + `Driver` `12`; `240 B` `CecCtx`, `0` exits) linked modularly onto `418`-fn
  [`Kissat`](../Kissat/README.md) and `63`-fn [`Bitblast`](../../../../bv_decide_qbe/README.md)
  Core (`520` live functions in `cecLinkedMod`/`cecPlanLinkedMod`, `0` externs). Checks a binary
  `CEC2` miter (`0x32434543`) using an untrusted `CEH2` hint stream (`0x32484543`: strashing,
  exhaustive `k ≤ 12` cut simulation, Kitten Tier-1 / Kissat Tier-2 cone SAT refutation,
  `OP_OUTPUT_SAT`, `OP_CEX_PI`), returning `20` (`MiterEquiv`), `10` (`MiterNonEquiv`), or `0`
  (`UNKNOWN`/reject). *(Kissat was trimmed from `454` to `418` live functions at `37596ed12`;
  older `Claims/` docstrings still cite pre-trim totals `556`/`576`/`584`/`580`/`620`, i.e., `+36`
  each.)*
- **`CecFrontDoor` & `CecFrontDoor19` (AIGER 1.0/1.9 + `RMAP1` pair front doors):**
  `CecFrontDoor` ([`FrontDoor/Src/Module.lean`](FrontDoor/Src/Module.lean), `20` C0 functions:
  `19`-fn reducer + `cec_check_aiger_pair`, `64 B` `CecPairDesc`, `200 B` `FdCtx`; linked → `540`
  live fns) parses two binary AIGER circuits (`aig M I L O A`) plus an `RMAP1` latch/PI-constant
  map into a 1-step `CEC2` miter and calls `cec_check_bytes`. `CecFrontDoor19`
  ([`FrontDoor19/Src/Module.lean`](FrontDoor19/Src/Module.lean), `28` C0 functions: `27`-fn reducer
  + `cec_check_aiger19_pair`; linked → `548` live fns) adds 9-field AIGER 1.9 (`B/C/J/F`), skips
  `B/J/F`, rejects `C > 0` constraints, and enforces `ResetCompat` via `fd19_check_resets`.
- **`CecHybrid` + materialized `310`-fn Wasm guest (`cec_check_bytes_hybrid`):** Adds `14`
  `ArtBridge` functions ([`Src/HybModule.lean`](Src/HybModule.lean), `53` C0 fns total; `48 B`
  `CecHybDesc`, `OP_EQUIV_ART_CUT`, `OP_RE_STRASH`, `OP_EQUIV_ART_CUT_AUX`) linked with `114`-fn
  `Bitblast + ARiSCA` (`baHostMod`) and `417`-fn deduplicated `Kissat` (`u64_mul128` shared with
  [`ARiSCA`](../Arisca/README.md)) → `584` live host functions calling `1` Wasm extern
  (`arisca_wasm_solve_aig`), closed in `CecHybridGuest` with the materialized `310`-function C++20
  ARiSCA Wasm32 guest (`894` fns combined) for `1 ≤ w ≤ 128`-bit algebraic cuts inside Wasm SFI.
- **`AigerWitness` (`aig_check_witness`):** Standalone `23`-function HWMCC safety-witness checker
  ([`Witness/Src/Module.lean`](Witness/Src/Module.lean); `48 B` `WitDesc`, `168 B` `WcCtx`, `0`
  externs/exits, zero Kissat/Kitten) returning `10` (`BadReachableAt`) or `0`.
- **`AigerBmc` (`aig_bmc`):** `24`-function `k`-step bounded model checker
  ([`Bmc/Src/Module.lean`](Bmc/Src/Module.lean); `48 B` `BmcDesc`/`BmcCtx`; linked onto
  `cecPlanLinkedMod` → `544` live fns) unrolling an AIGER 1.9 safety property over cycles `0..k`
  into `CEC2` for `cec_check_bytes` (`0` new SAT proofs), returning `20` (`SafeUpTo prop k`),
  `10` (`∃ t ≤ k, BadReachableAt prop t`), or `0`.
- **`IndInv` & `WasmPdr` ([`IndInv/`](IndInv/), [`IndInv/WasmPdr/Bridge.lean`](IndInv/WasmPdr/Bridge.lean)):**
  A `547`-function pure-C0 inductive-invariant checker (`aigIndInvLinkedMod`) proving unbounded
  safety (`SafeAlways`) from an untrusted invariant certificate, linked with a kernel-verified
  `35`-function Wasm-SFI C++20 IC3/PDR guest (`pdrWasmMod`) + `1` host wrapper into closed
  `583`-function `aigPdrLinkedMod` (`0` externs, `0` exits) and `36`-function `pdrWasmFiMod` for
  `FastInterp` (`paradigmC_wasmPdr_certify_sound`).
- **Pure-Lean `Netlist` & `Seq` theories ([`Netlist/`](Netlist/), [`Seq/`](Seq/)):** Total
  structural gate-level Verilog parser ([`Netlist/Parser.lean`](Netlist/Parser.lean)), cell library
  separating async/sync resets (`DFF_ARST` vs. `DFF_SRST`), clock/reset tracer, Kahn-toposort
  lowerer (`lower_step_sound`), and hierarchical bridge ([`Netlist/Hier.lean`](Netlist/Hier.lean)),
  plus `k`-induction ([`Seq/KInduction.lean`](Seq/KInduction.lean)), self-composition
  noninterference ([`Seq/SelfComp.lean`](Seq/SelfComp.lean)), and ternary-`X` refinement
  ([`Seq/TernaryX.lean`](Seq/TernaryX.lean)).

---

## All Ways to Use It

| Mode | Entrypoint / Script | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. Standalone native CLIs (`tools/cec/`)** | [`build_cec_cli.sh`](../../../../tools/cec/build_cec_cli.sh), [`build_cec_pair_cli.sh`](../../../../tools/cec/build_cec_pair_cli.sh), [`build_cec_hyb_cli.sh`](../../../../tools/cec/build_cec_hyb_cli.sh) + [`cec_sweep_gen.cpp`](../../../../tools/cec/cec_sweep_gen.cpp), [`cec_hyb_gen.cpp`](../../../../tools/cec/cec_hyb_gen.cpp), [`cec_shard.py`](../../../../tools/cec/cec_shard.py) | Linux x86-64 / AArch64 (`cec_cli`, `cec_pair_cli`, `cec_hyb_cli`) | Closed Kraken Assembly certs + kernel `emit_eq` for checkers (conditional `.text`-only `obj_sound` with `lm.relocs = []` on `CecFrontDoor`/`19`/`AigerWitness`/`AigerBmc`; ELF64 container serialization, C CLI drivers, linking, and sweepers/sharding tools are outside proofs) |
| **2. In-Lean native JIT / `runExec`** | [`tier1/Examples/NativeCec/`](../../../../tier1/Examples/NativeCec/CecCore.lean) ([guide](../../../../examples/native_cec/README.md); `cecProc`, `cecFdProc`, `LeanQbe.Attest.runExec`) | Linux x86-64 / AArch64 `byteSem` JIT or `.interp` / `.kernelOnly` fallback | Closed host-free `byteSem` realizations (`cecReal*`, `cecFdReal*`) + `≤ std3` `QbeUnit`; `runExec` mints 1 narrow observation axiom (`.kernelOnly`: `0`) |
| **3. Experimental `cec_decide` tactic** | `cec_decide` / `bv_decide_qbe (cec := true)` ([`bv_decide_qbe/`](../../../../bv_decide_qbe/README.md)) | In-process `libcec_qbe.so` (`CecFFI.lean`) | `≤ std3` via kernel `Cec.verifyBvpFraig` when AIG `gates ≤ 256`; mints per-goal `_leanqbe.cec_check.ax` on larger miters |
| **4. Verified bytecode VM (`FastInterp`)** | `fastinterp_bench cec` ([`BenchMain.lean`](../../FastInterp/BenchMain.lean)), [`stage_fi_8suite_static.py`](../../../../scripts/perf/stage_fi_8suite_static.py) | Pure-Lean `Pack64VM` (`521`-fn `cec.p64`; also `cecFdFi`, `cecHybFi`) | Fuel-free QBE-IR + VM soundness (`≤ std3`), zero C/CPU-ISA assumptions on the checker binary |
| **5. Pure-Lean `Netlist` / `Seq` & `Claims/`** | [`scripts/build_bounded.sh`](../../../../scripts/build_bounded.sh), [`Netlist/Lower.lean`](Netlist/Lower.lean), [`test/cec/run_smoke.sh`](../../../../test/cec/run_smoke.sh) | Lean 4 kernel (`Claims.{Core,X64,Arm64}.*`) | Kernel-checked `Claims/` and `Netlist`/`Seq` theorems (`≤ std3`, `0` `sorry`, inline `#guard_msgs`) |

### 1. Standalone Native CLIs & Untrusted Sweeper / Sharding Tools (`tools/cec/`)

Build the verified checkers (certified `EmitData` / `FrontDoorEmitData` / `HybEmitData` +
`GuestEmit` assembly linked with strict C99 drivers using `PROT_NONE` guard pages; exit codes
`20` = EQUIV, `10` = CEX/NON-EQUIV, `0` = UNKNOWN, `1` = CLI/I/O error) and the untrusted C++20
hint generators (`cec_sweep_gen`, `cec_hyb_gen`):

```bash
# Build verified x64 (or --arch arm64) checker binaries + untrusted C++20 sweepers
bash tools/cec/build_cec_cli.sh      --arch x64 -o /tmp/cec_cli
bash tools/cec/build_cec_pair_cli.sh --arch x64 -o /tmp/cec_pair_cli
bash tools/cec/build_cec_hyb_cli.sh  --arch x64 -o /tmp/cec_hyb_cli
make -C tools/cec BUILD=/tmp/cec_tools_build

# (a) Combinational AIGER pair -> CEC2 -> untrusted FRAIG hints -> verified cec_cli
python3 -B tools/cec/aig2cec2.py --aig0 gold.aig --aig1 impl.aig -o /tmp/miter.cec2
/tmp/cec_tools_build/cec_sweep_gen /tmp/miter.cec2 /tmp/miter.ceh2 --mode fraig -j 4
/tmp/cec_cli /tmp/miter.cec2 /tmp/miter.ceh2 --work-mb 256

# (b) Direct AIGER 1.0/1.9 sequential/combinational pair via RMAP1 + verified cec_pair_cli
python3 -B tools/cec/aig_rmap_gen.py --aig0 gold.aig --aig1 impl.aig -o /tmp/map.rmap
/tmp/cec_pair_cli gold.aig impl.aig /tmp/map.rmap /tmp/miter.ceh2 --work-mb 256

# (c) Wide multiplier / MAC miter via hybrid ARiSCA sweeper + verified cec_hyb_cli
/tmp/cec_tools_build/cec_hyb_gen /tmp/miter.cec2 /tmp/miter.ceh2 --art-cut -j 4
/tmp/cec_hyb_cli /tmp/miter.cec2 /tmp/miter.ceh2 --work-mb 256 --ar-work-mb 64 --wasm-mb 256

# (d) Parallel COI-clustered sharding (--auto-shards) on CEC2 or AIGER 1.9 pairs
python3 -B tools/cec/cec_shard.py run --aig0 gold.aig --aig1 impl.aig \
  --auto-shards --trim-coi --hybrid --art-cut -j 4 --sweeper /tmp/cec_tools_build/cec_hyb_gen \
  --cec-cli /tmp/cec_cli --cec-hyb-cli /tmp/cec_hyb_cli --report /tmp/report.json

# Tool & ASan/UBSan smoke suites (AigerWitness / AigerBmc have no standalone C CLI yet)
bash tools/cec/test_cec_tools.sh && bash tools/cec/test_cec_pair_tools.sh
bash tools/cec/test_cec_hybrid_tools.sh && python3 -B -m unittest tools/cec/test_cec_shard.py
bash test/cec/run_smoke.sh
```

### 2 & 3. In-Lean Native JIT (`tier1/Examples/NativeCec/`) & Experimental `cec_decide`

- **In-Lean `runExec` ([`examples/native_cec/README.md`](../../../../examples/native_cec/README.md)):**
  [`CecProc.lean`](../Native/CecProc.lean) (`520`-fn `cecUnit`) and
  [`CecFrontDoorProc.lean`](../Native/CecFrontDoorProc.lean) (`541`-fn `cecFdUnit`, `FDP1` pack)
  register closed host-free `byteSem` `@[native_realization]` images (`cecReal{X64,Arm64}`,
  `cecFdReal{X64,Arm64}`) and `@[interp_realization]` fallbacks for `LeanQbe.Attest.runExec`
  (`.auto` / `.nativeOnly` / `.interpOnly` / `.kernelOnly`), hosted in
  [`tier1/Examples/NativeCec/`](../../../../tier1/Examples/NativeCec/) (`NativeCecDemo{X64,Arm64}`,
  `NativeCecCircuitDemo{X64,Arm64}`, `NativeCecFdDemo{X64,Arm64}`, `NativeCecInterpDemo`) using
  static `Tier1.Host.{Cec,CecFd}{X64,Arm64}` and `Tier1.Host.None` bundles to cover combinational
  bitvector/netlist miters and sequential `RMAP1` `TraceEquiv`.
- **Experimental `cec_decide` ([`bv_decide_qbe/README.md`](../../../../bv_decide_qbe/README.md)):**
  Alias for `bv_decide_qbe (cec := true)`; bitblasts `BVP1` goals to `CEC2`, checks them in-process
  via `libcec_qbe.so` ([`CecFFI.lean`](../../../../bv_decide_qbe/BvDecideQbe/CecFFI.lean)), and
  replays `FraigStep` proofs in-kernel (`≤ std3`) when `gates ≤ 256` (`defaultMaxKernelFraigGates`).

```bash
(cd tier1 && lake build --wfail NativeCecX64 NativeCecInterpDemo) # Native JIT demos + Tier1.Host.None .interp fallback
bash scripts/tier1_check.sh --suite examples                      # Tier-1 examples build + axiom audit
bash bv_decide_qbe/scripts/check.sh                               # Full bv_decide_qbe check (includes CecTest)
bash bv_decide_qbe/scripts/so_layout_audit.sh --cec
```

### 4 & 5. Verified Bytecode VM (`FastInterp`), `Netlist`/`Seq`, & `Claims/` Audit

```bash
# Pack64VM direct run (built-in nvProbBs without --prob/--hints) & static 8-suite staging (cec_mul5)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- fastinterp_bench
.lake/build/bin/fastinterp_bench cec --prob /tmp/miter.cec2 --hints /tmp/miter.ceh2 --work-bytes 4194304
python3 -B scripts/perf/stage_c0_8suite_static.py --arch x86_64 --suites Cec --out-dir /tmp/c0_cec
python3 -B scripts/perf/stage_fi_8suite_static.py --arch x86_64 --suites Cec --out-dir /tmp/fi_cec

# Build all Core, X64, and Arm64 CEC/Witness/BMC Claims/ audit hubs + Netlist/Seq/FI tests
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.Cec LeanQbe.Claims.Core.CecFrontDoor LeanQbe.Claims.Core.CecFrontDoor19 \
  LeanQbe.Claims.Core.CecHybrid LeanQbe.Claims.Core.AigerWitness LeanQbe.Claims.Core.AigerBmc \
  LeanQbe.Claims.X64.Cec LeanQbe.Claims.X64.CecFrontDoor LeanQbe.Claims.X64.CecFrontDoorNv \
  LeanQbe.Claims.X64.CecFrontDoor19 LeanQbe.Claims.X64.CecHybrid LeanQbe.Claims.X64.CecHybridGuest \
  LeanQbe.Claims.X64.AigerWitness LeanQbe.Claims.X64.AigerBmc \
  LeanQbe.Claims.Arm64.Cec LeanQbe.Claims.Arm64.CecFrontDoor LeanQbe.Claims.Arm64.CecFrontDoorNv \
  LeanQbe.Claims.Arm64.CecFrontDoor19 LeanQbe.Claims.Arm64.CecHybrid LeanQbe.Claims.Arm64.CecHybridGuest \
  LeanQbe.Claims.Arm64.AigerWitness LeanQbe.Claims.Arm64.AigerBmc \
  LeanQbeTest.T.CecNetlistTest LeanQbeTest.T.CecNetlistHierTest LeanQbeTest.T.CecSeqKInductionTest \
  LeanQbeTest.T.CecSeqSelfCompTest LeanQbeTest.T.CecSeqTernaryXTest LeanQbeTest.T.FastInterpCecHybridTest
```

---

## Proven Guarantees by Usage Mode

Every Lean theorem in `LeanQbe/Claims/`, `FastInterp/`, `Native/`, `Netlist/`, and `Seq/` below is
kernel-checked using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`;
`0` `sorry`, `0` custom axioms).

| Checker / Mode | Level | Stack Bound (`x64 / arm64`) | Headline Theorems & `Claims/` Entrypoints | What Is Proved |
| :--- | :---: | :---: | :--- | :--- |
| **`Cec`** (`520` live fns; `39` core) | **Assembly** (closed, `∀ Host`) + `byteSem` demo | `2,120 B` / `1,904 B` | [`Core/Cec`](../../../Claims/Core/Cec.lean), [`X64/Cec`](../../../Claims/X64/Cec.lean), [`Arm64/Cec`](../../../Claims/Arm64/Cec.lean) (`cec_*_{bound_eq,emit_eq,fnSpec,accept_sound,cex_sound,nv_accept_run,nv_cex_run,nv_kitten_run,nv_tier2_kissat_run}`); [`Amd64`](../../Amd64/Examples/NativeCec.lean) / [`Arm64`](../../Arm64/Examples/NativeCec.lean) `NativeCec` (`cecReal*`, `cecX64_returns_{accept,cex}`) | Total termination, ABI/3-buffer framing, `20 → MiterEquiv`, `10 → MiterNonEquiv` for arbitrary untrusted hints, kernel `emit_eq`, Tier-0/1-Kitten/2-Kissat (`xor6`) NV runs, and closed `byteSem` realizations (not yet in `Claims/*/ByteSem.lean`) |
| **`CecFrontDoor`** (`540` live fns; `20` FD) | **Assembly** (closed, `∀ Host`) + `byteSem` demo | `2,168 B` / `1,952 B` | [`Core/CecFrontDoor`](../../../Claims/Core/CecFrontDoor.lean), [`X64/CecFrontDoor`](../../../Claims/X64/CecFrontDoor.lean), [`X64/CecFrontDoorNv`](../../../Claims/X64/CecFrontDoorNv.lean), [`Arm64/CecFrontDoor`](../../../Claims/Arm64/CecFrontDoor.lean), [`Arm64/CecFrontDoorNv`](../../../Claims/Arm64/CecFrontDoorNv.lean) (`cecFd_*_{bound_eq,emit_eq,obj_sound,sound_of_host,accept_sound,comb_sound,cex_sound,nv_comb_run,nv_cex_run,nv_seq_run}`); [`Amd64`](../../Amd64/Examples/NativeCecFd.lean) / [`Arm64`](../../Arm64/Examples/NativeCecFd.lean) `NativeCecFd` (`cecFdReal*`) | `20 → TraceEquiv` under `rm.toRegCorr` (+ `L = 0` `evalComb`), `10 → MiterNonEquiv`, conditional `.text` `obj_sound` (`relocs = []`), `L = 0`/`L = 1` NV runs, and closed `541`-fn `byteSem` realizations (not yet in `Claims/*/ByteSem.lean`) |
| **`CecFrontDoor19`** (`548` live fns; `28` FD19) | **Assembly** (closed, `∀ Host`) | `2,168 B` / `1,952 B` | [`Core/CecFrontDoor19`](../../../Claims/Core/CecFrontDoor19.lean), [`X64/CecFrontDoor19`](../../../Claims/X64/CecFrontDoor19.lean), [`Arm64/CecFrontDoor19`](../../../Claims/Arm64/CecFrontDoor19.lean) (`ResetCompat_def`, `cecFd19_*_{bound_eq,emit_eq,obj_sound,sound_of_host,accept_sound,comb_sound,cex_sound,nv_hdr9_run,nv_bjf_run,nv_rst_run}`) | Full 9-field AIGER 1.9 (`cons.size = 0`, `B/J/F` skipped), `ResetCompat` via `fd19_check_resets`, `20 → TraceEquiv`, `10 → MiterNonEquiv`, conditional `.text` `obj_sound`, and 9-field / `B/J/F` / reset-mismatch NV runs |
| **`CecHybrid` & `CecHybridGuest`** (`584` host + `310` guest) | **Assembly** (`CecHybrid` parametric; `CecHybridGuest` closed, `∀ Host`) | Host `31,120 B`; guest `6,352 B` / `5,440 B` | [`Core/CecHybrid`](../../../Claims/Core/CecHybrid.lean), [`X64/CecHybrid`](../../../Claims/X64/CecHybrid.lean), [`Arm64/CecHybrid`](../../../Claims/Arm64/CecHybrid.lean) (`cecHyb_*_{bound_eq,emit_eq,fnSpec,accept_sound,cex_sound}`); [`X64/CecHybridGuest`](../../../Claims/X64/CecHybridGuest.lean), [`Arm64/CecHybridGuest`](../../../Claims/Arm64/CecHybridGuest.lean) (`cecHyb_*_guest_{bound_eq,bound_le,linked_fnSpec,sound_of_host,accept_sound,cex_sound}`) | `WasmMemInv` SFI preservation + `20 → MiterEquiv`, `10 → MiterNonEquiv` over untrusted hints & Wasm guest; `CecHybridGuest` closes all `10` guest hypotheses with materialized `310`-fn `guest{X64,Arm64}CertScc` |
| **`AigerWitness`** (`23` fns, standalone) | **Assembly** (closed, `∀ Host`) | `192 B` / `192 B` | [`Core/AigerWitness`](../../../Claims/Core/AigerWitness.lean), [`X64/AigerWitness`](../../../Claims/X64/AigerWitness.lean), [`Arm64/AigerWitness`](../../../Claims/Arm64/AigerWitness.lean) (`witnessHits_badReachable`, `wit_*_{bound_eq,emit_eq,obj_sound,fnSpec,sound_of_host,nv_valid_run,nv_reject_run}`) | `10 → ∃ g w t, WitnessHits g w t ∧ g.BadReachableAt w.prop t`, `0` reject, conditional `.text` `obj_sound`, and 1-latch toggle accept (`10#64`) & reject (`0#64`) NV runs |
| **`AigerBmc`** (`544` live fns; `24` BMC) | **Assembly** (closed, `∀ Host`) | `2,152 B` / `1,936 B` | [`Core/AigerBmc`](../../../Claims/Core/AigerBmc.lean), [`X64/AigerBmc`](../../../Claims/X64/AigerBmc.lean), [`Arm64/AigerBmc`](../../../Claims/Arm64/AigerBmc.lean) (`bmcProb_equiv_iff`, `safeUpTo_iff_kIndBase`, `bmc_*_{bound_eq,emit_eq,obj_sound,sound_of_host,safe_kIndBase,nv_safe_run,nv_cex_run}`) | `20 → g.SafeUpTo prop k` (`↔ KIndBase` on `g.monitor prop` at `k + 1`), `10 → ∃ t ≤ k, g.BadReachableAt prop t`, conditional `.text` `obj_sound`, and 2-bit counter `k = 2` safe / `k = 3` CEX NV runs |
| **`IndInv` & `WasmPdr`** (`547` C0 / `583` Wasm-SFI fns) | **QBE** + **Wasm SFI** + `FastInterp` | — | [`IndInv/WasmPdr/Bridge`](IndInv/WasmPdr/Bridge.lean) (`aigPdrLinkedMod`, `aiger_pdr_prove_safe`, `pdrWasmFiMod`, `paradigmC_wasmPdr_certify_sound`), [`CecWasmPdrTest`](../../../../LeanQbeTest/T/CecWasmPdrTest.lean) | Unbounded AIGER safety (`SafeAlways`) from an inductive invariant checked by `547`-fn `aigIndInvLinkedMod` and self-certified with `35`-fn Wasm-SFI C++20 IC3/PDR guest `pdrWasmMod` (`0` externs/exits) |
| **`FastInterp` (`Pack64VM`)** | **QBE** + VM soundness | Heap-allocated VM frames | [`SolverInstances`](../FastInterp/SolverInstances.lean) (`cecFi_*`, `cecFdFi_*`, `cecHybFi_*` `{verified6,runFastInterpRc_sound,runFastInterpPackedRc_sound,runFastInterpRc_eq_detOutcome}`) | Fuel-free `Pack64VM` soundness (`rc ∈ {20, 10, 0}`, conditional on runtime `compile = .ok P` and `hFit < USize.size`) and `detOutcome` agreement for `521`-fn `cecFi`, `542`-fn `cecFdFi`, and guest-parametric `cecHybFi` |
| **`Netlist` / `Seq` & `cec_decide`** | **Kernel** (`≤ std3`) / **Mixed** (`cec_decide`) | Host stack | [`Netlist/Lower`](Netlist/Lower.lean) (`lower_step_sound`), [`Netlist/Hier`](Netlist/Hier.lean) (`lowerHier_traceEquiv`), [`BvFraigVerify`](BvFraigVerify.lean) (`unsat_of_verifyBvpFraig`) | Pure-Lean gate-level Verilog & hierarchical `TraceEquiv` lowering (`≤ std3`); `cec_decide` is `≤ std3` for `≤ 256` AIG gates and mints `_leanqbe.cec_check.ax` on larger miters |

### Trusted Computing Base & Explicit Non-Claims

- **Soundness only — no completeness or speed guarantee:** Returning `0` (`UNKNOWN`/reject) is
  always permitted, and runtime speed is empirical only.
- **Untrusted hint generators & sharding scripts (`tools/cec/`):** `cec_sweep_gen`, `cec_hyb_gen`,
  `aig2cec2.py`, `aig_rmap_gen.py`, and `cec_shard.py` are completely unverified. Buggy hints
  cannot induce a false `20` or `10` because the verified checker re-verifies every hint against
  the problem bytes; however, bugs in `aig2cec2.py`, `aig_rmap_gen.py`, or `cec_shard.py` COI
  slicing could change *which* miter is checked (use `cec_pair_cli` to parse unsharded AIGER pairs
  directly in verified C0).
- **Kraken assembly directives (`step1`) vs. fetched machine bytes (`stepB`):** All five
  `Claims/{X64,Arm64}/` certificate hubs stop at symbolic Kraken directives (`step1`), with
  conditional `.text` `obj_sound` (`relocs = []`) proved for `CecFrontDoor`, `CecFrontDoor19`,
  `AigerWitness`, and `AigerBmc`. Closed host-free `byteSem` (`stepB`) realizations exist for `Cec`
  ([`NativeCec`](../../Amd64/Examples/NativeCec.lean)) and `CecFrontDoor`
  ([`NativeCecFd`](../../Amd64/Examples/NativeCecFd.lean)), while
  [`Claims/X64/ByteSem.lean`](../../../Claims/X64/ByteSem.lean) and
  [`Claims/Arm64/ByteSem.lean`](../../../Claims/Arm64/ByteSem.lean) currently export standalone
  `Arisca` only (promoting `NativeCec`/`NativeCecFd` there is work in progress). ELF64
  serialization, `cec*_cli.c`, the host linker, and OS loader are outside the proofs.
- **Input parsers, sequential scope, & bounded-only BMC:** `parseCecProb`, `parseAigerSeq`,
  `parseAiger19`, `parseRMap`, and `parseWitness19` are trusted specs. `CecFrontDoor` assumes
  matching initial latch states under `rm.toRegCorr` without checking `latchReset`, whereas
  `CecFrontDoor19` enforces `ResetCompat` and rejects `C > 0` constraints; for `L > 0`, `10`
  witnesses 1-step miter non-equivalence (not necessarily reachable from reset). **`AigerBmc`
  proves bounded safety `SafeUpTo prop k` up to depth `k` only — never unbounded safety**
  (inductive step proofs live separately in [`Seq/KInduction.lean`](Seq/KInduction.lean)).
- **Materialized `CecHybridGuest` `.wasm` provenance:** For the canonical `225,273`-byte `.wasm`
  binary (`guestWmWasmBytes`), [`GuestWmWasm.lean`](../Arisca/Build/GuestWmWasm.lean) and
  [`AriscaWasmShipped.lean`](../Native/AriscaWasmShipped.lean) kernel-prove (`≤ std3`) both core
  (`decodeWasmBytes`) and normalizing (`decodeNormalizeWasm coreNormCfg`) decoding to the `310`-fn
  Lean AST ([`Arisca/Build/GuestWm.lean`](../Arisca/Build/GuestWm.lean)). Compiling C++20 into that
  `.wasm` via [`build_wasm.py`](../Arisca/WasmGuestFull/build_wasm.py) remains outside Lean's
  kernel, and Assembly `CecHybridGuest` states soundness starting from `guestWm` (`wm.auxBytes = 0`)
  rather than chaining the `guestWmWasmBytes` theorem in `Claims/`.
- **In-Lean execution & `cec_decide` axioms:** `runExec` (`.auto`/`.nativeOnly`/`.interpOnly`)
  mints one narrow observation axiom per call in [`LeanQbeAttest.lean`](../../../../attest/LeanQbeAttest.lean)
  (`.kernelOnly`: `0` axioms; native JIT also trusts the `23`-line `W^X` C loader in
  [`LeanQbeNative.lean`](../../../../native/LeanQbeNative.lean); `.interpOnly` trusts Lean's
  compiler/runtime to evaluate `interpFlatCallBA` (arbitrary `.interp` hooks are sealed out of
  `LeanQbeAttest`); `fastinterp_bench` / staged bundles trust Lean's runtime +
  `fi_pack64_rt.c`). `cec_decide` replays `FraigStep` in-kernel (`≤ std3`) up to `256` gates and
  mints a per-goal `_leanqbe.cec_check.ax` axiom above that.
- **Shared TCB:** C0-to-IR elaboration (no independent C99 semantics), `Kraken.{X64,AArch64}` ISA
  models, `XedSpec`/`ArmXmlSpec` tables, and Lean's kernel are trusted.

---

## Relevant Performance Metrics

Performance is empirical only (not formally proved). Full methodology and raw tables live in
[`docs/details_and_claims.md`](../../../../docs/details_and_claims.md),
[`docs/benchmark_provenance.md`](../../../../docs/benchmark_provenance.md),
[`compiler_8suite_dual_arch_census.md`](../../../../docs/reports/compiler_8suite_dual_arch_census.md),
[`fastinterp_arm64_readiness.md`](../../../../docs/reports/fastinterp_arm64_readiness.md), and
[`fi_clang_dispatch_sweep.md`](../../../../docs/reports/fi_clang_dispatch_sweep.md).

### 1. Native Code Size & `FastInterp` Runtime (`cec_mul5_fraig`, 8-Suite Benchmarks)

| Measurement | Architecture / Scope | Result (`LeanQbe / clang -O3` unless noted) | Notes |
| :--- | :--- | :--- | :--- |
| **Static `.text` census** (`6f898710a`) | x86-64 (`40` matched Cec fns) | `12,169 B` vs. `11,042 B` (**`1.102×`** `.text`; **`1.066×`** insns) | `cec_sim_chunk` 4×-unroll is `88%` of excess (`+992` of `+1,127 B`) |
| **Static `.text` census** (`6f898710a`) | AArch64 (`40` matched Cec fns) | `12,304 B` vs. `9,564 B` (**`1.286×`** `.text`; **`1.214×`** insns) | `2,902` vs. `2,391` active insns |
| **3-lane `cec_mul5_fraig` ×5** (`37596ed12`) | x86-64 (`cec.p64`: `521` fns, `70,737` insns, `577,968 B`) | Native **`1.088×`**; `FastInterp` **`15.769×`** `clang` / **`14.499×`** LeanQbe | `6/6` `rc = 20` parity; `FI-6` dispatch sweep lowers `FastInterp` to `2,029.7 ms` vs. `135.7 ms` `clang` (`14.96×`) |

### 2. Scaling, Differential Fuzzing, Hybrid Multipliers, & Untrusted Sweeper Speedups

- **Parametric adder scaling (`bv_decide_qbe.cec`, `13` `BitVec w` adder families, `8..4096` bits):**
  `9/9` pairs through `w = 512` (`0 ms–11.90 s`), `6/9` at `w = 1024`, `3` pairs (`RCA==BK`
  `8.95 s`, `CLA==CSel` `9.74 s`, `BKSkip==CLA` `10.34 s`) up to `w = 4096` (`8,192` PIs, up to
  `89,022` AIG gates), and `15/15` mutated carry/rare-Trojan bugs caught up to `w = 2048`
  (`0 ms–3.88 s`; `0–2 ms` checker verification).
- **Yosys / ABC differential fuzzing:** Caught `2` real soundness bugs in Yosys `0.65`
  (`opt_muxtree` and `wreduce; arith_tree`), both fixed upstream on Yosys `0.71+` (`3ee14134a`),
  followed by `5,956` Wave-2 evaluations (`120/120` bug calibration, `230` local smoke, `46`
  hybrid ARiSCA runs, `5,500` de-aliased circuits yielding `4,836` `EQUIV` checks) with `0`
  upstream soundness bugs, `0/1,603` `yosys-abc cec` disagreements, and `0/712` LeanQbe C vs.
  x86-64 QBE mismatches.
- **Hybrid multiplier CEC (`CecHybridGuest`):** `240/240` MAC fusion and `98/184` on the broader
  Yosys/ABC multiplier-CEC suite (`12/12` bug-mutant detection, `0` false accepts);
  [`test_cec_hybrid_tools.sh`](../../../../tools/cec/test_cec_hybrid_tools.sh) exercises `16`/`32`/`64`-bit
  array, Wallace/CSA, Booth, and MAC miters.
- **Untrusted sweeper & auto-sharding (`9fbd88e5b` / merge `8f93d0f4b`):** Fixed the `no_shrink`
  signedness-mux cut guard, added `--auto-shards` COI clustering and AIGER 1.9 pair support in
  `cec_shard.py`, and recorded a `22×–49.9×` speedup in untrusted `cec_sweep_gen`/`cec_hyb_gen`
  hint generation in the `8f93d0f4b` merge summary (`14/14` tests + ASan/UBSan passing; covers
  untrusted hint generation only and is not yet logged in a separate benchmark provenance report).

---

## Layout & Further Reading

| Path | Contents |
| :--- | :--- |
| [`LeanQbe/T/Examples/Cec/`](.) (`403` total / `400` `.lean` files) | `Src/` (`9`: `39`-fn `cecCoreModule` + `14`-fn `ArtBridge` = `53`-fn `cecHybModule`), `Ref/` (`3`: `Miter`, `Wire`, `IndInv`), `Model/` (`6`), `Spec/` (`67`), `Proofs/` (`76`), `NvTier2/` (`17`), `Build/` (`52`: x64/Arm64 certs & oracles), `FrontDoor/` (`26`: `20`-fn AIGER+`RMAP1`), `FrontDoor19/` (`18`: `28`-fn AIGER 1.9), `Witness/` (`17`: `23`-fn HWMCC), `Bmc/` (`16`: `24`-fn BMC), `IndInv/` (`18`: `547`-fn `aigIndInvLinkedMod` + `583`-fn Wasm-SFI `aigPdrLinkedMod` IC3/PDR), `Seq/` (`22`: `Aiger*`, `KInduction`, `SelfComp`, `TernaryX`, `FieldCompose`), `Netlist/` (`17`: structural Verilog parser/lowerer/`Hier`, reactive semantics, `RMapBijectivity`, `NativeWitnessEmit`), `ShardCoverNative/` (`4`), `MulCutNative/` (`4`), `ElabAigNative/` (`7`), `VerilogSpanNative/` (`6`), plus `18` root files (`17` `.lean` + `README.md`) |
| [`tools/cec/`](../../../../tools/cec/) (`24` files) | Verified CLI builders & C99 drivers (`build_cec{,_pair,_hyb}_cli.sh`, `cec{,_pair,_hyb}_cli.c`), untrusted C++20 sweepers (`Makefile`, `cec_sweep_gen.cpp`, `cec_hyb_gen.cpp`, `cec_*.hpp`), Python front-ends (`aig2cec2.py`, `aig_rmap_gen.py`, `cec_shard.py`), and `4` test suites |
| [`tier1/Examples/NativeCec/`](../../../../tier1/Examples/NativeCec/) (`11` files) & [`examples/native_cec/README.md`](../../../../examples/native_cec/README.md) | In-Lean `runExec` showcases (`CecCore`, `CecCircuitCore`, `CecFdCore`, `FastBvMiter`, `NativeCec{,Circuit,Fd}Demo{X64,Arm64}`, `NativeCecInterpDemo`) hosted in [`tier1/`](../../../../tier1/lakefile.toml) using static host bundles in `tier1/Tier1/Host/` (`Tier1.Host.{Cec,CecFd}{X64,Arm64}`, `Tier1.Host.None`) |
| [`test/cec/`](../../../../test/cec/) (`4` files) | C++20 ASan+UBSan hybrid smoke suite ([`run_smoke.sh`](../../../../test/cec/run_smoke.sh), `emit_cec_cpp.lean`, `produce_cec2.py`, `smoke_driver.cpp`) |

**Further reading:** [LeanQbe-README.md](../../../../LeanQbe-README.md) ·
[Kissat/README.md](../Kissat/README.md) · [bv_decide_qbe/README.md](../../../../bv_decide_qbe/README.md) ·
[Arisca/README.md](../Arisca/README.md) · [examples/native_cec/README.md](../../../../examples/native_cec/README.md) ·
[docs/details_and_claims.md](../../../../docs/details_and_claims.md) ·
[docs/benchmark_provenance.md](../../../../docs/benchmark_provenance.md) ·
[docs/claims.d/cec.json](../../../../docs/claims.d/cec.json).
