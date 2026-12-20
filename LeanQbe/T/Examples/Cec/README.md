# Hardware Equivalence & Model Checking (`Cec`, `AigerWitness`, `AigerBmc`, `IndInv`)

This directory contains verified C0 checkers for AIGER-based hardware verification, all compiled by
LeanQbe to x86-64 and AArch64. Each one checks an untrusted certificate (FRAIG hints, witness, or
invariant) instead of trusting a solver. It also contains pure-Lean sequential-circuit and
structural-Verilog theories.

| Checker | Entry | Size | Verdicts |
| :--- | :--- | :--- | :--- |
| `Cec`: combinational equivalence | `cec_check_bytes` | `39`-function core ([`Src/Module.lean`](Src/Module.lean)); `520` functions linked with `418`-function Kissat and `63`-function Bitblast core (`cecPlanLinkedMod`, [`PlanLinkHelpers.lean`](PlanLinkHelpers.lean)) | `20` `MiterEquiv`, `10` `MiterNonEquiv`, `0` unknown |
| `CecFrontDoor`: AIGER pair + `RMAP1` latch map | `cec_check_aiger_pair` | `20`-function pair module ([`FrontDoor/Src/Module.lean`](FrontDoor/Src/Module.lean)); `540` linked | `20` `TraceEquiv`, `10`, `0` |
| `CecFrontDoor19`: AIGER 1.9 pair | `cec_check_aiger19_pair` | `28` functions ([`FrontDoor19/Src/Module.lean`](FrontDoor19/Src/Module.lean)); `548` linked; checks `ResetCompat` (`fd19_check_resets`) | `20` `TraceEquiv`, `10`, `0` |
| `CecHybrid`: CEC + ARiSCA algebraic cuts | `cec_check_bytes_hybrid` | `53` functions (`39` + `14` `ArtBridge`, [`Src/HybModule.lean`](Src/HybModule.lean)); host linked with `Bitblast + ARiSCA` and Kissat, calling the `310`-function ARiSCA Wasm guest through `1` extern | `20`, `10`, `0` |
| `AigerWitness`: HWMCC safety witness | `aig_check_witness` | `23` functions, standalone ([`Witness/Src/Module.lean`](Witness/Src/Module.lean)) | `10` bad state reachable, `0` |
| `AigerBmc`: `k`-step bounded model checking | `aig_bmc` | `24` functions ([`Bmc/Src/Module.lean`](Bmc/Src/Module.lean)); `544` linked, reuses `cec_check_bytes` | `20` safe up to `k`, `10` counterexample, `0` |
| `IndInv` + Wasm IC3/PDR | `aiger_pdr_prove_safe` | `547`-function invariant checker `aigIndInvLinkedMod` ([`IndInv/Link.lean`](IndInv/Link.lean)) + `35`-function Wasm-SFI C++20 PDR guest + `1` wrapper = closed `583`-function `aigPdrLinkedMod` ([`IndInv/WasmPdr/Bridge.lean`](IndInv/WasmPdr/Bridge.lean)) | `20` unbounded safety, `0` |

`Cec` reads a binary `CEC2` miter (`0x32434543`) and an untrusted `CEH2` hint stream (`0x32484543`;
ops such as `OP_STRASH`, `OP_EQUIV_SIM`, `OP_EQUIV_SAT`, `OP_OUTPUT_SAT`, `OP_CEX_PI`), with a
`240` B context ([`Src/Header.lean`](Src/Header.lean)). Cone SAT queries go to Kitten (Tier 1) or
the linked Kissat (Tier 2).

The `CecHybrid` host is `584` functions: `114` (`baHostMod`) + `417` (Kissat with the shared
`u64_mul128` deduplicated) + `53`, matching `Claims/*/CecHybridGuest.lean` and
[`CecHybridLinkTest.lean`](../../../../LeanQbeTest/T/CecHybridLinkTest.lean).

Pure-Lean theories: [`Netlist/`](Netlist/) (structural Verilog parser
[`Parser.lean`](Netlist/Parser.lean), cell library, lowering with `lower_step_sound` in
[`Lower.lean`](Netlist/Lower.lean), hierarchical `lowerHier_traceEquiv` in
[`Hier.lean`](Netlist/Hier.lean)) and [`Seq/`](Seq/) (AIGER sequential semantics,
[`KInduction.lean`](Seq/KInduction.lean), [`SelfComp.lean`](Seq/SelfComp.lean),
[`TernaryX.lean`](Seq/TernaryX.lean)).

## Usage

### Native command-line checkers (`tools/cec/`)

The verified checkers are emitted as assembly and linked with C99 drivers. The C++20 hint
generators and Python front ends are untrusted. Exit codes: `20` equivalent, `10` counterexample,
`0` unknown, `1` usage / I/O error.

```bash
bash tools/cec/build_cec_cli.sh --arch x64 -o /tmp/cec_cli          # also --kind pair|hyb, --arch arm64
bash tools/cec/build_cec_pair_cli.sh --arch x64 -o /tmp/cec_pair_cli
bash tools/cec/build_cec_hyb_cli.sh --arch x64 -o /tmp/cec_hyb_cli
make -C tools/cec BUILD=/tmp/cec_tools_build                          # cec_sweep_gen, cec_hyb_gen

# Combinational AIGER pair -> CEC2 -> FRAIG hints -> verified check
python3 -B tools/cec/aig2cec2.py --aig0 gold.aig --aig1 impl.aig -o /tmp/m.cec2
/tmp/cec_tools_build/cec_sweep_gen /tmp/m.cec2 /tmp/m.ceh2 --mode fraig -j 4
/tmp/cec_cli /tmp/m.cec2 /tmp/m.ceh2 --work-mb 256

# AIGER pair parsed directly by the verified front door
python3 -B tools/cec/aig_rmap_gen.py --aig0 gold.aig --aig1 impl.aig -o /tmp/map.rmap
/tmp/cec_pair_cli gold.aig impl.aig /tmp/map.rmap /tmp/m.ceh2 --work-mb 256

# Multiplier / MAC miters with ARiSCA cuts
/tmp/cec_tools_build/cec_hyb_gen /tmp/m.cec2 /tmp/m.ceh2 --art-cut -j 4
/tmp/cec_hyb_cli /tmp/m.cec2 /tmp/m.ceh2 --work-mb 256 --ar-work-mb 64 --wasm-mb 256

# Cone-of-influence sharding (untrusted splitting)
python3 -B tools/cec/cec_shard.py run --aig0 gold.aig --aig1 impl.aig --auto-shards --trim-coi \
  --sweeper /tmp/cec_tools_build/cec_sweep_gen --cec-cli /tmp/cec_cli -j 4 --report /tmp/r.json

bash tools/cec/test_cec_tools.sh && bash tools/cec/test_cec_pair_tools.sh
bash tools/cec/test_cec_hybrid_tools.sh && python3 -B -m unittest tools/cec/test_cec_shard.py
bash test/cec/run_smoke.sh
```

`AigerWitness`, `AigerBmc`, and `IndInv` have no standalone C driver.

### In-Lean execution (`runExec`)

[`Native/CecProc.lean`](../Native/CecProc.lean) (`520`-function `cecUnit`, `cecProc`) and
[`Native/CecFrontDoorProc.lean`](../Native/CecFrontDoorProc.lean) (`541`-function `cecFdUnit`,
`FDP1` input pack) provide `@[interp_realization]` fallbacks. Closed `byteSem`
`@[native_realization]` images are `cecRealX64` / `cecRealArm64`
([`Amd64`](../../Amd64/Examples/NativeCec.lean) / [`Arm64`](../../Arm64/Examples/NativeCec.lean)
`NativeCec.lean`) and `cecFdRealX64` / `cecFdRealArm64`
([`Amd64`](../../Amd64/Examples/NativeCecFd.lean) / [`Arm64`](../../Arm64/Examples/NativeCecFd.lean)
`NativeCecFd.lean`). Demos live in [`tier1/Examples/NativeCec/`](../../../../tier1/Examples/NativeCec/)
(guide: [examples/native_cec/README.md](../../../../examples/native_cec/README.md)):

```bash
(cd tier1 && lake build --wfail NativeCecX64 NativeCecInterpDemo)
bash scripts/tier1_check.sh --suite examples
```

### `cec_decide` / `bv_decide_qbe (cec := true)`

`cec_decide` is a macro for `bv_decide_qbe (cec := true)`
([`Syntax.lean`](../../../../bv_decide_qbe/BvDecideQbe/Syntax.lean)). It bitblasts the goal to
`CEC2` and generates hints in Lean. There is no CEC shared library:
[`CecFFI.lean`](../../../../bv_decide_qbe/BvDecideQbe/CecFFI.lean) dispatches through
`LeanQbe.Attest.runExec` / `probeExec`.

- With only `import BvDecideQbe`, the CEC path closes miters of at most `256` AIG gates in the
  kernel via `Cec.verifyBvpFraig` (`≤ std3`).
- With `import BvDecideQbe.CecFFI` (also pulled in by `BvDecideQbe.AriscaRunExec`), larger miters
  are probed on `cecProc`. This runs natively when the host registers `cecRealX64` /
  `cecRealArm64`, and otherwise uses `Pack64VM` / `.interp`. Accepted miters are certified with
  `runExec` + `unsat_of_cec_packed` (`≤ std3` plus one `LeanQbeAttest` observation axiom). The
  `.kernelOnly` policy uses only the kernel path.
- If the CEC path does not accept, `bv_decide_qbe` continues with its default `LeanQbe.Attest`
  Kissat path (`BvSolveRunExec` over `bvSolveBufUnit`, `≤ std3` + one `LeanQbeAttest` observation
  axiom, zero `_leanqbe.bv_solve.ax`).

```bash
bash bv_decide_qbe/scripts/check.sh   # includes BvDecideQbeTest/CecTest.lean
```

### `FastInterp` and `Claims/` audit

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- fastinterp_bench
.lake/build/bin/fastinterp_bench cec --prob /tmp/m.cec2 --hints /tmp/m.ceh2 --work-bytes 4194304
python3 -B scripts/perf/stage_fi_8suite_static.py --arch x86_64 --suites Cec --out-dir /tmp/fi_cec

scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.Cec LeanQbe.Claims.Core.CecFrontDoor LeanQbe.Claims.Core.CecFrontDoor19 \
  LeanQbe.Claims.Core.CecHybrid LeanQbe.Claims.Core.AigerWitness LeanQbe.Claims.Core.AigerBmc \
  LeanQbe.Claims.X64.Cec LeanQbe.Claims.X64.CecFrontDoor LeanQbe.Claims.X64.CecFrontDoor19 \
  LeanQbe.Claims.X64.CecHybrid LeanQbe.Claims.X64.CecHybridGuest \
  LeanQbe.Claims.X64.AigerWitness LeanQbe.Claims.X64.AigerBmc \
  LeanQbe.Claims.Arm64.Cec LeanQbe.Claims.Arm64.CecFrontDoor LeanQbe.Claims.Arm64.CecFrontDoor19 \
  LeanQbe.Claims.Arm64.CecHybrid LeanQbe.Claims.Arm64.CecHybridGuest \
  LeanQbe.Claims.Arm64.AigerWitness LeanQbe.Claims.Arm64.AigerBmc \
  LeanQbeTest.T.CecNetlistTest LeanQbeTest.T.CecNetlistHierTest LeanQbeTest.T.CecSeqKInductionTest \
  LeanQbeTest.T.CecSeqSelfCompTest LeanQbeTest.T.CecSeqTernaryXTest LeanQbeTest.T.CecWasmPdrTest
```

## Guarantees

All listed theorems are `≤ std3`. Stack bounds are the exact `*_bound_eq` values (x64 / arm64).

| Checker | Level | Stack | Entry points | Statement |
| :--- | :--- | :---: | :--- | :--- |
| `Cec` | Assembly, closed | `2072` / `1904` B | [`Core/Cec`](../../../Claims/Core/Cec.lean), [`X64/Cec`](../../../Claims/X64/Cec.lean), [`Arm64/Cec`](../../../Claims/Arm64/Cec.lean) (`cec_*_{bound_eq,emit_eq,fnSpec,accept_sound,cex_sound,nv_accept_run,nv_cex_run,nv_kitten_run,nv_tier2_kissat_run}`) | `20 → MiterEquiv`, `10 → MiterNonEquiv` for arbitrary hints; Tier-0 / Kitten / Kissat non-vacuity runs |
| `CecFrontDoor` | Assembly, closed | `2120` / `1952` B | [`Core/CecFrontDoor`](../../../Claims/Core/CecFrontDoor.lean), [`X64/CecFrontDoor`](../../../Claims/X64/CecFrontDoor.lean), [`Arm64/CecFrontDoor`](../../../Claims/Arm64/CecFrontDoor.lean) (`cecFd_*_{bound_eq,emit_eq,obj_sound,sound_of_host,accept_sound,comb_sound,cex_sound}`) | `20 → TraceEquiv` under the `RMAP1` register correspondence, `10 → MiterNonEquiv` |
| `CecFrontDoor19` | Assembly, closed | `2120` / `1952` B | [`Core/CecFrontDoor19`](../../../Claims/Core/CecFrontDoor19.lean) (`ResetCompat_def`), [`X64/CecFrontDoor19`](../../../Claims/X64/CecFrontDoor19.lean), [`Arm64/CecFrontDoor19`](../../../Claims/Arm64/CecFrontDoor19.lean) (`cecFd19_*_{accept_sound,comb_sound,cex_sound,nv_hdr9_run,nv_bjf_run,nv_rst_run}`) | As above, plus `ResetCompat` |
| `CecHybrid` / `CecHybridGuest` | Assembly (host parametric in guest; `Guest` closed) | `31120` B host; guest `6272` / `6656` B | [`Core/CecHybrid`](../../../Claims/Core/CecHybrid.lean), [`X64/CecHybrid`](../../../Claims/X64/CecHybrid.lean), [`X64/CecHybridGuest`](../../../Claims/X64/CecHybridGuest.lean), [`Arm64/CecHybridGuest`](../../../Claims/Arm64/CecHybridGuest.lean) (`cecHyb_*_guest_{bound_eq,linked_fnSpec,sound_of_host,accept_sound,cex_sound,wasmBytes_decode}`) | `WasmMemInv` preserved; `20 → MiterEquiv`, `10 → MiterNonEquiv`; guest hypotheses discharged for the `310`-function ARiSCA guest |
| `AigerWitness` | Assembly, closed | `192` / `192` B | [`Core/AigerWitness`](../../../Claims/Core/AigerWitness.lean) (`witnessHits_badReachable`), [`X64/AigerWitness`](../../../Claims/X64/AigerWitness.lean), [`Arm64/AigerWitness`](../../../Claims/Arm64/AigerWitness.lean) (`wit_*_{obj_sound,sound_of_host,nv_valid_run,nv_reject_run}`) | `10 → ∃ g w t, WitnessHits g w t ∧ g.BadReachableAt w.prop t` |
| `AigerBmc` | Assembly, closed | `2104` / `1936` B | [`Core/AigerBmc`](../../../Claims/Core/AigerBmc.lean) (`bmcProb_equiv_iff`, `safeUpTo_iff_kIndBase`), [`X64/AigerBmc`](../../../Claims/X64/AigerBmc.lean), [`Arm64/AigerBmc`](../../../Claims/Arm64/AigerBmc.lean) (`bmc_*_{sound_of_host,safe_kIndBase,nv_safe_run,nv_cex_run}`) | `20 → g.SafeUpTo prop k`, `10 → ∃ t ≤ k, g.BadReachableAt prop t` |
| `IndInv` + WasmPdr | QBE + `FastInterp` | — | [`IndInv/WasmPdr/Bridge.lean`](IndInv/WasmPdr/Bridge.lean) (`aigPdrLinkedMod_fns_length`, `paradigmC_wasmPdr_certify_sound`), [`CecWasmPdrTest`](../../../../LeanQbeTest/T/CecWasmPdrTest.lean) | `20 → ∀ k, ¬ g.BadReachableAt ci.prop k` with an inductive invariant checked by `aigIndInvLinkedMod` |
| `FastInterp` | QBE + `Pack64VM` | — | [`FastInterp/SolverInstances.lean`](../FastInterp/SolverInstances.lean) (`cecFi_runFastInterpRc_sound`, `cecFdFi_runFastInterpRc_sound`, `cecHybFi_runFastInterpRc_sound`, `*_eq_detOutcome`) | Fuel-free VM soundness, conditional on `compile = .ok P` |
| `Netlist` / `cec_decide` | Kernel | — | [`Netlist/Lower.lean`](Netlist/Lower.lean) (`lower_step_sound`), [`Netlist/Hier.lean`](Netlist/Hier.lean) (`lowerHier_traceEquiv`), [`BvFraigVerify.lean`](BvFraigVerify.lean) (`unsat_of_verifyBvpFraig`) | Gate-level Verilog lowering soundness; in-kernel FRAIG replay |

### Trust base and non-claims

- **Soundness only.** `0` is always allowed; runtime speed is empirical.
- **Untrusted tooling.** `cec_sweep_gen`, `cec_hyb_gen`, `aig2cec2.py`, `aig_rmap_gen.py`, and
  `cec_shard.py` are unverified. Bad hints cannot produce a false `20` / `10`, but a bug in
  `aig2cec2.py`, `aig_rmap_gen.py`, or COI slicing could change which miter is checked;
  `cec_pair_cli` parses AIGER pairs directly in verified C0.
- **Directive vs. byte level.** The `Claims/{X64,Arm64}/` certificates stop at Kraken directives
  (`step1`). Conditional `.text` `obj_sound` is proved for `CecFrontDoor`, `CecFrontDoor19`,
  `AigerWitness`, and `AigerBmc`. `Cec` and `CecFrontDoor` have closed host-free `byteSem`
  realizations (`NativeCec` / `NativeCecFd`) that are not yet exported from
  `Claims/*/ByteSem.lean`, which covers only the standalone ARiSCA checker. ELF serialization, the
  C drivers, the linker, and the OS loader are outside the proofs.
- **Parsers and scope.** `parseCecProb`, `parseAiger19`, `parseWitness19`, and the `RMAP1` parser
  are trusted specs. `CecFrontDoor` assumes matching initial latch states; `CecFrontDoor19` checks
  `ResetCompat`. `AigerBmc` proves bounded safety up to `k` only; unbounded safety comes from
  `IndInv` or `Seq/KInduction.lean`.
- **`CecHybridGuest` provenance.** Soundness is stated over `guestWm`; the kernel-checked decode of
  the `225,273`-byte `.wasm` ([`Arisca/Build/GuestWmWasm.lean`](../Arisca/Build/GuestWmWasm.lean))
  is exported alongside (`cecHyb_x64_guest_wasmBytes_decode`). C++ → `.wasm` compilation is
  outside the kernel.
- **In-Lean execution.** `runExec` (`.auto` / `.nativeOnly` / `.interpOnly`) mints one observation
  axiom per call in [`LeanQbeAttest.lean`](../../../../attest/LeanQbeAttest.lean) (`.kernelOnly`:
  none). Native runs also trust the loader in [`LeanQbeNative.lean`](../../../../native/LeanQbeNative.lean),
  and `fastinterp_bench` trusts Lean's runtime and `fi_pack64_rt.c`.
- **Shared TCB.** C0-to-IR elaboration, Kraken ISA models, `XedSpec` / `ArmXmlSpec`, Lean's kernel.

## Performance

Empirical only.

- **Static `.text` vs. `clang -O3`** (`6f898710a`, `40` matched functions): `1.102×` on x86-64,
  `1.286×` on AArch64. On x86-64, `cec_sim_chunk` unrolling accounts for `+992` of the `+1,127 B`
  excess ([`compiler_8suite_dual_arch_census.md`](../../../../docs/reports/compiler_8suite_dual_arch_census.md)).
- **3-lane `cec_mul5_fraig` ×5** (`37596ed12`, x86-64): native `1.088×`, `FastInterp` `15.769×`
  vs. `clang -O3` ([`fastinterp_arm64_readiness.md`](../../../../docs/reports/fastinterp_arm64_readiness.md)).
- **Adder scaling and Yosys / ABC fuzzing**
  ([`docs/benchmark_provenance.md`](../../../../docs/benchmark_provenance.md)): `9/9` adder pairs
  through `w = 512`, some up to `w = 4096` (up to `89,022` AIG gates), and `15/15` mutated
  carry / Trojan bugs caught. Fuzzing found `2` soundness bugs in Yosys `0.65` (`opt_muxtree`,
  `wreduce; arith_tree`), both fixed upstream. Follow-up runs found no disagreements in `1,603`
  `yosys-abc cec` comparisons and no mismatches in `712` C vs. x86-64 QBE comparisons.
- **Hybrid multiplier CEC:** `240/240` MAC fusion and `98/184` on the Yosys/ABC multiplier-CEC
  suite ([`docs/details_and_claims.md`](../../../../docs/details_and_claims.md)).
- **Untrusted hint generation:** `22×–49.9×` speedup of `cec_sweep_gen` / `cec_hyb_gen` (merge
  `8f93d0f4b` commit message; not separately logged in a provenance report).

## Layout

| Path | Contents |
| :--- | :--- |
| [`Src/`](Src/) (`9`) | `39`-function `cecCoreModule`, `14`-function `ArtBridge`, `53`-function `cecHybModule` |
| [`Ref/`](Ref/) (`3`), [`Model/`](Model/) (`6`), [`Spec/`](Spec/) (`67`), [`Proofs/`](Proofs/) (`76`), [`NvTier2/`](NvTier2/) (`17`) | Wire formats and miter semantics, models, contracts, proofs, Tier-2 non-vacuity |
| [`Build/`](Build/) (`52`) | x64 / Arm64 flat modules, certificates, static oracles |
| [`FrontDoor/`](FrontDoor/) (`26`), [`FrontDoor19/`](FrontDoor19/) (`18`), [`Witness/`](Witness/) (`17`), [`Bmc/`](Bmc/) (`16`), [`IndInv/`](IndInv/) (`18`) | Sub-checkers (sources, specs, proofs, linking) |
| [`Seq/`](Seq/) (`23`), [`Netlist/`](Netlist/) (`18`) | Pure-Lean sequential, Verilog, and chip-agnostic [`SiliconMiterBridge`](Netlist/SiliconMiterBridge.lean) / [`AigToBvp1`](Seq/AigToBvp1.lean) theories (`52d0cc7b2`) |
| `ShardCoverNative/` (`4`), `MulCutNative/` (`9`), `ElabAigNative/` (`7`), `VerilogSpanNative/` (`6`) | Native netlist helper checkers (`cec_netlist_native.txt`: `49` `<= std3` headlines alongside `24`-fn `WordAigNative` exporting `check_mod_word_miter` only after `292ee50ab`) |
| [`tools/cec/`](../../../../tools/cec/) (`25` files) | CLI builders and C99 drivers, C++20 hint generators, Python front ends, `4` test scripts |
| [`test/cec/`](../../../../test/cec/) (`4` files) | ASan + UBSan hybrid smoke suite |

## Further reading

[LeanQbe-README.md](../../../../LeanQbe-README.md) · [Kissat/README.md](../Kissat/README.md) ·
[Arisca/README.md](../Arisca/README.md) · [Wasm/README.md](../../Wasm/README.md) ·
[bv_decide_qbe/README.md](../../../../bv_decide_qbe/README.md) ·
[examples/native_cec/README.md](../../../../examples/native_cec/README.md) ·
[docs/claims.d/cec.json](../../../../docs/claims.d/cec.json)
