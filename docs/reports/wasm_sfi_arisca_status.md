# WebAssembly SFI Proofs & ARiSCA Integration Status Report (`W2-WASM-ARISCA`)

**Baseline:** `main` (`67725d5fe`, including compiler waves `X3+X5`, `CMP-4`, `X4`, `W6-E`, and `R4`).
**Scope:** File-disjoint Wasm SFI & ARiSCA proof/integration closures (`0` edits to Kissat, Compiler core, or FastInterp core).

---

## 1. Audit Summary on `67725d5fe`

### 1.1 Targets Verified Clean (`--wfail`, `<= std3`, `0` sorry, `0` unsafe)
- **Universal Wasm SFI IR & Acyclicity:** `LeanQbe.T.Wasm.Safety`, `LeanQbe.T.Wasm.OrderAcyclic`, `LeanQbe.T.Wasm.BulkAudit`, `LeanQbe.Claims.Core.WasmSfi`.
- **Dual-Arch Assembly Wasm SFI Claims:**
  - `LeanQbe.Claims.X64.WasmSfi` & `LeanQbe.Claims.Arm64.WasmSfi` (`3`-chunk loop/store/OOB certs, `<= 2048 B` stack).
  - `LeanQbe.Claims.X64.WasmSfiBulk` & `LeanQbe.Claims.Arm64.WasmSfiBulk` (`4`-chunk static-oracle `memory.size`/`grow`/`fill`/`copy` + `u32` wraparound OOB certs, `<= 2048 B` stack, `0` `MainHints`/`Spill`/`Live` imports).
  - `LeanQbeTest.T.WasmAudit{X64,Arm64}`, `LeanQbeTest.T.WasmBulkMem{X64,Arm64}`.
- **Materialized `310`-Fn C++20 Wasm Guest & Arch-Free ARiSCA/Bitblast Stack:**
  - `LeanQbe.T.Examples.Arisca.Build.GuestWm` (`310` functions, kernel-validated `guestWm_valid`, `auxBytes = 0`, entry `wf_306` = `"arisca_wasm_solve_aig"`).
  - `LeanQbe.T.Examples.Arisca.Build.GuestFlat` (`310` reified `TFlatFn`s + `guestTopoFlatMod_renorm_ok`).
  - `LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull`, `LeanQbe.T.Examples.Bitblast.Build.BaCommon`, `LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative`.
  - `LeanQbe.T.Examples.Native.AriscaWasm`, `LeanQbe.T.Examples.Native.AriscaInterp`, `LeanQbe.T.Examples.Native.AriscaWasmShipped` (`425`-fn closed `shippedAriscaWasmUnit`).
  - `LeanQbeTest.T.NativeAriscaWasmSpecTest`, `LeanQbeTest.T.NativeAriscaWasmShippedTest`.
- **Tooling & Python Test Suites:** `bv_decide_qbe/scripts/test_*.py` (`17/17` pass); `so_layout_audit.sh` and `run_arisca_full.sh` syntax-verified after `haux` fixes.

### 1.2 Pre-Existing Static-Oracle Drift Observed on `67725d5fe`
Recent compiler optimization waves merged to `main` (`bce0b112e` X3+X5 LoopRotate+SpillW62, `34cc5bcda` CMP-4 Arm64 A2-CORE, `7d18de0ba` X4 BlockLayout, `8b2a461b6` W6-E Inline) changed lowered IR / allocation structure, leaving pre-existing static `Oracle/` hints stale on BOTH x86-64 and Arm64 for:
- `LeanQbe.T.{Amd64,Arm64}.AriscaCert*` (e.g., `ar_apply: jump: arity`, `ar_aalloc: jump: pre/entry`, `ar_dzero: let: op`),
- `LeanQbe.T.Examples.Bitblast.Build.{Amd64,Arm64}.Core.*` (`bv_count_atoms: jump: pre/entry`),
- `LeanQbe.T.{Amd64,Arm64}.AriscaCertWasmGuest*` (`wasm_fn_289: let: op`, `wasm_fn_149: let: op`).

Consequently, Assembly-level certificates that import `BitblastAriscaCert` or `AriscaCertWasmGuest` cannot rebuild until static oracle regeneration (`scripts/regen_all_certs.py` + WasmGuest oracle regen) runs once Tier-1 compiler waves settle. All arch-free proofs, live-hinted Wasm SFI certs, and newly generated static-oracle certs (`WasmSfiBulk`) build and verify cleanly right now on `67725d5fe`.

---

## 2. Closures Landed in `W2-WASM-ARISCA`

| # | Closure | Modules | Key Theorems / Artifacts | Audit Status |
| :--- | :--- | :--- | :--- | :--- |
| **1** | **Universal Wasm SFI Core Metatheory & Topological-Order Acyclicity** | `LeanQbe/T/Wasm/Safety.lean`, `LeanQbe/T/Wasm/OrderAcyclic.lean`, `LeanQbe/Claims/Core/WasmSfi.lean` | `wasmInstrCallsPred`, `wasmSeqCallsPred`, `lowerFn_callsOk_pred`, `wasmOrderAcyclic`, `lowerModule_order_checkAcyclic`; `wasm_preserves_host_mem_state`, `lowerModule_state_moduleOk`, `decodeNormalizeAndLowerWasm_semScc`, `decodeNormalizeAndLowerWasm_state_semScc` | Built `--wfail`, `<= std3`, `0` sorry |
| **2** | **Dual-Arch Static-Oracle Assembly Bulk-Memory & Growth SFI Claims** | `LeanQbe/T/Wasm/BulkAudit.lean`, `LeanQbe/T/{Amd64,Arm64}/WasmBulkOracle.lean`, `LeanQbe/Claims/{X64,Arm64}/WasmSfiBulk.lean` | `{x64,arm}BulkCert` (`4` chunks, `<= 2048 B` stack, H1-clean static oracles), `{x64,arm}_bm_{fnspec,host,size,grow,fill,copy,oob}` (`memory.size`, `memory.grow`, `memory.fill`, `memory.copy`, adversarial `u32` wraparound `dst = 0xFFFFFFF0, n = 32`), 1-to-1 X64/Arm64 parity | Built `--wfail`, `<= std3`, `0` sorry, H1-clean |
| **3** | **Closed Shipped `310`-Fn C++20 Wasm Guest Package & `425`-Fn `QbeUnit` / `.interp`** | `LeanQbe/T/Examples/Native/AriscaWasmShipped.lean`, `LeanQbeTest/T/NativeAriscaWasmShippedTest.lean` | `shippedAriscaWasmGuestPkg : AriscaWasmGuestPkg` (`0` guest hypotheses, `guestTopoOrigMod_acyclic` via `lowerModule_order_checkAcyclic`), closed `425`-fn `shippedAriscaWasmUnit` (`310` guest + `115` host, `0` externs, `0` exits), `shippedAriscaWasm_callSpec`, `shippedAriscaWasmProcTier0..3`, `@[interp_realization]` `shippedAriscaInterpReal`, `shippedAriscaWasm_tier0_interp{,BA}_returns` + live `interpFlatCallBA` smoke tests (`20#64`, `0#64`, `3#64`) | Built `--wfail`, `Std3Guard` + `audit_axioms` pass |
| **4** | **Target-Generic `Bitblast+ARiSCA` Validate+Renorm Bridge** | `LeanQbe/T/Examples/Bitblast/Proofs/AriscaFull.lean`, `LeanQbe/T/Examples/Bitblast/Build/BaCommon.lean` | `linked_certScc_bv_arisca_fnSpec_of_validate_renorm`, `ba_linked_certScc_fnSpec_of_validate_renorm` (discharges `decodeNormalizeAndLowerWasm` & `ModuleOk` directly from `validateModule` + `Fn.renorm`, ready for immediate post-regen Assembly `BitblastAriscaGuest` composition) | Built `--wfail`, `<= std3` |
| **5** | **Live `.so` Layout & Binary Audit Script Fixes** | `bv_decide_qbe/scripts/so_layout_audit.sh`, `test/binary_layout/run_arisca_full.sh` | Restored missing `(haux : wm.auxBytes = 0)` on x86-64 & Arm64 `ba_*_linked_certScc_fnSpec` and `arisca*WasmFull_linked_certScc_fnSpec`; added closed-guest `arisca{X64,Arm64}WasmGuest_linked_fnSpec` verification checks in `run_arisca_full.sh` | `bash -n` clean; aligns with current Lean signatures |

### Parametric vs. Closed Guest Status Matrix

| Target / Pipeline | Arch-Free QBE-IR / `.interp` | SysV x86-64 Assembly | AAPCS64 Arm64 Assembly |
| :--- | :--- | :--- | :--- |
| **Universal Wasm SFI** | **Closed universal** (`Claims/Core/WasmSfi.lean`, `auxBytes = 0` & arbitrary `auxBytes`, normalizing decoder + topological-order acyclicity) | **Closed** `3`-fn (`WasmSfi`) + `4`-fn bulk-memory (`WasmSfiBulk`) | **Closed** `3`-fn (`WasmSfi`) + `4`-fn bulk-memory (`WasmSfiBulk`) |
| **ARiSCA + `310`-fn C++20 `WasmGuest`** | **Closed** (`AriscaWasmShipped`: `425`-fn `shippedAriscaWasmUnit`, `0` guest hyps) | **Closed** (`Claims/X64/AriscaWasm.lean`, `6,352 B` guest stack; awaits post-wave oracle regen) | **Closed** (`Claims/Arm64/AriscaWasm.lean`, `5,440 B` guest stack; awaits post-wave oracle regen) |
| **Bitblast + ARiSCA (`baCert`)** | **Closed** (`AriscaWasmShipped`: `bv_solve_bytes_arisca_native`, `0` guest hyps) | **Parametric** (`Claims/X64/BitblastArisca.lean`; target-generic `ba_linked_certScc_fnSpec_of_validate_renorm` landed for post-regen closure) | **Parametric** (`Claims/Arm64/BitblastArisca.lean`; target-generic `ba_linked_certScc_fnSpec_of_validate_renorm` landed for post-regen closure) |
| **Hybrid CEC (`CecHybridGuest`)** | **Parametric** in `Claims/Core/CecHybrid.lean` (`0` externs closed once composed with `guestTopoOrigMod`) | **Closed** (`Claims/X64/CecHybridGuest.lean`, `6,352 B` guest stack; awaits post-wave oracle regen) | **Closed** (`Claims/Arm64/CecHybridGuest.lean`, `5,440 B` guest stack; awaits post-wave oracle regen) |

---

## 3. Remaining Follow-Up Roadmap

1. **F1 — Post-Compiler-Wave Static Oracle Regen & Closed Assembly `BitblastAriscaGuest`:**
   Once Tier-1 compiler waves stabilize, regenerate the stale `Oracle/` files (`scripts/regen_all_certs.py` + `WasmGuest` oracle regen) so `AriscaCert*`, `Bitblast/Build/*`, and `AriscaCertWasmGuest*` rebuild cleanly, then add the thin dual-arch `BitblastAriscaGuestCert` + `Claims/{X64,Arm64}/BitblastAriscaGuest.lean` instantiating our already-verified `ba_linked_certScc_fnSpec_of_validate_renorm` on `baCert` + `guest{X64,Arm64}CertScc` (discharging all `10` `undischarged_for_shipped` hypotheses in `docs/claims.d/bitblast_arisca_cert.json`).
2. **F2 — Kernel `.wasm` Binary-to-`guestWm` Decode Provenance:**
   Replace the out-of-kernel `build_wasm.py` provenance link for `arisca_certgen_cpp.wasm` with a kernel-checked `decodeNormalizeWasm` equality proof tying raw shipped `.wasm` bytes directly to `GuestWm.guestWm`.
3. **F3 — FastInterp Wiring for `shippedAriscaWasmGuestPkg`:**
   Once Tier-1 FastInterp settles, instantiate `LeanQbe/T/Examples/FastInterp/SolverInstances.lean` directly on `shippedAriscaWasmGuestPkg` (no edits required to `AriscaNative` or `AriscaWasmShipped`).
4. **F4 — Migrate Legacy `Claims/{X64,Arm64}/WasmSfi.lean` onto Static Oracles:**
   Add `LeanQbe/T/{Amd64,Arm64}/WasmAuditOracle.lean` mirroring `WasmBulkOracle.lean` so `Claims/{X64,Arm64}/WasmSfi.lean` drop `MainHints` and shrink `H1_CLAIMS_GF` from `12` to `10`.
5. **F5 — Vibesat Wasm Guest Certification, `byteSem` Lifting & Tactic Integration:**
   Materialize a static-oracle Wasm guest cert for `Vibesat` (`XorGaussWasm`), lift `WasmSfi` / `WasmSfiBulk` / `AriscaWasm` from Kraken directives (`step1`) onto closed host-free `byteSem` (`stepB`), and route `bv_decide_qbe` / `arisca_wasm_decide` through `runExec` on `shippedAriscaWasmUnit` to eliminate per-goal tactic axioms.
