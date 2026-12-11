# WebAssembly Software Fault Isolation (`LeanQbe.T.Wasm`)

`LeanQbe.T.Wasm` decodes, validates, and lowers freestanding (no-WASI) WebAssembly modules into
LeanQbe's typed SSA IR under a software-fault-isolation (SFI) contract. The intended use is
"untrusted solver, verified checker": an unverified C/C++ solver compiled to
`wasm32-unknown-unknown` runs inside an isolated linear-memory arena, and a verified
[C0](../Frontend/C0/README.md) host re-checks its output against the untouched host inputs. A buggy
or hostile guest can make the host reject (trap / out-of-fuel / `UNKNOWN`), but cannot corrupt host
memory or cause an unsound accept.

The directory holds `29` `.lean` modules (`14,688` lines; `HostGuestLink`/`GuestLinkKit` deduplicated `-327` LOC in `9efcd5358`); [`Hub.lean`](Hub.lean) re-exports the
other `28`.

| Layer | Files | Contents |
| :--- | :--- | :--- |
| Decode & normalize | [`Ast`](Ast.lean), [`Decode`](Decode.lean), [`Normalize`](Normalize.lean), [`Pipeline`](Pipeline.lean) | `decodeWasmBytes` (core decoder: `\0asm` v1, strict bounded LEB128, structured control); untrusted `decodeNormalizeWasm` (`WNormConfig`, default `isolatedState := true`) rewrites mutable globals, data segments (`__init_data`), `> maxWasmParams`-parameter functions (shadow-stack spill), and empty tables into the core subset; `decodeAndLowerWasm` / `decodeNormalizeAndLowerWasm` |
| Validate & order | [`Validate`](Validate.lean), [`OrderAcyclic`](OrderAcyclic.lean) | Total `validateModule : WModule → Bool` (`i32`/`i64` typing, alignment, data-segment bounds, `maxWasmParams = 4`, `maxWasmResults = 2`); `lowerModule_order_checkAcyclic` proves acyclicity from any duplicate-free callee-first order (`wasmOrderAcyclic`) |
| SFI lowering & safety | [`Contract`](Contract.lean), [`ContractFrame`](ContractFrame.lean), `Lower*` / `BulkLower*` (`4` + `4` files), [`BulkSafety`](BulkSafety.lean), `Safety*` (`6` files), [`WasmTactics`](WasmTactics.lean) | VM-context ABI `(vmCtx, fuel, …params) → (status, remFuel, …results)` (`status` `0` ok / `1` trap / `2` out-of-fuel); bounds-checked loads/stores (`CheckedBnd`), fuel on loops/calls/bulk-memory ops; `WasmMemInv` (`auxBytes = 0`) and `WasmStateMemInv` (isolated `auxBase` at `vmCtx + 24`); `lowerModule_{state_,}acyclic_moduleSccOk_strict` in [`SafetyModule`](SafetyModule.lean) |
| Binary provenance & linking | [`BinaryProv`](BinaryProv.lean), [`HostGuestLink`](HostGuestLink.lean), [`GuestLinkKit`](GuestLinkKit.lean), [`BulkAudit`](BulkAudit.lean) | `WasmCoreBinaryProv` / `WasmBinaryGuestProv` (kernel-checked `.wasm` bytes → `WModule`, sharded via `binaryProv_of_sections5`); `linked_certScc_host_fnSpec`, `linked_certScc_wasmGuest_fnSpec`, and `*_of_validate_renorm` variants compose a `ModuleOk` C0 host with a `LinkedCertScc` guest over the `wasmI32x3GuestExtern` / `wasmI32x3GuestSpec` contract |

## Usage

### Validate, lower, compile, or run a `.wasm` binary

In Lean, call `decodeAndLowerWasm` (core subset) or `decodeNormalizeAndLowerWasm cfg`. From the
shell, [`tools/leanqbe_run/leanqbe_run.py`](../../../tools/leanqbe_run/README.md) wraps the same
pipeline:

```bash
python3 -B tools/leanqbe_run/leanqbe_run.py wasm-check guest.wasm --arch x64 --emit-asm /tmp/g.s
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch arm64 --format elf guest.wasm -o /tmp/g.o
python3 -B tools/leanqbe_run/leanqbe_run.py run guest.wasm 10 2 --fn div_u --fuel 100000  # InterpVM
```

### Link an untrusted guest with a verified C0 host

The host declares the guest as an extern (`wasmI32x3GuestExtern`), proves its own `ModuleOk`
against the abstract `wasmI32x3GuestSpec` (`WasmMemInv` + `WasmPost`) without inspecting the guest
body, and [`HostGuestLink.lean`](HostGuestLink.lean) links the two on a shared x86-64 or AArch64
`Host`. Guest provenance is a `decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)` equation, which
[`BinaryProv.lean`](BinaryProv.lean) proves in the kernel; the largest instance is the
`225,273`-byte ARiSCA guest in
[`Arisca/Build/GuestWmWasm.lean`](../Examples/Arisca/Build/GuestWmWasm.lean)
(`guestWmWasmBytes_size`, `guestWm_decodeNormalizeAndLowerWasm`, `310` functions).

### Native builds, `runExec`, and `FastInterp`

```bash
bash test/binary_layout/run_arisca_full.sh                 # dual-arch ARiSCA host+guest .so audit
bash examples/wasm_sfi_lz4/run_bench.sh --rounds 8 --iters 500  # LZ4+CRC32 SFI vs clang -O3
```

`bv_decide_qbe (arisca := true)` and `arisca_wasm_decide` need
`import BvDecideQbe.AriscaRunExec` (without it, the ARiSCA path throws an error). They run
`LeanQbe.Attest.runExec` / `probeExec` on `shippedAriscaProc` over the closed `425`-function
`shippedAriscaWasmUnit` (`310` guest + `115` host,
[`AriscaWasmShipped.lean`](../Examples/Native/AriscaWasmShipped.lean)). The `.auto` policy uses the
x86-64 `byteSem` realization `shippedAriscaRealX64`
([`NativeAriscaWasm.lean`](../Amd64/Examples/NativeAriscaWasm.lean)) when present. On other hosts it has
`Pack64VM` produce an untrusted ART certificate and checks it with the `45`-function C0 checker
(`ariscaProc`), falling back to verified `interpFlatCallBA`. `.interpOnly` uses
`interpFlatCallBA` only. `.kernelOnly` checks miters of at most `256` AIG gates with
`Cec.verifyBvpFraig` (`≤ std3`, no observation axiom). See
[`AriscaRunExec.lean`](../../../bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean).

### Differential conformance against V8

[`test/wasm_spec/run_wast_diff.py`](../../../test/wasm_spec/run_wast_diff.py) compiles the `.wast`
suites in [`test/wasm_spec/suites/`](../../../test/wasm_spec/suites/) (`5` files) through both the
core and normalizing pipelines to an x86-64 `.so` and compares results with Node.js V8
([`wasm_oracle.mjs`](../../../test/wasm_spec/wasm_oracle.mjs)) or with `.wast` expectations:

```bash
python3 -B test/wasm_spec/run_wast_diff.py --require-oracle   # or --no-oracle without node
```

[`xfail_baseline.json`](../../../test/wasm_spec/xfail_baseline.json) is empty; the last `7` XFAILs
were resolved in `8931fbf44`.

## Guarantees

All listed theorems are `≤ std3` (`propext`, `Classical.choice`, `Quot.sound`).

| Scope | Level | Entry points | Statement |
| :--- | :--- | :--- | :--- |
| Every validated module | QBE IR | [`Claims/Core/WasmSfi`](../../Claims/Core/WasmSfi.lean): `wasm_preserves_host_mem{,_state}`, `lowerModule_{,state_}moduleOk`, `decodeAndLowerWasm_semScc`, `decodeNormalizeAndLowerWasm{,_state}_semScc`, `wasm_status{0,1}_witness` | Disjoint host frame (and isolated `auxBase` region) preserved, `memLen` monotone, `remFuel ≤ fuel`, `status ∈ {0, 1, 2}`; `ModuleOk` for acyclic guests |
| `3`-function sample (`wasmAuditMod`) | Assembly, closed | [`X64/WasmSfi`](../../Claims/X64/WasmSfi.lean) (`x64_wasm_{fnspec,host,sum_safe,write_safe,oob_safe}`), [`Arm64/WasmSfi`](../../Claims/Arm64/WasmSfi.lean) (`arm_wasm_*`) | Loads, conditional call + store, and OOB trap; callee-saved registers, stack, and host heap preserved; stack `≤ 2048` B |
| `4`-function bulk-memory module | Assembly, closed | [`X64/WasmSfiBulk`](../../Claims/X64/WasmSfiBulk.lean) (`x64_bm_{fnspec,host,size,grow,fill,copy,oob}`), [`Arm64/WasmSfiBulk`](../../Claims/Arm64/WasmSfiBulk.lean) (`arm_bm_*`) | `memory.size`, `memory.grow`, `memory.fill`, `memory.copy`, and `u32` wraparound OOB, using static oracles ([`Amd64`](../Amd64/WasmBulkOracle.lean) / [`Arm64`](../Arm64/WasmBulkOracle.lean) `WasmBulkOracle`) |
| ARiSCA `.wasm` binary | QBE IR, kernel | [`GuestWmWasm`](../Examples/Arisca/Build/GuestWmWasm.lean), [`AriscaWasmShipped`](../Examples/Native/AriscaWasmShipped.lean) (`shippedAriscaWasm_{coreBinaryProv,binaryProv,decodeNormalizeAndLowerWasm_semScc}`, `shippedAriscaWasmUnit_fns_length`) | The `225,273`-byte binary decodes (core and normalizing) to `GuestWm.guestWm` (`310` functions) |
| ARiSCA guest + host | Assembly, closed | [`X64/AriscaWasm`](../../Claims/X64/AriscaWasm.lean), [`Arm64/AriscaWasm`](../../Claims/Arm64/AriscaWasm.lean), [`X64/CecHybridGuest`](../../Claims/X64/CecHybridGuest.lean), [`Arm64/CecHybridGuest`](../../Claims/Arm64/CecHybridGuest.lean) | `47`-function ARiSCA host or `CecHybrid` host linked with the closed `310`-function guest (`wm.auxBytes = 0`); guest stack `6352` B (x64) / `5440` B (arm64) |
| Guest-parametric consumers | QBE + Assembly | [`X64/BitblastArisca`](../../Claims/X64/BitblastArisca.lean), [`Arm64/BitblastArisca`](../../Claims/Arm64/BitblastArisca.lean), [`Core/VibesatGf2`](../../Claims/Core/VibesatGf2.lean), [`X64/Vibesat`](../../Claims/X64/Vibesat.lean), [`X64/VibesatClosed`](../../Claims/X64/VibesatClosed.lean) | Soundness for any validated acyclic guest satisfying the extern contract |
| LZ4+CRC32 showcase | QBE + `Pack64VM` | [`WasmShowcase/Proofs.lean`](../Examples/WasmShowcase/Proofs.lean) (`lz4_bytes_semScc`, `lz4_iso_bytes_state_semScc`, `lz4ClosedMod_moduleOk`, `lz4Fi_packed_sound`) | Isolation for `auxBytes = 0` and isolated-state builds of a freestanding C11 codec |

### Trust base and non-claims

- **Memory isolation only.** The proofs do not state functional conformance to the WebAssembly
  specification; that is tested empirically by `run_wast_diff.py`.
- **Supported subset.** Freestanding, single memory, integer only, no imports (except an empty
  import section under `Normalize`), no `start`, no `call_indirect` or non-empty tables, no
  floats, SIMD, threads, reference types, or exceptions.
- **Acyclicity.** `Env.semScc` covers recursive modules at the IR level; `ModuleOk`,
  `OrderAcyclic`, and all closed native certificates require an acyclic call graph. Host-guest
  Assembly certificates require `wm.auxBytes = 0`; `auxBytes > 0` isolation is proved at IR /
  `FastInterp` level.
- **Termination, not liveness.** Fuel guarantees termination; returning trap (`1`) or out-of-fuel
  (`2`) is always allowed.
- **Directive vs. byte level.** The Wasm Assembly certificates stop at Kraken directives (`step1`).
  `shippedAriscaWasmUnit` has an x86-64 `byteSem` realization (`shippedAriscaRealX64`), but no
  Arm64 one. `Claims/{X64,Arm64}/WasmSfi.lean` use `(hints := live)`; `WasmSfiBulk` uses static
  oracles.
- **Provenance.** `Claims/*/AriscaWasm` and `CecHybridGuest` state soundness over `guestWm`; the
  binary-to-`guestWm` equation is exported alongside as a separate theorem
  (`ariscaX64WasmGuest_wasmBytes_decode`, `cecHyb_x64_guest_wasmBytes_decode`). The C++ → `.wasm`
  compilation (`clang` / `wasm-ld`) is untrusted and outside the kernel.
- **Trusted definitions.** `WModule`, `validateModule`, `lowerModule`, the decoders,
  `WasmMemInv` / `WasmStateMemInv`, the Kraken ISA models, Lean's kernel, and for `runExec`
  `LeanQbeAttest` (one observation axiom per call unless `.kernelOnly`).

## Metrics

| Guest | `.wasm` size | Source |
| :--- | ---: | :--- |
| LZ4 + CRC32 ([`examples/wasm_sfi_lz4/`](../../../examples/wasm_sfi_lz4/README.md)) | `4,185` B | [`WasmShowcase/GuestBytes.lean`](../Examples/WasmShowcase/GuestBytes.lean) |
| Vibesat `XorGauss` | `11,721` B | [`Vibesat/Wasm/GuestBytes.lean`](../Examples/Vibesat/Wasm/GuestBytes.lean) |
| Linarith Dual-Simplex (`95` functions) | `10,921` B | [`LinarithDirect/GuestBytes.lean`](../Examples/GrindCheckers/LinarithDirect/GuestBytes.lean) |
| IC3/PDR (`pdrWasmBytes_size`) | `14,108` B | [`Cec/IndInv/WasmPdr/WasmBytes.lean`](../Examples/Cec/IndInv/WasmPdr/WasmBytes.lean) |
| ARiSCA C++20 solver (`310` functions) | `225,273` B | [`Arisca/Build/GuestWmWasm.lean`](../Examples/Arisca/Build/GuestWmWasm.lean) |

Measured runtime overhead (empirical, not proved):

- LZ4+CRC32, `64 KiB` suite, pinned x86-64: `1.240×` total vs. native `clang -O3`
  (`1.061×` on the compute-bound CRC32 kernel); verified `FastInterp` `Pack64VM` is `70.8×`
  ([`wasm_sfi_showcase_bench.md`](../../../docs/reports/wasm_sfi_showcase_bench.md)).
- ARiSCA `619`-circuit `64×64` multiplier suite: Wasm32-SFI solved `604/619` vs. `605/619`
  native, with `1.357×` W-GM same-host overhead
  ([`details_and_claims.md`](../../../docs/details_and_claims.md); see
  [Arisca/README.md](../Examples/Arisca/README.md)).

## Verification commands

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.WasmSfi LeanQbe.Claims.X64.WasmSfi LeanQbe.Claims.X64.WasmSfiBulk \
  LeanQbe.Claims.Arm64.WasmSfi LeanQbe.Claims.Arm64.WasmSfiBulk
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbeTest.T.WasmDecodeProvenanceTest LeanQbeTest.T.NativeAriscaWasmShippedTest \
  LeanQbeTest.T.WasmShowcaseTest LeanQbeTest.T.WasmSpecM0Test LeanQbeTest.T.WasmSpecM1Test
```

## Further reading

[LeanQbe-README.md](../../../LeanQbe-README.md) · [LeanQbe/T/README.md](../README.md) ·
[Arisca/README.md](../Examples/Arisca/README.md) · [Cec/README.md](../Examples/Cec/README.md) ·
[bv_decide_qbe/README.md](../../../bv_decide_qbe/README.md) ·
[docs/claims.d/wasm_sfi.json](../../../docs/claims.d/wasm_sfi.json) ·
[wasm_sfi_arisca_status.md](../../../docs/reports/wasm_sfi_arisca_status.md)
