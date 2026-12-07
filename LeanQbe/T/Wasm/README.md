# WebAssembly Software Fault Isolation Sandboxing (`LeanQbe.T.Wasm`)

**`LeanQbe.T.Wasm`** is LeanQbe's formally verified **Software Fault Isolation (SFI)** frontend and
lowering pipeline for freestanding (no-WASI) WebAssembly 1.0/2.0 modules. It enables **Paradigm C
("Sandboxed Untrusted Heuristics + Verified C0 Checker")**: complex, unverified C11/C++20/Rust
solvers compile to `wasm32-unknown-unknown`, lower into LeanQbe's typed SSA IR with **`0` solver
WP proof LOC**, and execute inside a formally isolated linear-memory arena while a verified
[Extended C0](../Frontend/C0/README.md) host checks their output against untouched host inputs
(TOCTOU-free). Even a buggy or hostile guest can only cause rejection (`UNKNOWN` or trap), never an
unsound verdict or host-memory corruption.

The subsystem (`27` `.lean` modules [`14,544` `.lean` LOC; `28` files total w/ README] in
[`LeanQbe/T/Wasm/`](.), re-exported by [`Hub.lean`](Hub.lean)) has four layers:

1. **Binary decoding & untrusted normalization ([`Ast.lean`](Ast.lean), [`Decode.lean`](Decode.lean), [`Normalize.lean`](Normalize.lean), [`Pipeline.lean`](Pipeline.lean)):**
   Core `decodeWasmBytes` decodes `\0asm` v1 with strict bounded LEB128 (`u32`/`u64`/`s32`/`s64`/`s33`),
   sections `1, 3, 5, 6` (immutable globals), `7, 10, 11, 12` (`DataCount` before `Code`), and
   `109` integer, structured-control, linear-memory, and bulk-memory instructions. Untrusted
   `decodeNormalizeWasm` additionally strips `0`-element unused tables (`Sec 4`/`Sec 9`), inlines
   small helpers, and lowers mutable globals (`0x24 global.set`) and `> 4`-parameter calls onto an
   isolated auxiliary buffer (`auxBase` at `[vmCtx + 24]`, default `isolatedState := true`, or
   legacy `auxBytes = 0` inside linear memory via synthetic `__init_data`). Both decoders are
   kernel-reducible (structural recursion + pure AVL `StrSet`/`NatSet`).
2. **Validation & syntactic topological acyclicity ([`Validate.lean`](Validate.lean), [`OrderAcyclic.lean`](OrderAcyclic.lean)):**
   Total `validateModule : WModule → Bool` checks `i32`/`i64` types, polymorphic unreachable
   stacks, alignment (`2^align ≤ width.bytes`), active data-segment bounds
   (`offset + len ≤ min(2^32, initPages * 65536)`), `auxBytes ≤ 2^32`, distinct names, and ABI
   arity caps (`maxWasmParams = 4`, `maxWasmResults = 2`). `lowerModule_order_checkAcyclic` proves
   `Module.checkAcyclic = true` for any duplicate-free callee-first permutation (`wasmOrderAcyclic`)
   purely from the Wasm AST without kernel-reducing PHOAS `lowerSeq`.
3. **SFI lowering & universal isolation ([`Contract.lean`](Contract.lean), [`BulkLower.lean`](BulkLower.lean), [`Lower.lean`](Lower.lean), [`BulkSafety.lean`](BulkSafety.lean), [`Safety.lean`](Safety.lean), [`WasmTactics.lean`](WasmTactics.lean)):**
   Every lowered function uses the VM-context SFI ABI `(vmCtx : i64, fuel : i64, ...params) →
   (status : i32, remFuel : i64, ...results)` (`status = 0` ok, `1` trap, `2` out-of-fuel; `vmCtx`
   holds `[memBase, memLen, memCap]` in `24 B`, plus `auxBase` at `+24` when `auxBytes > 0`). All
   loads/stores enforce 64-bit overflow-free bounds (`zext32(idx) + off + width ≤ᵤ curLen`) with an
   entry-snapshot `memLen0` fast path, `CheckedBnd` coalescing, explicit division/remainder trap
   guards, branchless SWAR `popcnt`, and fuel metering on every `loop`, `call`, `memory.grow`
   (per-page, atomic OOF), `memory.fill`, and `memory.copy` (overlap-safe, upfront fuel check,
   atomic OOF). Lowering never emits `.hlt`.
4. **Kernel binary provenance & host+guest linking ([`BinaryProv.lean`](BinaryProv.lean), [`HostGuestLink.lean`](HostGuestLink.lean), [`BulkAudit.lean`](BulkAudit.lean)):**
   `WasmCoreBinaryProv` and `WasmBinaryGuestProv` tie raw `.wasm` `ByteArray`s directly to
   validated `WModule`s in Lean's kernel via `O(n)` `List UInt8` stream decoders
   (`binaryProv_of_sections5`), and `HostGuestLink` composes arbitrary acyclic `ModuleOk` C0 hosts
   with `LinkedCertScc` Wasm guests on shared x86-64 / AArch64 hosts.

---

## All Usage Modes

| Mode | Entrypoint / Script / API | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. Validate, audit, & lower `.wasm` binaries** | `decodeAndLowerWasm`, `decodeNormalizeAndLowerWasm`, `wasmOrderAcyclic`, [`leanqbe_run.py`](../../../tools/leanqbe_run/README.md) `wasm-check` | Kernel `WModule` / `LeanQbe.T.Module` + optional `.s` | Universal `Env.semScc` & acyclic `ModuleOk` SFI isolation (`≤ std3`) for every accepted module |
| **2. Link untrusted guest + verified C0 host** | [`HostGuestLink.lean`](HostGuestLink.lean) (`linked_certScc_host_fnSpec`), [`BinaryProv.lean`](BinaryProv.lean) (`WasmBinaryGuestProv`) | Arbitrary `[hh : Host]` (`x86-64` / `AArch64`) or closed `QbeUnit` | Composes `ModuleOk` host + `LinkedCertScc` guest (`0` solver WP LOC); `BinaryProv` kernel-proves `.wasm → WModule` |
| **3. Dual-arch native ELF64/asm, `runExec`, & `FastInterp`** | `linked_seg_cert!`, `leanqbe_run.py compile\|run`, [`run_arisca_full.sh`](../../../test/binary_layout/run_arisca_full.sh), [`run_bench.sh`](../../../examples/wasm_sfi_lz4/run_bench.sh), `Pack64VM`, [`AriscaRunExec.lean`](../../../bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean) | Linux x86-64 / AArch64 (`.s`, `AsmV2` ELF64 `.o`, `.so`), `InterpVM`, `Pack64VM`, `runExec` | Closed Kraken Assembly (`step1`) certs or fuel-free `Pack64VM` (`Verified6`) soundness (`≤ std3`); `runExec` mints 1 obs axiom unless `.kernelOnly` |
| **4. Wasm spec / V8 differential conformance** | [`test/wasm_spec/run_wast_diff.py`](../../../test/wasm_spec/run_wast_diff.py) + [`wasm_oracle.mjs`](../../../test/wasm_spec/wasm_oracle.mjs) + [`xfail_baseline.json`](../../../test/wasm_spec/xfail_baseline.json) | Native x86-64 `.so` vs. Node.js V8 (`WebAssembly`) or `.wast` expectations | **Differential testing only** (`0` formal Wasm functional conformance proofs; `0` tracked XFAILs) |

### 1. Validating, Auditing, & Lowering `.wasm` Modules (`Pipeline`, `OrderAcyclic`, `leanqbe_run.py`)

In Lean, pass raw `.wasm` bytes to `decodeAndLowerWasm` (strict core, `auxBytes = 0`) or
`decodeNormalizeAndLowerWasm cfg` (`WNormConfig`, defaulting to `isolatedState := true`), and
establish acyclicity along any callee-first index permutation `order` via
`lowerModule_order_checkAcyclic`. From the command line, [`leanqbe_run.py`](../../../tools/leanqbe_run/leanqbe_run.py)
audits, compiles, or interprets any freestanding `.wasm` binary:

```bash
# Decode, normalize, validate, inspect SFI isolation & topological acyclicity, and emit x64 asm
python3 -B tools/leanqbe_run/leanqbe_run.py wasm-check guest.wasm --arch x64 --emit-asm /tmp/g.s

# Compile freestanding .wasm directly to x86-64 / AArch64 asm or vendor-table AsmV2 ELF64 .o
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch x64   --format elf guest.wasm -o /tmp/g_x64.o
python3 -B tools/leanqbe_run/leanqbe_run.py compile --arch arm64 --format elf guest.wasm -o /tmp/g_arm64.o

# Execute a scalar exported function inside the machine-free verified InterpVM (auto vmCtx + arena)
python3 -B tools/leanqbe_run/leanqbe_run.py run guest.wasm 10 2 --fn div_u --fuel 100000
```

### 2. Linking Untrusted Guests + Verified C0 Hosts (`HostGuestLink` & `WasmBinaryGuestProv`)

A verified C0 host declares a single multi-return Wasm extern (`wasmI32x3GuestExtern guestName`:
`[i64, i64, i32, i32, i32] → [i32, i64, i32]`), proves its own `ModuleOk` against the abstract
`wasmI32x3GuestSpec` contract (`WasmMemInv` + `WasmPost`), and compiles to a `LinkedCert` without
ever inspecting the guest's body. [`HostGuestLink.lean`](HostGuestLink.lean) then links host and
guest (`LinkedCertScc`) on any shared machine-code `Host`:

- `linked_certScc_wasmGuest_fnSpec` & `linked_certScc_host_fnSpec` consume a
  `decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)` provenance equality (produced directly in
  Lean's kernel by `WasmBinaryGuestProv.decodeNormalizeAndLower_ok` in [`BinaryProv.lean`](BinaryProv.lean)).
- `linked_certScc_host_fnSpec_of_validate_renorm` directly accepts `validateModule wm = true` +
  `Fn.renorm`-materialized guests (used by closed dual-arch `AriscaWasm` and `CecHybridGuest`).
- For large multi-hundred-function binaries, [`BinaryProv.lean`](BinaryProv.lean) provides sharded
  5-section `O(n)` list-stream decoding (`binaryProv_of_sections5`), instantiated on the
  `225,273`-byte canonical `.wasm` binary for the `310`-function ARiSCA guest in
  [`GuestWmWasm.lean`](../Examples/Arisca/Build/GuestWmWasm.lean) and
  [`AriscaWasmShipped.lean`](../Examples/Native/AriscaWasmShipped.lean).

### 3. Native Dual-Arch (`x86-64` / `AArch64`), `runExec`, & Verified `FastInterp` (`Pack64VM`)

```bash
# Dual-arch live .so build + binary_layout_{x64,arm64}! audit for 47-fn ARiSCA host + 310-fn Wasm guest
bash test/binary_layout/run_arisca_full.sh

# Freestanding C11 LZ4+CRC32 Wasm-SFI showcase: x86-64 native vs clang -O3 + FastInterp Pack64VM
bash examples/wasm_sfi_lz4/run_bench.sh --rounds 8 --iters 500
```

In Lean proofs, under default `import BvDecideQbe`, `bv_decide_qbe (arisca := true)` dispatches
through `AriscaFFI` (`libarisca_qbe.so`) and mints `_leanqbe.bv_solve.ax` (and legacy
`LeanQbeTest.T.WasmAriscaPilotTactic` mints `_leanqbe.arisca_wasm.ax_*`). Importing
[`BvDecideQbe.AriscaRunExec`](../../../bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean) activates
`runExec`-backed `arisca_wasm_decide` and `bv_decide_qbe (arisca := true)` over the closed `425`-fn
QBE-IR `shippedAriscaWasmUnit` (`310` guest + `115` host): `.interpOnly` runs pure verified
`interpFlatCallBA` (`_interp_obs`), `.kernelOnly` certifies miters `≤ 256` AIG gates via
`Cec.verifyBvpFraig` (`≤ std3`, `0` extra axioms, without kernel-reducing `shippedAriscaWasmUnit`),
while default `.auto` accelerates via `libarisca_qbe.so` (`AriscaFFI`) and records `_interp_obs`
through `LeanQbe.Attest.setInterpHook` (`shippedAriscaInterpHook`) — making `libarisca_qbe.so`,
`AriscaFFI`, and the hook trust-bearing for `_interp_obs` because `shippedAriscaWasmUnit` has no
`@[native_realization]` yet (`LeanQbeAttest` trusts hook outputs verbatim without re-running
`interpFlatCallBA`). Fuel-free `FastInterp` `Pack64VM` (`Verified6`) covers closed `12`-fn
`lz4FiMod` ([`WasmShowcase/Proofs.lean`](../Examples/WasmShowcase/Proofs.lean)) and guest-parametric
`bvAriscaFi`, `cecHybFi`, and `vibesatFi` ([`SolverInstances.lean`](../Examples/FastInterp/SolverInstances.lean),
[`VibesatFiLemmas.lean`](../Examples/FastInterp/VibesatFiLemmas.lean)).

### 4. Wasm 1.0/2.0 Differential Conformance vs. Node.js V8 (`test/wasm_spec/`)

[`run_wast_diff.py`](../../../test/wasm_spec/run_wast_diff.py) compiles every supported `.wast`
module in [`test/wasm_spec/suites/`](../../../test/wasm_spec/suites/) through both `Decode` and
`Normalize` (`wasm_lean_bridge.lean` → x86-64 `.so` via `wasm_trampoline.s` + `wasm_host_runner.c`),
checks assertions and out-of-fuel atomicity against Node.js V8 (`wasm_oracle.mjs`), and reconciles
divergences against [`xfail_baseline.json`](../../../test/wasm_spec/xfail_baseline.json):

```bash
# Full differential conformance matrix against Node.js V8 (use --no-oracle if `node` is absent)
python3 -B test/wasm_spec/run_wast_diff.py --require-oracle
python3 -B test/wasm_spec/run_wast_diff.py --no-oracle
```

---

## Proven Guarantees, TCB & Explicit Non-Claims

Every Lean theorem listed below is kernel-checked using only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`, written `≤ std3`; `0` `sorry`, `0` custom axioms).

| Layer / Artifact | Level | Stack Bound (`x64 / arm64`) | Headline Theorems & `Claims/` Entrypoints | What Is Proved |
| :--- | :---: | :---: | :--- | :--- |
| **Universal IR SFI isolation & acyclicity** | **QBE** (universal, `∀ m`) | — | [`Core/WasmSfi`](../../Claims/Core/WasmSfi.lean) (`wasm_preserves_host_mem{,_state}`, `lowerModule_{state_,}moduleOk`, `decodeAndLowerWasm_semScc`, `decodeNormalizeAndLowerWasm{_state,}_semScc`, `wasm_status{0,1}_witness`), [`OrderAcyclic`](OrderAcyclic.lean) (`lowerModule_order_checkAcyclic`), [`Safety`](Safety.lean) (`lowerModule_{state_,}acyclic_moduleSccOk_strict`) | Every validated `.wasm` module (`auxBytes = 0` or `> 0`) preserves arbitrary disjoint host frame `R` and isolated `auxBase`, grows `memLen` monotonically, bounds `remFuel ≤ fuel`, returns `status ∈ {0, 1, 2}`, and satisfies `ModuleOk` / depth-decoupled `ModuleSccOk` when acyclic |
| **Sample `3`-fn SFI certs (`wasmAuditMod`)** | **Assembly** (closed, `∀ Host`) | `≤ 2,048 B` / `≤ 2,048 B` | [`X64/WasmSfi`](../../Claims/X64/WasmSfi.lean), [`Arm64/WasmSfi`](../../Claims/Arm64/WasmSfi.lean) (`{x64,arm}_wasm_{fnspec,host,sum_safe,write_safe,oob_safe}`) | Closed `3`-chunk SysV / AAPCS64 execution for `mix32`, `write_hash`, `sum_mix` (looping loads, conditional call + store, and `memLen = 4, len = 16` OOB trap) preserving callee-saved regs, stack, and disjoint host heap `R` |
| **Bulk-memory `4`-fn SFI certs (`wasmBulkMod`)** | **Assembly** (closed, `∀ Host`, H1-clean) | `≤ 2,048 B` / `≤ 2,048 B` | [`X64/WasmSfiBulk`](../../Claims/X64/WasmSfiBulk.lean), [`Arm64/WasmSfiBulk`](../../Claims/Arm64/WasmSfiBulk.lean) (`{x64,arm}_bm_{fnspec,host,size,grow,fill,copy,oob}`) | Closed `4`-chunk static-oracle certs (`WasmBulkOracle.hints`, `0` `MainHints`/`Spill`/`Live` imports) for `memory.size`, `memory.grow`, `memory.fill`, `memory.copy`, and adversarial `u32` wraparound OOB (`dst = 0xFFFFFFF0, n = 32`) |
| **Kernel `.wasm` binary decode provenance (`225,273` B)** | **QBE** (`≤ std3`, kernel) | — | [`BinaryProv`](BinaryProv.lean) (`WasmCoreBinaryProv`, `WasmBinaryGuestProv`, `binaryProv_of_sections5`), [`GuestWmWasm`](../Examples/Arisca/Build/GuestWmWasm.lean) (`guestWmWasmBytes_size`, `guestWm_decode{,AndLower,Normalize,NormalizeAndLower}Wasm`), [`AriscaWasmShipped`](../Examples/Native/AriscaWasmShipped.lean) (`shippedAriscaWasm_{coreBinaryProv,binaryProv,decodeNormalizeAndLowerWasm_semScc}`, `shippedAriscaWasmUnit`, `shippedAriscaWasm_tier0_interp{,BA}_returns`) | Proves in Lean's kernel that the canonical `225,273`-byte `.wasm` binary decodes to `310`-fn `GuestWm.guestWm` under both `decodeWasmBytes` and `decodeNormalizeWasm coreNormCfg`, closing the `425`-fn `shippedAriscaWasmUnit` (`310` guest + `115` host) and removing out-of-kernel `build_wasm.py` AST extraction from the binary-to-`WModule` provenance TCB |
| **Closed `310`-fn ARiSCA & `CecHybridGuest`** | **Assembly** (closed, `∀ Host`) | Guest `6,352 B` / `5,440 B`; host `≤ 32,768 B` / `31,120 B` | [`X64/AriscaWasm`](../../Claims/X64/AriscaWasm.lean), [`Arm64/AriscaWasm`](../../Claims/Arm64/AriscaWasm.lean) (`arisca*WasmGuest_{stack_bound,linked_fnSpec,bytes_eventually}`), [`X64/CecHybridGuest`](../../Claims/X64/CecHybridGuest.lean), [`Arm64/CecHybridGuest`](../../Claims/Arm64/CecHybridGuest.lean) (`cecHyb_*_guest_{bound_eq,linked_fnSpec,sound_of_host,accept_sound,cex_sound}`) | Composes `47`-fn ARiSCA host or `584`-fn live (`620` pre-trim) `CecHybrid` host with closed `310`-fn `guest{X64,Arm64}CertScc` (`wm.auxBytes = 0`, `0` guest hypotheses): `20 → ariscaCircuitProp` / `MiterEquiv`, `10 → MiterNonEquiv`, full `WasmMemInv` framing |
| **Guest-parametric `Bitblast+ARiSCA` & `Vibesat`** | **QBE** + **Assembly** (parametric) | `baCert`: `30,992 B`; `Vibesat`: `1,864 B` / `1,648 B` (guest `≤ 1,048` / `864 B`) | [`X64/BitblastArisca`](../../Claims/X64/BitblastArisca.lean), [`Arm64/BitblastArisca`](../../Claims/Arm64/BitblastArisca.lean), [`Core/VibesatGf2`](../../Claims/Core/VibesatGf2.lean) (`valid_wasm_semScc`), [`X64/Vibesat`](../../Claims/X64/Vibesat.lean), [`Arm64/Vibesat`](../../Claims/Arm64/Vibesat.lean), [`X64/VibesatClosed`](../../Claims/X64/VibesatClosed.lean), [`Arm64/VibesatClosed`](../../Claims/Arm64/VibesatClosed.lean) | Soundness (`20 → BVLogicalExpr.Unsat` / `CNF.Unsat`, `10 → CNF.Sat`) parametric over any validated acyclic Wasm guest `LinkedCert{,Scc}` (`wm.auxBytes = 0`; `10` undischarged guest hyps on `BitblastArisca`; `12–16` on `Vibesat`) |
| **Freestanding LZ4+CRC32 showcase** | **QBE** + `Pack64VM` (closed) | x64 `.s`: `≤ 296 B` (`WasmShowcaseX64Test`) | [`WasmShowcase/Proofs.lean`](../Examples/WasmShowcase/Proofs.lean) (`lz4_{bytes_semScc,iso_bytes_state_semScc}`, `lz4CoreMod_moduleOk`, `lz4IsoCoreMod_state_moduleOk`, `lz4ClosedMod_moduleOk`, `lz4Fi_verified6`, `lz4Fi_packed_sound`) | Dual-mode (`auxBytes = 0` & `auxBytes = 8`) isolation + closed `12`-fn `Pack64VM` `status ∈ {0, 1, 2, 3}` and host-frame preservation for a real freestanding C11 codec |

### Trusted Computing Base & Explicit Non-Claims

- **SFI memory safety ONLY — NOT functional Wasm spec conformance:** Proofs guarantee that a
  validated guest preserves disjoint host memory `R` (and `auxBase`), grows `memLen` monotonically
  within `memCap`, respects `remFuel ≤ fuel`, and never escapes with UB or `.hlt`
  (`status ∈ {0, 1, 2}`). Functional agreement with the WebAssembly 1.0/2.0 specification is checked
  only empirically via [`run_wast_diff.py`](../../../test/wasm_spec/run_wast_diff.py) vs. V8.
- **Freestanding, single-memory, acyclic integer subset:** `T/Wasm` explicitly rejects WASI / host
  imports (`Sec 2`, except empty `0`-import sections in `Normalize`), `start` (`Sec 8`),
  `call_indirect` (`0x11`), non-empty tables/elements (`Sec 4`/`Sec 9`), multiple memories,
  floating-point (`f32`/`f64`), `v128` SIMD, threads/atomics, GC/reference types, and exception
  handling. `validateModule` enforces `≤ 4` params and `≤ 2` results (`Normalize` spills `> 4`
  params onto a shadow stack). While `Env.semScc` covers arbitrary recursive/cyclic Wasm modules at
  the IR level, `ModuleOk`, `OrderAcyclic`, and all closed native certificates require an **acyclic
  topological call graph**, and all Assembly host-guest certificates (`AriscaWasm`, `BitblastArisca`,
  `CecHybridGuest`, `VibesatClosed`) currently require **`wm.auxBytes = 0`** (`auxBytes > 0`
  isolation via `WasmStateMemInv` is currently proved at QBE-IR/`FastInterp` level only).
- **Fuel-bounded termination vs. partial correctness:** Fuel decrements on every `loop`, `call`,
  `memory.grow`, `memory.fill`, and `memory.copy` guarantee total termination (`status = 2` on OOF,
  with upfront atomic OOF checks on bulk ops and `memory.grow`). Returning `status = 1` (trap) or
  `status = 2` (OOF) is always permitted by `WasmPost`; no non-trapping or liveness guarantee is
  proved for untrusted guests.
- **Assembly directives (`step1`) vs. fetched machine bytes (`stepB`), live hints, & oracle drift:**
  All Wasm Assembly certificates stop at Kraken directives (`step1`), not `byteSem` (`stepB`), and
  `425`-fn `shippedAriscaWasmUnit` is closed at QBE-IR / `.interp` level only (no Assembly/`byteSem`
  realization yet). `Claims/{X64,Arm64}/WasmSfi.lean` still use `(hints := live)` (unlike H1-clean
  `WasmSfiBulk`), and `BitblastArisca`/`Vibesat` remain guest-parametric at the Assembly level.
  Older docstrings in `Claims/*/AriscaWasm.lean` predate `74f835397` (`GuestWmWasm`) and still cite
  `build_wasm.py` for binary-to-`guestWm` provenance (and Assembly `Claims/*/AriscaWasm` /
  `CecHybridGuest` certs state soundness starting from `guestWm` rather than chaining the
  `guestWmWasmBytes` theorem in `Claims/`); note also that pre-wave static oracles for legacy
  `AriscaCertWasmGuest`/`BitblastArisca` certs were flagged for post-wave regen in
  [`wasm_sfi_arisca_status.md`](../../../docs/reports/wasm_sfi_arisca_status.md).
- **Binary provenance vs. C/C++ compilation & shared TCB:** `GuestWmWasm` kernel-verifies decoding
  the `225,273`-byte canonical `.wasm` binary to `guestWm` under `coreNormCfg` (removing
  `build_wasm.py` AST extraction from the binary-to-`WModule` TCB); upstream `clang`/`wasm-ld`
  source compilation is untrusted and never affects checker soundness. Trusted definitions include
  `WModule`, `validateModule`, `lowerModule`, `decode*`, `WasmMemInv`/`WasmStateMemInv`, Lean's
  kernel, `Kraken.{X64,AArch64}`, `LeanQbeAttest` (1 obs axiom in `runExec` unless `.kernelOnly`;
  note `LeanQbe.Attest.setInterpHook` is **trust-bearing** because `LeanQbeAttest` trusts hook
  outputs verbatim when minting `_interp_obs`), and host linkers/runtimes for `.so` and `FastInterp`
  CLI runs.

---

## Grounded Metrics, Conformance & Verification Commands

### 1. Sandboxed Wasm Guests & Host Consumers at `HEAD`

| Guest / Consumer | `.wasm` Size | Guest Fns (raw / norm) | Host Fns | Status on `HEAD` |
| :--- | :---: | :---: | :---: | :--- |
| **`wasmAuditMod`** (`Claims/*/WasmSfi`) | `194 B` (test) | `3 / 3` | — | Closed dual-arch Assembly certs (`≤ 2,048 B` stack) + `WasmCoreBinaryProv` |
| **`wasmBulkMod`** (`Claims/*/WasmSfiBulk`) | — | `4 / 4` | — | Closed dual-arch H1-clean static-oracle Assembly certs (`memory.size/grow/fill/copy`) |
| **`LZ4 + CRC32`** ([`examples/wasm_sfi_lz4/`](../../../examples/wasm_sfi_lz4/README.md)) | `4,185 B` | `5` (`6` / `5`) | `5` (`11` closed; `12` FI) | Closed IR (`auxBytes = 0` & `8`), `Pack64VM` `Verified6`, pinned x64 bench (`1.240×` vs `clang -O3`) |
| **`Vibesat` `XorGauss`** ([`GuestBytes.lean`](../Examples/Vibesat/Wasm/GuestBytes.lean)) | `11,721 B` (`+993 B` hostile) | `10 / 11` (`1 / 2`) | `438` (`472` pre-trim) | Closed IR `semScc` + host `ModuleOk`; guest-parametric dual-arch Assembly & `FastInterp` |
| **`ARiSCA` C++20 solver** ([`GuestWmWasm.lean`](../Examples/Arisca/Build/GuestWmWasm.lean)) | `225,273 B` (canonical) | `310 / 310` | `47` (`115` BA; `584` CecHyb) | Kernel `.wasm → guestWm` provenance (`≤ std3`); closed `425`-fn `shippedAriscaWasmUnit` + `runExec`; closed dual-arch `AriscaWasm` & `CecHybridGuest` (`6,352 B` / `5,440 B` guest stack) |
| **`Cec/IndInv/WasmPdr` (IC3/PDR)** ([`WasmPdr/Bridge.lean`](../Examples/Cec/IndInv/WasmPdr/Bridge.lean), [`WasmBytes.lean`](../Examples/Cec/IndInv/WasmPdr/WasmBytes.lean)) | `14,108 B` | `35 / 35` | `547` + `1` (`583` linked) | Merged on `HEAD` (`7c342d77b`): kernel `WasmCoreBinaryProv` & `WasmBinaryGuestProv coreNormCfg`, closed `583`-fn `aigPdrLinkedMod` (`0` externs/exits) + `36`-fn `pdrWasmFiMod` (`FastInterp`, `CecWasmPdrTest`) |
| **`GrindCheckers/LinarithDirect`** ([`DirectProc.lean`](../Examples/GrindCheckers/LinarithDirect/DirectProc.lean), [`GuestBytes.lean`](../Examples/GrindCheckers/LinarithDirect/GuestBytes.lean)) | `10,921 B` | `95 / 96` | `17` + `1` (`114` linked) | C++20 Dual-Simplex guest + `lfkModule` + `WasmHost` (`114`-fn `lfkDirectMod`, `FastInterp` `Verified6` + test-scoped x86-64 `byteSem` `lfkDirectReal`) |

### 2. V8 Differential Conformance & Empirical SFI Overhead

- **V8 differential `.wast` suite ([`test/wasm_spec/`](../../../test/wasm_spec/run_wast_diff.py),
  configured at `HEAD`, not re-run on this docs-only branch):** `5` suites (`685` LOC, `31` module
  plans = `19` runnable + `12` negative, `156` commands = `150` assertions + `6` stateful invokes)
  covering **`108 / 108`** non-delimiter core opcodes (`109` supported instructions incl. `else`).
  Scores **`324`** checks across both `Decode` and `Normalize` pipelines (including `6` atomic OOF
  checks on `memory.fill`/`copy`/`grow`) plus **`4`** `UNSUPPORTED` partition probes (`float`,
  `import`, `op_0x11` `call_indirect`, `section_8_start`), with **`0` XFAILs** in
  [`xfail_baseline.json`](../../../test/wasm_spec/xfail_baseline.json) (`{"entries": []}`, all `7`
  prior XFAILs resolved at `8931fbf44`).
- **Empirical runtime overhead (not formally proved):**
  - **Freestanding C11 LZ4+CRC32 `64 KiB` pinned x86-64 ([`wasm_sfi_showcase_bench.md`](../../../docs/reports/wasm_sfi_showcase_bench.md)):**
    **`1.240×`** total over native `clang -O3` (`1.061×–1.070×` compute-bound `lz4_crc32`;
    `1.586×–2.279×` memory-heavy compress/decompress; `70.8×` verified `FastInterp Pack64VM`), with
    all `4` adversarial OOB / `u32`-wraparound / OOF attacks trapping cleanly and `4 KiB` host
    canaries untouched.
  - **`619`-circuit `64×64` ARiSCA multipliers (`@ 10,000 s`, AMD EPYC Zen 5, [`Arisca/README.md`](../Examples/Arisca/README.md)):**
    `604/619` solved and C0-checked in `< 4 GiB` `.checked` Wasm32 linear memory at **`1.357× W-GM`**
    same-host overhead vs. native C++20 (`605/619`).

### 3. Verification Commands

```bash
# Build all Core, X64, and Arm64 Wasm SFI Claims/ audit hubs (inline #guard_msgs axiom checks)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.WasmSfi LeanQbe.Claims.X64.WasmSfi LeanQbe.Claims.X64.WasmSfiBulk \
  LeanQbe.Claims.Arm64.WasmSfi LeanQbe.Claims.Arm64.WasmSfiBulk

# Verify 225,273B kernel binary decode provenance, 425-fn shippedAriscaWasmUnit, LZ4 showcase, & M0/M1 tests
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbeTest.T.WasmDecodeProvenanceTest LeanQbeTest.T.NativeAriscaWasmShippedTest \
  LeanQbeTest.T.WasmShowcaseTest LeanQbeTest.T.WasmShowcaseX64Test \
  LeanQbeTest.T.WasmSpecM0Test LeanQbeTest.T.WasmSpecM1Test
```

---

## Layout & Further Reading

| Path | Contents |
| :--- | :--- |
| [`LeanQbe/T/Wasm/`](.) (`27` `.lean` files, `14,544` LOC) | [`Ast`](Ast.lean), [`Contract`](Contract.lean), [`Validate`](Validate.lean), [`Decode`](Decode.lean), [`Normalize`](Normalize.lean), [`Pipeline`](Pipeline.lean), [`BulkLower*`](BulkLower.lean) (`4`), [`Lower*`](Lower.lean) (`4`), [`BulkSafety`](BulkSafety.lean), [`Safety*`](Safety.lean) (`6`), [`OrderAcyclic`](OrderAcyclic.lean), [`BinaryProv`](BinaryProv.lean), [`HostGuestLink`](HostGuestLink.lean), [`BulkAudit`](BulkAudit.lean), [`WasmTactics`](WasmTactics.lean), [`Hub`](Hub.lean) |
| [`LeanQbe/Claims/{Core,X64,Arm64}/WasmSfi*`](../../Claims/Core/WasmSfi.lean) (`5` hubs) + [`WasmBulkOracle.lean`](../Amd64/WasmBulkOracle.lean) | Universal IR SFI hub, closed dual-arch `3`-chunk sample & H1-clean `4`-chunk bulk-memory certs, and dual-arch static oracles ([Arm64](../Arm64/WasmBulkOracle.lean)) |
| [`GuestWmWasm*.lean`](../Examples/Arisca/Build/GuestWmWasm.lean) (`10` files) & [`AriscaWasmShipped.lean`](../Examples/Native/AriscaWasmShipped.lean) | Sharded `225,273 B` canonical `.wasm` binary provenance (`S00..S08`) for `310`-fn `GuestWm` and closed `425`-fn `shippedAriscaWasmUnit` |
| [`test/wasm_spec/`](../../../test/wasm_spec/) (`12` files) & `LeanQbeTest/T/*Wasm*` (`40` files: `39` `.lean` + `WasmAriscaFullFfi.c`) | `5` `.wast` conformance suites, V8 oracle (`wasm_oracle.mjs`), x64 runner (`wasm_host_runner.c`, `wasm_trampoline.s`), `xfail_baseline.json`, and Lean SFI/provenance/audit tests |
| [`examples/wasm_sfi_lz4/`](../../../examples/wasm_sfi_lz4/) (`10` files) & [`WasmShowcase/`](../Examples/WasmShowcase/) (`5` files, `3,160` LOC) | Reproducible freestanding C11 LZ4+CRC32 Wasm-SFI guest, dual `auxBytes = 0/8` proofs, `Pack64VM` `Verified6`, and pinned `64 KiB` benchmark harness |

**Further reading:** [LeanQbe-README.md](../../../LeanQbe-README.md) ·
[LeanQbe/T/README.md](../README.md) · [Frontend/C0/README.md](../Frontend/C0/README.md) ·
[Arisca/README.md](../Examples/Arisca/README.md) · [Cec/README.md](../Examples/Cec/README.md) ·
[Kissat/README.md](../Examples/Kissat/README.md) · [bv_decide_qbe/README.md](../../../bv_decide_qbe/README.md) ·
[tools/leanqbe_run/README.md](../../../tools/leanqbe_run/README.md) ·
[docs/details_and_claims.md](../../../docs/details_and_claims.md) ·
[docs/benchmark_provenance.md](../../../docs/benchmark_provenance.md) ·
`docs/claims.d/` ([wasm_sfi](../../../docs/claims.d/wasm_sfi.json),
[arisca](../../../docs/claims.d/arisca.json),
[bitblast_arisca_cert](../../../docs/claims.d/bitblast_arisca_cert.json),
[vibesat_gf2](../../../docs/claims.d/vibesat_gf2.json)) ·
[wasm_sfi_arisca_status.md](../../../docs/reports/wasm_sfi_arisca_status.md) ·
[wasm_sfi_showcase_bench.md](../../../docs/reports/wasm_sfi_showcase_bench.md).
