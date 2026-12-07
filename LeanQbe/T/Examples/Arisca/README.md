# Algebraic Multiplier & Datapath Verification (`ARiSCA`)

**ARiSCA** verifies combinational multipliers and arithmetic bitvector miters in the AMulet/SCA
lineage by backward-rewriting a target specification polynomial to `0` over `ℤ / 2^w` (`1 ≤ w ≤ 128`,
modulo Boolean idempotence `x² = x` and half-adder vanishing pairs). Proofs are encoded as **ART
v1 / v1.5** (Algebraic Reduction Trace) streams (`AR_ART_MAGIC = 0x31545241`) supporting unsigned
multipliers (`spec = 0`), two's-complement signed multipliers (`spec = 1`), and `w`-bit
combinational miters (`spec = 2`, `SPEC_MITER`, `O = 2w`, [`Spec/Sem.lean`](Spec/Sem.lean)).

LeanQbe provides three ARiSCA implementations:

- **Pure-Lean kernel ART v1 verifier ([`ArtCore.lean`](ArtCore.lean), [`ArtCoreB.lean`](ArtCoreB.lean), [`ArtSound.lean`](ArtSound.lean), [`ArtSoundB.lean`](ArtSoundB.lean)):**
  Noncomputable structural-recursor checkers (`checkArt` sorted-list and `checkArtB` geobucket-trie)
  run inside Lean 4's kernel via `decide +kernel` over raw little-endian `Nat`-encoded AIGER and ART
  streams (`spec ∈ {0, 1}`).
- **Standalone `45`-function C0 ART v1.5 checker ([`Src/Module.lean`](Src/Module.lean)):** Flat
  acyclic C0 checker across `4` modules (`1,730` fn-body C0 LOC; `0` externs, `0` exits, `0`
  `PatchModule` layers; `776 B` `ArCtx` header in [`Src/Header.lean`](Src/Header.lean)), exposing
  `arisca_check_bytes(aig_ptr, aig_len, art_ptr, art_len, work_ptr, work_len) -> {0, 20}` for
  `spec ∈ {0, 1, 2}`. Verified to closed dual-arch Kraken assembly, closed host-free `byteSem`
  machine bytes, and `FastInterp` `Pack64VM` (`46`-fn `ariscaFiMod`). *(Docstrings in
  `Src/Module.lean` & `AriscaSrcTest.lean` still say `44`; `#guard ariscaModule.fns.length == 45`
  enforces `45`.)*
- **Self-certifying Wasm-sandboxed C++20 solver + verified C0 checker ([`WasmGuestFull/`](WasmGuestFull/), [`WasmFull/`](WasmFull/), [`AriscaWasmShipped.lean`](../Native/AriscaWasmShipped.lean)):**
  Pairs a freestanding 0-WASI C++20 cert-generator (`12` solver + `2` shim files, `11,067` C++20 LOC,
  compiled by [`build_wasm.py`](WasmGuestFull/build_wasm.py) to `arisca_certgen_cpp.wasm` with `0`
  WASI imports/tables/`call_indirect`/floats/SIMD/cyclic SCCs, materialized as `310`-fn
  [`GuestWm.guestWm`](Build/GuestWm.lean)) with a TOCTOU-free `47`-fn C0 host wrapper
  ([`WasmFull/Module.lean`](WasmFull/Module.lean): `45` C0 checker + `arisca_full_solve_and_check_aig`
  + `arisca_full_solve_and_check_bytes`). The host copies the AIG into `wasm_mem[0x110000..)`, calls
  `arisca_wasm_solve_aig`, enforces `art_w[2] == spec`, and checks the guest's ART trace against the
  untouched host AIG. Links into standalone Wasm-ARiSCA (`47` host + `310` guest), closed `425`-fn
  QBE-IR `shippedAriscaWasmUnit` (`310` guest + `115` Bitblast/ARiSCA host),
  [`Bitblast + ARiSCA`](../../../../bv_decide_qbe/README.md) (`114` host fns), and `CecHybridGuest`
  (`584` host + `310` guest).

---

## All Ways to Use It

| Mode | Entrypoint / Script | Target / Runtime | Formal Guarantee |
| :--- | :--- | :--- | :--- |
| **1. Standalone C0 checker (`byteSem` / `runExec` & 8-suite bench)** | [`Native/AriscaCheck.lean`](../Native/AriscaCheck.lean), [`Amd64`](../../Amd64/Examples/NativeAriscaCheck.lean) / [`Arm64`](../../Arm64/Examples/NativeAriscaCheck.lean) `ariscaReal`, [`stage_c0_8suite_static.py`](../../../../scripts/perf/stage_c0_8suite_static.py) | Linux x86-64 / AArch64 (`byteSem` `CodeImage` or `optInline` `.s` bench) | Closed host-free `byteSem` `Realization` (`≤ std3`, `0` `hbuild`) over Intel XED / Arm XML; `stage_c0_8suite_static.py` benchmarks live `optInline` `.s` |
| **2. Standalone C0 checker (`FastInterp` `Pack64VM`)** | `fastinterp_bench arisca` ([`BenchMain.lean`](../../FastInterp/BenchMain.lean)), [`stage_fi_8suite_static.py`](../../../../scripts/perf/stage_fi_8suite_static.py) | Pure-Lean `Pack64VM` (`46`-fn `arisca.p64`) | Fuel-free QBE-IR + VM soundness (`≤ std3`, `rc ∈ {0, 20}`), zero C/CPU-ISA assumptions on the checker binary |
| **3. Wasm-sandboxed solver + C0 checker (`.so`, `VibeBV`, `bv_decide_qbe`, `CecHybrid`)** | [`build_wasm.py`](WasmGuestFull/build_wasm.py), [`run_arisca_full.sh`](../../../../test/binary_layout/run_arisca_full.sh), [`vibebv.py`](../../../../tools/vibebv/vibebv.py) `--mode arisca`, `bv_decide_qbe (arisca := true)` | Linux x86-64 / AArch64 (`libarisca_wasm_full.so`, `libarisca_qbe.so`, `libvibebv_qbe.so`) | Closed `47 + 310`-fn Assembly (`AriscaWasm`) & `584 + 310`-fn `CecHybridGuest` (`wm.auxBytes = 0`); guest-parametric `114`-fn `baCert`; closed `425`-fn QBE-IR/`.interp` `shippedAriscaWasmUnit` |
| **4. Pure-Lean kernel ART v1 verifier** | `checkArt` / `checkArtB` via `decide +kernel` ([`Core/AriscaWitnesses.lean`](../../../Claims/Core/AriscaWitnesses.lean), [`AriscaTest.lean`](../../../../LeanQbeTest/T/AriscaTest.lean)) | Lean 4 kernel (zero C / ISA / compiler trust) | `checkArt_sound` / `checkArtB_sound` (`≤ std3`, `0` `sorry`) directly in Lean's kernel |
| **5. Experimental `arisca_wasm_decide` tactics** | [`AriscaRunExec.lean`](../../../../bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean) (and legacy [`WasmAriscaPilotTactic.lean`](../../../../LeanQbeTest/T/WasmAriscaPilotTactic.lean)), [`run_wasm_tactic_bench.py`](../../../../bench/arisca/run_wasm_tactic_bench.py) | `runExec` on `425`-fn `shippedAriscaWasmUnit` (or legacy `libarisca_wasm_full.so` helper) | **Experimental:** legacy pilot mints `_leanqbe.arisca_wasm.ax_*`; `AriscaRunExec` uses `runExec` (`.auto` = x86-64 `@[native_realization]` `shippedAriscaRealX64` `_native_obs` or pure verified `interpFlatCallBA` fallback, `.interpOnly` = verified `interpFlatCallBA` `_interp_obs`, `.kernelOnly` = `Cec.verifyBvpFraig` `≤ 256` gates `≤ std3`) |
| **6. In-Lean `Claims/` audit & `.interp` tests** | [`scripts/build_bounded.sh`](../../../../scripts/build_bounded.sh), `audit_axioms`, [`NativeAriscaWasmShippedTest.lean`](../../../../LeanQbeTest/T/NativeAriscaWasmShippedTest.lean) | Lean 4 kernel (`Claims.{Core,X64,Arm64}.*`) | Kernel-checked `Claims/` theorems (`≤ std3`, `0` `sorry`, inline `#guard_msgs`) |

### 1 & 2. Standalone C0 Checker (Native `byteSem`, 8-Suite Bench, & `FastInterp`)

[`Native/AriscaCheck.lean`](../Native/AriscaCheck.lean) packages the `45`-fn C0 checker as
`ariscaUnit` (`QbeUnit`), `@[interp_realization]` `ariscaInterpReal`, and `ariscaProc` (`NativeProc`);
[`Amd64/Examples/NativeAriscaCheck.lean`](../../Amd64/Examples/NativeAriscaCheck.lean) and
[`Arm64/Examples/NativeAriscaCheck.lean`](../../Arm64/Examples/NativeAriscaCheck.lean) register
closed `byteSem` `@[native_realization]` images (`ariscaReal`) for `runExec` (shared loader/fallback
CI lives in [`scripts/native_ci.sh`](../../../../scripts/native_ci.sh)):

```bash
# Stage zero-dependency static clang -O3 vs LeanQbe benchmark bundle for Arisca (arisca_u16)
python3 -B scripts/perf/stage_c0_8suite_static.py --arch x86_64 --suites Arisca --out-dir /tmp/c0_arisca
/tmp/c0_arisca/bin/c0_suite_runner --manifest /tmp/c0_arisca/workloads.tsv --out /tmp/c0_arisca/res.jsonl --rounds 5

# Run verified Pack64VM bytecode interpreter directly (built-in 2x2 mul without --aig/--art)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- fastinterp_bench
.lake/build/bin/fastinterp_bench arisca --aig circuit.aig --art proof.art --work-bytes 4194304

# Or stage a static 3-lane bundle (clang -O3, LeanQbe native, Pack64VM arisca.p64; x86_64 or aarch64)
python3 -B scripts/perf/stage_fi_8suite_static.py --arch x86_64 --suites Arisca --out-dir /tmp/fi_arisca
```

### 3. Self-Certifying Wasm-Sandboxed Solver + C0 Checker

[`WasmGuestFull/build_wasm.py`](WasmGuestFull/build_wasm.py) builds `arisca_certgen_cpp.wasm` on
demand outside git (default `$XDG_CACHE_HOME/leanqbe/arisca_wasm_full`), and
[`test/binary_layout/run_arisca_full.sh`](../../../../test/binary_layout/run_arisca_full.sh) emits,
links (`TEXTREL=0`, `noexecstack`, zero internal PLT calls), and audits live x86-64 and AArch64
`libarisca_wasm_full.so` libraries via `binary_layout_{x64,arm64}!`:

```bash
# Reproducibly build & verify 0-WASI arisca_certgen_cpp.wasm (+ freestanding STL ASan/UBSan test)
python3 -B LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py --verify-deterministic
python3 -B LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py --asan

# Dual-arch live .so build + binary_layout_{x64,arm64}! audit (310-fn GuestEmit + static oracles;
# pass ARISCA_USE_WASM=1 to re-lower dynamically from arisca_certgen_cpp.wasm)
bash test/binary_layout/run_arisca_full.sh

# Prove a 64-bit multiplier commutativity miter via VibeBV (Bitblast + WasmFull ARiSCA)
python3 -B tools/vibebv/vibebv.py - --mode arisca --stats <<'SMT'
(set-logic QF_BV)
(declare-const x (_ BitVec 64)) (declare-const y (_ BitVec 64))
(assert (not (= (bvmul x y) (bvmul y x)))) (check-sat)
SMT

# Audit bv_decide_qbe's libarisca_qbe.so & run closed 425-fn QBE-IR .interp smoke tests
bash bv_decide_qbe/scripts/so_layout_audit.sh --arisca
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- LeanQbeTest.T.NativeAriscaWasmShippedTest
```
Downstream consumers also include `bv_decide_qbe (arisca := true)` ([`bv_decide_qbe/README.md`](../../../../bv_decide_qbe/README.md)) and `CecHybridGuest`.

### 4 & 5. Pure-Lean Kernel Checker & Experimental `arisca_wasm_decide` Tactic

The pure-Lean kernel checker (`checkArt` / `checkArtB`) proves small multipliers directly via
`decide +kernel` ([`AriscaTest.lean`](../../../../LeanQbeTest/T/AriscaTest.lean)). For `BitVec w`
(`1 ≤ w ≤ 128`) and `UInt8..64`/`Int8..64` equalities, two experimental `arisca_wasm_decide`
entrypoints exist:
- **Legacy pilot ([`WasmAriscaPilotTactic.lean`](../../../../LeanQbeTest/T/WasmAriscaPilotTactic.lean)):**
  reflects `lhs = rhs` as a `let`-DAG, bitblasts to binary AIGER, queries a cached
  `arisca_full_helper_v1 --serve` + `libarisca_wasm_full.so` subprocess, and mints a per-goal
  `_leanqbe.arisca_wasm.ax_*` axiom.
- **`runExec`-backed ([`AriscaRunExec.lean`](../../../../bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean)):**
  activates `runExec`-backed `arisca_wasm_decide` and `bv_decide_qbe (arisca := true)` over `425`-fn
  `shippedAriscaWasmUnit` (see TCB below for `.interpOnly` / `.kernelOnly` / `.auto` distinctions).

```lean
import LeanQbeTest.T.WasmAriscaPilotTacticCore
meta import LeanQbeTest.T.WasmAriscaPilotTactic
theorem bv4_mul_comm (a b : BitVec 4) : a * b = b * a := by arisca_wasm_decide  -- experimental
```

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbeTest.T.AriscaTest LeanQbeTest.T.WasmAriscaPilotTacticTest
python3 -B bench/arisca/run_wasm_tactic_bench.py --widths 2,4,8,16,32,64 --timeout-sec 12
```

### 6. In-Lean `Claims/` Verification

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbe.Claims.Core.Arisca LeanQbe.Claims.Core.AriscaWitnesses LeanQbe.Claims.Core.WasmSfi \
  LeanQbe.Claims.X64.Arisca LeanQbe.Claims.X64.AriscaWasm LeanQbe.Claims.X64.ByteSem \
  LeanQbe.Claims.X64.WasmSfi LeanQbe.Claims.X64.WasmSfiBulk \
  LeanQbe.Claims.X64.BitblastArisca LeanQbe.Claims.X64.CecHybridGuest \
  LeanQbe.Claims.Arm64.Arisca LeanQbe.Claims.Arm64.AriscaWasm LeanQbe.Claims.Arm64.ByteSem \
  LeanQbe.Claims.Arm64.WasmSfi LeanQbe.Claims.Arm64.WasmSfiBulk \
  LeanQbe.Claims.Arm64.BitblastArisca LeanQbe.Claims.Arm64.CecHybridGuest
```

---

## Proven Guarantees by Usage Mode

Every Lean theorem in `LeanQbe/Claims/`, `FastInterp/`, and `Native/` below is kernel-checked with
only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`; `0` `sorry`, `0`
custom axioms).

| Mode / Artifact | Level | Stack Bound (`x64 / arm64`) | Headline Theorems & `Claims/` Entrypoints | What Is Proved |
| :--- | :---: | :---: | :--- | :--- |
| **Pure-Lean ART v1 (`checkArt` / `checkArtB`)** | **Kernel** (arch-free) | — | [`Core/Arisca`](../../../Claims/Core/Arisca.lean) (`parseAig_def`, `ariscaCircuitProp_def`, `checkArt_sound`), [`Core/AriscaWitnesses`](../../../Claims/Core/AriscaWitnesses.lean) (`u_array_4_mul`, `s_booth_8_flip_mul`, `u_array_4_drop_rejected`), [`ArtSoundB`](ArtSoundB.lean) (`checkArtB_sound`) | `checkArt = true → ∃ g, parseAig = some g` satisfying unsigned/signed multiplication in `ℤ / 2^|O|`; in-kernel `decide +kernel` `4×4` array, `8×8` signed Booth (`25` `FLIP`s), and dropped-op rejection witnesses |
| **Standalone `45`-fn C0 checker (Assembly)** | **Assembly** (closed, `∀ Host`) | `704 B` / `672 B` | [`X64/Arisca`](../../../Claims/X64/Arisca.lean), [`Arm64/Arisca`](../../../Claims/Arm64/Arisca.lean) (`arisca{X64,Arm64}_entry_bound`, `module_fnspec`, `check_bytes_{x64,arm64}_{correct,sound,unsigned_mul,signed_mul}`, `{x64,arm64}_nonvacuous`, `{x64,arm64}_accept_mul2_nonvacuous`) | Total termination, callee-saved & heap framing, `ret = 20 → ariscaCircuitProp (wordAt artBytes 2) g`, cert-opaque unsigned/signed multiplier corollaries with `outs_wf` & dimension bounds, plus concrete accept (`2×2` mul) & reject (`[0,0,0,0]`) witnesses |
| **Standalone `45`-fn C0 checker (`byteSem`)** | **Assembly** (closed, host-free `stepB`) | `704 B` / `672 B` (`≤ 2,048 B`) | [`X64/ByteSem`](../../../Claims/X64/ByteSem.lean), [`Arm64/ByteSem`](../../../Claims/Arm64/ByteSem.lean) (`arisca{X64,Arm64}_byteSem_{spec,returns_accept_mul2,returns_reject,consistent}`, `ariscaProc_{x64,arm64}_returns_{accept_mul2,reject}`) | Fetched machine-byte soundness grounded in `296` Intel XED blocks / `173` Arm `ISA_A64_xml` rows (`19` groups, `0` `hbuild`, `abiClean`), `rc ∈ {0, 20}`, operational `ByteSteps` accept (`20#64`) & reject (`0#64`) `Returns` witnesses, and non-vacuity |
| **`FastInterp` (`Pack64VM`)** | **QBE** + VM soundness | Heap-allocated VM frames | [`SolverInstances`](../FastInterp/SolverInstances.lean) (`ariscaFi_verified6`, `ariscaFi_runFastInterp{,Packed}Rc_sound`, `ariscaFi_runFastInterp{,Packed}Rc_eq_detOutcome`; guest-parametric `bvAriscaFi_*`, `cecHybFi_*`) | Fuel-free `Pack64VM` soundness (`rc ∈ {0, 20}`, `20 → ariscaCircuitProp`, conditional on runtime `compile = .ok P` and `hFit < USize.size`) and `detOutcome` agreement for `46`-fn `ariscaFiMod`; `Bitblast+ARiSCA` and `CecHybrid` `FastInterp` theorems remain parametric in `pkg : AriscaWasmGuestPkg` |
| **Universal Wasm SFI & sample/bulk certs** | **QBE** (universal) + **Assembly** (closed) | `≤ 2,048 B` / `≤ 2,048 B` | [`Core/WasmSfi`](../../../Claims/Core/WasmSfi.lean) (`wasm_preserves_host_mem{,_state}`, `lowerModule_{state_,}moduleOk`, `decode{,Normalize}AndLowerWasm{_state,}_semScc`), [`X64/WasmSfi`](../../../Claims/X64/WasmSfi.lean), [`Arm64/WasmSfi`](../../../Claims/Arm64/WasmSfi.lean), [`X64/WasmSfiBulk`](../../../Claims/X64/WasmSfiBulk.lean), [`Arm64/WasmSfiBulk`](../../../Claims/Arm64/WasmSfiBulk.lean) | Every validated freestanding `.wasm` module preserves disjoint host memory `R` and auxiliary state (`status ∈ {0, 1, 2}`, `remFuel ≤ fuel`, `memLen ≤ memLen'`); closed dual-arch `3`-chunk sample & `4`-chunk bulk-memory (`memory.size`/`grow`/`fill`/`copy` + `u32` wraparound OOB) certs |
| **Wasm-ARiSCA (`47` host + `310` C++20 guest)** | **Assembly** (closed `WasmGuest` + parametric host, `∀ Host`) | Host `≤ 32,768 B`; guest `6,352 B` / `5,440 B` (`≤ 30,720 B`) | [`X64/AriscaWasm`](../../../Claims/X64/AriscaWasm.lean), [`Arm64/AriscaWasm`](../../../Claims/Arm64/AriscaWasm.lean) (`arisca{X64,Arm64}WasmFull_{bounds_len,bytes_bound_le,linked_certScc_fnSpec,bytes_eventually}`, `arisca{X64,Arm64}WasmGuest_{stack_bound,linked_fnSpec,bytes_eventually}`) | Host wrapper links any acyclic `.wasm` guest (`wm.auxBytes = 0`, `≤ 30,720 B`) preserving `WasmMemInv` and `ret = 20 → spec ≤ 2 ∧ ariscaCircuitProp`; `WasmGuest` discharges all guest hypotheses for materialized `310`-fn `guestWm` |
| **Closed `425`-fn `shippedAriscaWasmUnit`** | **QBE** + `.interp` (closed, `0` externs; no Assembly/`byteSem` cert yet) | — | [`AriscaWasmShipped`](../Native/AriscaWasmShipped.lean) (`shippedAriscaWasmGuestPkg`, `shippedAriscaWasmUnit`, `shippedAriscaWasmUnit_fns_length`, `shippedAriscaWasm_callSpec`, `shippedAriscaInterpReal`, `shippedAriscaWasm_tier0_interp{,BA}_returns`, `shippedAriscaWasm_decodeNormalizeWasm`) | Closes all `13` `AriscaWasmGuestPkg` obligations + kernel-proved `.wasm → guestWm` (`coreNormCfg`) for `225,273 B` `guestWmWasmBytes` (`310` guest + `115` host = `425` fns, `0` externs/exits) and proves Tier-0 `.interp` → `Std.Tactic.BVDecide.BVLogicalExpr.Unsat` |
| **Downstream `Bitblast+ARiSCA` (`baCert`) & `CecHybridGuest`** | **Assembly** (`baCert` parametric; `CecHybridGuest` closed) | `baCert`: `30,992 B` (`≤ 32,768 B`); `CecHybrid`: `31,120 B` host + `6,352 B` / `5,440 B` guest | [`X64/BitblastArisca`](../../../Claims/X64/BitblastArisca.lean), [`Arm64/BitblastArisca`](../../../Claims/Arm64/BitblastArisca.lean) (`ba_*_{emit_eq,linked_certScc_fnSpec,unsat_eventually,terminates_nv}`), [`X64/CecHybridGuest`](../../../Claims/X64/CecHybridGuest.lean), [`Arm64/CecHybridGuest`](../../../Claims/Arm64/CecHybridGuest.lean) (`cecHyb_*_guest_{bound_eq,linked_fnSpec,sound_of_host,accept_sound,cex_sound}`) | `baCert` (`114` host fns, `0` `ModuleOk` hyps): `20 → BVLogicalExpr.Unsat` for any validated acyclic guest (`wm.auxBytes = 0`); `CecHybridGuest` (`584` host + closed `310` guest): `20 → MiterEquiv`, `10 → MiterNonEquiv` with `0` guest hypotheses |
| **Experimental `arisca_wasm_decide` & `bv_decide_qbe (arisca := true)`** | **Experimental** (mixed) | Host stack | [`AriscaRunExec`](../../../../bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean), [`WasmAriscaPilotTacticCore`](../../../../LeanQbeTest/T/WasmAriscaPilotTacticCore.lean) (`arisca_wasm_sound_core`), [`WasmAriscaBVFfi`](../../../../LeanQbeTest/T/WasmAriscaBVFfi.lean) | Default `import BvDecideQbe` mints `_leanqbe.bv_solve.ax` and legacy pilot mints `_leanqbe.arisca_wasm.ax_*`; importing `AriscaRunExec` routes through `runExec` (see TCB below) |

### Trusted Computing Base & Explicit Non-Claims

- **Soundness only — no completeness or speed guarantee:** Returning `0` (`REJECT`/`UNKNOWN`) is
  always permitted. `ariscaCircuitProp` checks equality mod `2^|O|` (`spec ∈ {0, 1}`) or `2^(|O|/2)`
  (`spec = 2`), where odd `g.I` truncates `g.I / 2` unless width bounds are fixed (as in `check_bytes_*_{unsigned,signed}_mul`).
- **`.wasm` binary-to-Lean AST provenance:** For the canonical `225,273`-byte `.wasm` binary
  (`guestWmWasmBytes`), [`GuestWmWasm.lean`](Build/GuestWmWasm.lean) and
  [`AriscaWasmShipped.lean`](../Native/AriscaWasmShipped.lean) kernel-prove (`≤ std3`) both core
  (`decodeWasmBytes`) and normalizing (`decodeNormalizeWasm coreNormCfg`) decoding to `GuestWm.guestWm`
  (`310` fns). Compiling C++20 sources into that `.wasm` via [`build_wasm.py`](WasmGuestFull/build_wasm.py)
  remains outside Lean's kernel, and Assembly `Claims/*/AriscaWasm` / `CecHybridGuest` certs state
  soundness starting from `guestWm` (`wm.auxBytes = 0`) rather than chaining the `guestWmWasmBytes`
  theorem in `Claims/` (whereas `AriscaWasmShipped` closes the full `.wasm → QBE-IR` chain).
- **Wasm SFI proves memory isolation, not Wasm spec conformance:** SFI ensures guest memory ops and
  traps cannot touch host memory outside `wasm_mem` (conformance is differentially tested against V8
  in [`run_wast_diff.py`](../../../../test/wasm_spec/run_wast_diff.py)). Because the verified C0
  checker re-checks every guest ART trace against the untouched host AIG, solver bugs cannot cause
  unsound accepts — only rejection or `UNKNOWN`.
- **Fetched machine bytes (`stepB`) vs. Kraken directives (`step1`):** Only the standalone `45`-fn
  C0 checker is realized to fetched `byteSem` bytes (`Claims/{X64,Arm64}/ByteSem.lean`,
  relocation-free `CodeImage` with an inline readable literal pool on Arm64). `AriscaWasm`,
  `WasmSfi*`, `BitblastArisca`, and `CecHybridGuest` stop at Kraken `step1` directives (requiring
  `wm.auxBytes = 0` on host-guest certs), `shippedAriscaWasmUnit` (`425` fns) stops at QBE-IR /
  `.interp`, and `BitblastArisca` stays guest-parametric (`10` undischarged guest hypotheses in
  [`bitblast_arisca_cert.json`](../../../../docs/claims.d/bitblast_arisca_cert.json)) at the Assembly level.
- **Experimental tactic axioms & `AriscaRunExec` trust boundaries:** Under default `import BvDecideQbe`,
  `bv_decide_qbe (arisca := true)` dispatches through `AriscaFFI` (`libarisca_qbe.so`) and mints
  `_leanqbe.bv_solve.ax` (`_leanqbe.arisca_check.ax` in `checkBvpAriscaCertWithStats`), while legacy
  `WasmAriscaPilotTactic` (`arisca_wasm_decide`) mints `_leanqbe.arisca_wasm.ax_*` (invoking host
  `python3`/`cc` on cold `.so` cache miss). Importing
  [`BvDecideQbe.AriscaRunExec`](../../../../bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean) activates
  `runExec`-backed `arisca_wasm_decide` and `bv_decide_qbe (arisca := true)` over `425`-fn
  `shippedAriscaWasmUnit`: `.auto` on x86-64 runs the closed `byteSem` `@[native_realization]`
  [`shippedAriscaRealX64`](../../Amd64/Examples/NativeAriscaWasm.lean) natively (`≤ std3` +
  `_native_obs`, zero `AriscaFFI`/hook TCB) and falls back to pure verified `interpFlatCallBA`
  on hosts without a `@[native_realization]`; `.interpOnly` runs pure verified `interpFlatCallBA`
  (`_interp_obs`); `.kernelOnly` certifies miters `≤ 256` AIG gates via `Cec.verifyBvpFraig`
  (`≤ std3`, `0` extra axioms).
- **Shared TCB:** `parseAig` (`aig M I 0 O A\n`, `L = 0`), `BVProg.parse` / `smt2_to_bvp1.py` /
  `SPEC_MITER` wire decoding, C0-to-IR elaboration, `Kraken.{X64,AArch64}` models, `XedSpec`/`ArmXmlSpec`,
  Lean's kernel, OS `mmap`/`mprotect`/W^X/loader, and (for `FastInterp` CLI/bundles) Lean's runtime + `fi_pack64_rt.c`.

---

## Relevant Performance Metrics

Performance is empirical only (not formally proved). Full raw tables and commit pins live in
[`docs/details_and_claims.md`](../../../../docs/details_and_claims.md),
[`docs/benchmark_provenance.md`](../../../../docs/benchmark_provenance.md),
[`compiler_8suite_dual_arch_census.md`](../../../../docs/reports/compiler_8suite_dual_arch_census.md),
[`fastinterp_arm64_readiness.md`](../../../../docs/reports/fastinterp_arm64_readiness.md), and
[`vibebv_cli_overview.md`](../../../../docs/reports/vibebv_cli_overview.md).

### 1. `619`-Circuit `64×64` Multiplier Benchmark (`@ 10,000 s`, AMD EPYC Zen 5)

End-to-end runs on `310` unsigned + `309` signed `64×64` multipliers (array, Booth, Wallace, Dadda,
`bp16-*`; `128 GiB` `RLIMIT_AS` for upstream Rust vs. `< 4 GiB` `.checked` Wasm32 linear memory +
`8 GiB` C0 scratch; higher `upstream / LeanQbe` ratios are faster):

| Configuration (`@ 10,000 s`, AMD EPYC Zen 5) | Solved (`U / S`) | `PAR-2` | `bp16-*` | C0 Checked (`rc = 20`) | vs. Paper-Exact Wall (`W-GM / W-AM`) | vs. Paper-Exact CPU (`W-GM / W-AM`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Upstream Rust HEAD (`9`T, `128 GiB`) | `576/619` (`288 / 288`) | `1,419.67 s` | `0/36` | `0` | — | — |
| Upstream Rust paper-exact (`7`T `-e adder`, `128 GiB`) | `583/619` (`292 / 291`) | `1,206.53 s` | `1/36` | `0` | `1.000× / 1.000×` | `1.000× / 1.000×` |
| **LeanQbe Wasm32-SFI + C0** (`1`T, `< 4 GiB` `.checked`) | **`604/619`** (`303 / 301`) | **`543.36 s`** | `24/36` | **`604/604`** | **`6.820× / 0.727×`** (`n = 580`) | **`37.640× / 3.689×`** |
| **LeanQbe Native C++20 + C0** (`1`T) | **`605/619`** (`304 / 301`) | **`498.91 s`** | `24/36` | **`605/605`** | **`9.184× / 0.909×`** (`n = 581`) | **`50.301× / 4.640×`** |

Same-host Wasm32 overhead vs. Native C++20 is **`1.357× W-GM / 1.360× W-AM`** (`n = 604`). In Native
mode, one circuit (`signed/genmul/sp-dt-csf`) was rejected by the verified C0 checker (`rc = 0`) and
counted as unsolved.

### 2. Standalone C0 Checker (`arisca_u16`): Dual-Arch `.text` & `FastInterp` Ratios

- **Dual-arch static `.text` census (`6f898710a`, `46` matched fns = `45` C0 + `arisca_check_fi`):**
  **x86-64:** LeanQbe `34,697 B` (`7,847` active insns) vs. `clang -O3` `32,676 B` (`8,014` insns)
  = **`1.062×` `.text` / `0.979×` insns** (`45/46` fns beat `clang` at `0.835×`; `ar_do_gate` alone
  adds `+6,848 B`). **AArch64:** LeanQbe `29,288 B` (`7,052` active insns) vs. `clang -O3`
  `29,844 B` (`7,461` insns) = **`0.981×` `.text` / `0.945×` insns** (`45/46` fns at `0.843×`;
  `ar_do_gate` `+3,676 B`).
- **3-lane x86-64 `arisca_u16` (`u_array_16 × 20`, `37596ed12`, `arisca.p64` `46` fns / `6,921` insns
  / `56,256 B`, `6/6` `rc = 20` parity):** `LeanQbe / clang -O3 = 1.070×`, `FastInterp / clang -O3
  = 30.941×`, `FastInterp / LeanQbe = 28.928×` (`10,173,333` VM steps/iter; `456.7 ms` vs. `13.6 ms`
  `clang -O3` in [`fi_clang_dispatch_sweep.md`](../../../../docs/reports/fi_clang_dispatch_sweep.md)).

### 3. Tactic, CLI, & Hybrid CEC Algebraic Miter Results

- **Experimental `arisca_wasm_decide` (`80`-problem bitvector suite `@ 12 s`,
  [`run_wasm_tactic_bench.py`](../../../../bench/arisca/run_wasm_tactic_bench.py)):** `80/80` solved
  vs. `56/80` for `bv_decide` (`PAR-2 1.36 s` vs. `7.86 s`; `0.626× W-GM / 0.318× W-AM`, lower is
  faster).
- **`tools/vibebv/` `mul_arisca` slice (`7` SMT-LIB2 `QF_BV` cases, `8..64`-bit multipliers, x86-64,
  [`test_vibebv.py`](../../../../tools/vibebv/test_vibebv.py)):** `0.300 ms` avg encode, `742.062 ms`
  avg solve, `2,204.359 ms` max solve (`100%` verdict parity across `16..64`-bit ARiSCA miters and
  Kissat SAT fallbacks).
- **Hybrid multiplier CEC (`CecHybridGuest`):** `240/240` MAC fusion and `98/184` on the Yosys/ABC
  multiplier-CEC suite (`12/12` bug-mutant detection, `0` false accepts).

---

## Layout & Further Reading

| Path | Contents |
| :--- | :--- |
| [`ArtCore.lean`](ArtCore.lean), [`ArtCoreB.lean`](ArtCoreB.lean), [`ArtSound*.lean`](ArtSound.lean) | Pure-Lean kernel ART v1 checkers (`checkArt`, geobucket `checkArtB`) and soundness proofs (`6` files) |
| [`Src/`](Src/) | `45`-fn C0 ART v1.5 checker (`6` files): [`Header.lean`](Src/Header.lean) (`10` fns, `776 B` `ArCtx`), [`Parse.lean`](Src/Parse.lean) (`5` fns), [`Poly.lean`](Src/Poly.lean) (`16` fns), [`Driver.lean`](Src/Driver.lean) (`14` fns), `HeaderElab.lean`, [`Module.lean`](Src/Module.lean) |
| [`Spec/`](Spec/) (`60`) & [`Proofs/`](Proofs/) (`95`) | Semantic invariants ([`Spec/Sem.lean`](Spec/Sem.lean)), per-function separation-logic contracts/WP proofs, `FullNv` accept/reject witnesses, `BitblastBridge` |
| [`Build/`](Build/) (`149`) | Flat reifications, `CertCommon`, materialized `310`-fn [`GuestWm.lean`](Build/GuestWm.lean) (`S00..S44`), kernel-proved `.wasm` decode [`GuestWmWasm.lean`](Build/GuestWmWasm.lean) (`10` files), `GuestFlat`/`GuestEmit`, dual-arch static `Oracle/{Amd64,Arm64}/` hints |
| [`WasmFull/`](WasmFull/) (`7`) | TOCTOU-free `47`-fn C0 host wrapper ([`Module.lean`](WasmFull/Module.lean)), `Spec`/`Proof`/`ProofAig`, multi-chunk `Link.lean` + `GuestGroupKit.lean` |
| [`WasmGuestFull/`](WasmGuestFull/) (`27`) | Freestanding 0-WASI C++20 solver (`src/`: `12` files), freestanding STL & entry shim (`wasm_shim/`: `14` files), reproducible builder [`build_wasm.py`](WasmGuestFull/build_wasm.py) |

**Further reading:** [LeanQbe-README.md](../../../../LeanQbe-README.md) (repo overview & top-level
TCB) · [bv_decide_qbe/README.md](../../../../bv_decide_qbe/README.md) (`Bitblast + ARiSCA` &
`bv_decide_qbe`) · [Kissat/README.md](../Kissat/README.md) (`Kissat` & `Vibesat`) ·
[tools/vibebv/README.md](../../../../tools/vibebv/README.md) (`VibeBV` CLI) ·
[docs/details_and_claims.md](../../../../docs/details_and_claims.md) &
[docs/benchmark_provenance.md](../../../../docs/benchmark_provenance.md) ·
[docs/claims.d/](../../../../docs/claims.d/) (`arisca.json`, `bitblast_arisca_cert.json`,
`wasm_sfi.json`) · [wasm_sfi_arisca_status.md](../../../../docs/reports/wasm_sfi_arisca_status.md).
