# Algebraic Multiplier & Datapath Verification (`ARiSCA`)

ARiSCA checks combinational multipliers and bitvector miters by backward-rewriting a specification
polynomial to `0` over `ℤ / 2^w`, in the AMulet / SCA line of work. Proofs are ART (Algebraic
Reduction Trace) streams (`AR_ART_MAGIC = 0x31545241`, [`Src/Header.lean`](Src/Header.lean)) for
three specs: unsigned multiplier (`spec = 0`), signed multiplier (`spec = 1`), and `w`-bit miter
(`spec = 2`, `SPEC_MITER`, `O = 2w`, `1 ≤ w ≤ 128`; [`Spec/Sem.lean`](Spec/Sem.lean)).

LeanQbe contains three ARiSCA checkers:

- **Pure-Lean kernel checkers.** `checkArt` ([`ArtCore.lean`](ArtCore.lean)) and the geobucket
  variant `checkArtB` ([`ArtCoreB.lean`](ArtCoreB.lean)) run in the kernel via `decide +kernel`
  over `Nat`-encoded AIGER and ART bytes. Soundness: `checkArt_sound`
  ([`ArtSound.lean`](ArtSound.lean)) and `checkArtB_sound` ([`ArtSoundB.lean`](ArtSoundB.lean)).
- **`45`-function C0 checker.** [`Src/`](Src/) defines `ariscaModule`
  (`#guard ariscaModule.fns.length == 45` in [`Src/Module.lean`](Src/Module.lean); acyclic, `0`
  externs, `0` exits; the file's docstring still says `44`). The entry point is
  `arisca_check_bytes(aig_ptr, aig_len, art_ptr, art_len, work_ptr, work_len)`, which returns `20`
  (accept) or `0`; the context struct `ArCtx` is `776` B. This checker is verified down to closed
  dual-arch Kraken Assembly, host-free `byteSem` machine code, and `FastInterp` `Pack64VM`
  (`46`-function `ariscaFiMod`,
  [`FastInterp/AriscaFi.lean`](../FastInterp/AriscaFi.lean)).
- **Wasm-sandboxed C++20 solver + verified C0 host.** [`WasmGuestFull/`](WasmGuestFull/) holds a
  freestanding no-WASI C++20 certificate generator (`src/`: `12` files; `wasm_shim/`: `14` files).
  [`build_wasm.py`](WasmGuestFull/build_wasm.py) compiles it to `.wasm`; the result is
  materialized as the `310`-function [`GuestWm.guestWm`](Build/GuestWm.lean). The `47`-function
  host [`WasmFull/Module.lean`](WasmFull/Module.lean) copies the AIG into guest memory at
  `0x110000`, calls `arisca_wasm_solve_aig`, rejects a trace whose header spec differs
  (`art_w[2] != spec`), and re-checks the guest's ART trace against the untouched host AIG with
  the C0 checker. The same guest is reused by the closed `425`-function `shippedAriscaWasmUnit`
  (`310` guest + `115` host, [`AriscaWasmShipped.lean`](../Native/AriscaWasmShipped.lean)), by
  `Bitblast + ARiSCA` (`114`-function `baHostMod`, see
  [bv_decide_qbe/README.md](../../../../bv_decide_qbe/README.md)), and by `CecHybridGuest`
  (see [Cec/README.md](../Cec/README.md)).

## Usage

### Standalone C0 checker: native `byteSem`, benchmarks, `FastInterp`

[`Native/AriscaCheck.lean`](../Native/AriscaCheck.lean) packages the checker as `ariscaUnit`
(`QbeUnit`), `ariscaInterpReal` (`@[interp_realization]`), and `ariscaProc` (`NativeProc`).
[`Amd64`](../../Amd64/Examples/NativeAriscaCheck.lean) and
[`Arm64`](../../Arm64/Examples/NativeAriscaCheck.lean) `NativeAriscaCheck.lean` register closed
`byteSem` `@[native_realization]` images (`ariscaReal`) used by `LeanQbe.Attest.runExec`.

```bash
# Static clang -O3 vs LeanQbe bundle (x86_64 | aarch64 | both)
python3 -B scripts/perf/stage_c0_8suite_static.py --arch x86_64 --suites Arisca --out-dir /tmp/c0_arisca
# 3-lane bundle including the verified Pack64VM interpreter
python3 -B scripts/perf/stage_fi_8suite_static.py --arch x86_64 --suites Arisca --out-dir /tmp/fi_arisca
# Direct Pack64VM run (built-in 2x2 multiplier if --aig/--art are omitted)
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- fastinterp_bench
.lake/build/bin/fastinterp_bench arisca --aig circuit.aig --art proof.art --work-bytes 4194304
```

### Wasm-sandboxed solver

```bash
# Build the .wasm outside git (default $XDG_CACHE_HOME/leanqbe/arisca_wasm_full)
python3 -B LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py --verify-deterministic
python3 -B LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py --asan
# Emit, link, and audit live x86-64 / AArch64 host+guest shared libraries (binary_layout_{x64,arm64}!);
# ARISCA_USE_WASM=1 re-lowers from a freshly built .wasm
bash test/binary_layout/run_arisca_full.sh
# VibeBV CLI with the ARiSCA engine
python3 -B tools/vibebv/vibebv.py problem.smt2 --mode arisca --stats
```

### Tactics: `arisca_wasm_decide` and `bv_decide_qbe (arisca := true)`

Both need `import BvDecideQbe.AriscaRunExec`
([`AriscaRunExec.lean`](../../../../bv_decide_qbe/BvDecideQbe/AriscaRunExec.lean)); without it,
`bv_decide_qbe (arisca := true)` throws an error on ARiSCA miters. There is no ARiSCA shared library
or FFI: [`AriscaFFI.lean`](../../../../bv_decide_qbe/BvDecideQbe/AriscaFFI.lean) is a thin facade
over `AriscaRunExec`. The tactic reflects a `1..128`-bit `BitVec` equality miter and dispatches by
execution policy:

- `.auto`: if the host registers a `@[native_realization]` for `shippedAriscaWasmUnit` (x86-64
  `shippedAriscaRealX64`), runs `shippedAriscaProc` natively through `probeExec` / `runExec`.
  Otherwise it has `Pack64VM` extract an untrusted ART certificate and checks it with `ariscaProc`
  (`45`-function `ariscaUnit`), falling back to verified `interpFlatCallBA` on the `425`-function
  unit.
- `.nativeOnly` / `.interpOnly`: native-only or `interpFlatCallBA`-only variants of the above.
- `.kernelOnly`: miters of at most `256` AIG gates are certified by `Cec.verifyBvpFraig` in the
  kernel (`≤ std3`, no observation axiom); larger ones are rejected.

Accepted runs close the goal through `unsat_of_arisca_wasm_packed` or
`unsat_of_arisca_check_packed` (`≤ std3` plus one `LeanQbeAttest` observation axiom), with no
per-goal conclusion axiom. The legacy pilot files
[`WasmAriscaPilotTactic.lean`](../../../../LeanQbeTest/T/WasmAriscaPilotTactic.lean) and
`WasmAriscaBVFfi.lean` are now empty retired placeholders.

### Kernel checker and `Claims/` audit

```bash
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- \
  LeanQbeTest.T.AriscaTest LeanQbeTest.T.NativeAriscaWasmShippedTest \
  LeanQbe.Claims.Core.Arisca LeanQbe.Claims.Core.AriscaWitnesses \
  LeanQbe.Claims.X64.Arisca LeanQbe.Claims.X64.ByteSem LeanQbe.Claims.X64.AriscaWasm \
  LeanQbe.Claims.Arm64.Arisca LeanQbe.Claims.Arm64.ByteSem LeanQbe.Claims.Arm64.AriscaWasm \
  LeanQbe.Claims.X64.BitblastArisca LeanQbe.Claims.Arm64.BitblastArisca
```

## Guarantees

All listed theorems are `≤ std3` (`propext`, `Classical.choice`, `Quot.sound`).

| Artifact | Level | Entry points | Statement |
| :--- | :--- | :--- | :--- |
| `checkArt` / `checkArtB` | Kernel | [`Core/Arisca`](../../../Claims/Core/Arisca.lean) (`parseAig_def`, `ariscaCircuitProp_def`, `checkArt_sound`), [`Core/AriscaWitnesses`](../../../Claims/Core/AriscaWitnesses.lean) (`u_array_4_mul`, `s_booth_8_flip_mul`, `u_array_4_drop_rejected`) | Accept implies the parsed AIG computes the (signed/unsigned) product mod `2^|O|`; concrete `decide +kernel` accept and mutant-reject witnesses |
| `45`-function C0 checker | Assembly, closed | [`X64/Arisca`](../../../Claims/X64/Arisca.lean) (`ariscaX64_entry_bound`, `check_bytes_x64_{correct,sound,unsigned_mul,signed_mul}`, `x64_accept_mul2_nonvacuous`), [`Arm64/Arisca`](../../../Claims/Arm64/Arisca.lean) (`check_bytes_arm64_*`) | Termination, ABI framing, `ret = 20 → ariscaCircuitProp`; entry stack `800` B (x64) / `720` B (arm64) |
| `45`-function C0 checker | `byteSem` machine code | [`X64/ByteSem`](../../../Claims/X64/ByteSem.lean) (`ariscaX64_byteSem_{spec,returns_accept_mul2,returns_reject,consistent}`), [`Arm64/ByteSem`](../../../Claims/Arm64/ByteSem.lean) (`ariscaArm64_byteSem_*`) | Host-free fetched-byte semantics, `rc ∈ {0, 20}`, operational accept/reject witnesses |
| `ariscaFiMod` | QBE + `Pack64VM` | [`FastInterp/SolverInstances.lean`](../FastInterp/SolverInstances.lean) (`ariscaFi_runFastInterpRc_sound`, `ariscaFi_runFastInterpPackedRc_sound`, `ariscaFi_runFastInterpRc_eq_detOutcome`) | Fuel-free VM soundness, conditional on `compile = .ok P` |
| Wasm ARiSCA (`47` host + `310` guest) | Assembly, closed guest | [`X64/AriscaWasm`](../../../Claims/X64/AriscaWasm.lean) (`ariscaX64WasmFull_linked_certScc_fnSpec`, `ariscaX64WasmGuest_{stack_bound,linked_fnSpec,bytes_eventually,wasmBytes_decode}`), [`Arm64/AriscaWasm`](../../../Claims/Arm64/AriscaWasm.lean) (`ariscaArm64*`) | Host preserves `WasmMemInv` and `ret = 20 → ariscaCircuitProp` for any acyclic guest (`wm.auxBytes = 0`); all guest hypotheses discharged for `guestWm`; guest stack `6352` B / `5440` B |
| `shippedAriscaWasmUnit` (`425` functions) | QBE + `.interp`; x86-64 `byteSem` | [`AriscaWasmShipped`](../Native/AriscaWasmShipped.lean) (`shippedAriscaWasmUnit_fns_length`, `shippedAriscaWasm_callSpec`, `shippedAriscaWasm_tier0_interp{,BA}_returns`, `shippedAriscaWasm_decodeNormalizeAndLowerWasm`), [`Amd64/Examples/NativeAriscaWasm`](../../Amd64/Examples/NativeAriscaWasm.lean) (`shippedAriscaRealX64`) | Closed unit (`0` externs) built from the kernel-decoded `225,273`-byte `.wasm`; x86-64 `byteSem` realization (no Arm64 realization) |
| `Bitblast + ARiSCA` (`baCert`) | Assembly, guest-parametric | [`X64/BitblastArisca`](../../../Claims/X64/BitblastArisca.lean), [`Arm64/BitblastArisca`](../../../Claims/Arm64/BitblastArisca.lean) (`ba_*_{emit_eq,linked_certScc_fnSpec,unsat_eventually}`) | `20 → BVLogicalExpr.Unsat` for any validated acyclic guest; host stack `≤ 32768` B |

### Trust base and non-claims

- **Soundness only.** Returning `0` is always allowed; there is no completeness or speed claim.
- **Width semantics.** `ariscaCircuitProp` checks equality mod `2^|O|` (`spec ∈ {0, 1}`) or mod
  `2^(|O|/2)` (`spec = 2`).
- **Wasm provenance.** The kernel proves that the `225,273`-byte `guestWmWasmBytes` decodes to
  `guestWm` ([`Build/GuestWmWasm.lean`](Build/GuestWmWasm.lean)). Compiling C++20 to that `.wasm`
  is outside the kernel. The Assembly `AriscaWasm` / `CecHybridGuest` soundness theorems are stated
  over `guestWm`, and the decode equation is exported next to them (`*_wasmBytes_decode`).
- **Sandboxing.** Wasm SFI proves memory isolation, not Wasm-spec conformance (tested against V8,
  see [Wasm/README.md](../../Wasm/README.md)). Because the host re-checks every trace, a solver bug
  can only cause rejection.
- **Directive vs. byte level.** Only the standalone C0 checker (`Claims/*/ByteSem.lean`) and the
  x86-64 `shippedAriscaWasmUnit` image have `byteSem` realizations. `AriscaWasm` and
  `BitblastArisca` stop at Kraken directives (`step1`).
- **Shared TCB.** `parseAig`, `BVProg.parse` and the miter wire decoding, C0-to-IR elaboration,
  Kraken ISA models, `XedSpec` / `ArmXmlSpec`, Lean's kernel, the OS loader, and for `runExec`
  `LeanQbeAttest`; `FastInterp` CLI runs also trust Lean's runtime and `fi_pack64_rt.c`.

## Performance

Empirical only.

**`619`-circuit `64×64` multiplier suite** (`310` unsigned + `309` signed, `10,000 s` timeout, AMD
EPYC Zen 5; from [`docs/details_and_claims.md`](../../../../docs/details_and_claims.md)):

| Configuration | Solved | `PAR-2` | C0-checked |
| :--- | :---: | :---: | :---: |
| Upstream Rust, paper-exact (`7` threads, `128 GiB`) | `583/619` | `1,206.53 s` | — |
| LeanQbe Wasm32-SFI + C0 (`1` thread, `< 4 GiB` linear memory) | `604/619` | `543.36 s` | `604/604` |
| LeanQbe native C++20 + C0 (`1` thread) | `605/619` | `498.91 s` | `605/605` |

Wasm32 vs. native same-host overhead is `1.357×` W-GM. In native mode one circuit
(`sp-dt-csf`) was rejected by the C0 checker and counted as unsolved.

**Standalone C0 checker** (`arisca_u16`):

- Static `.text` at `6f898710a`, `46` matched functions: LeanQbe / `clang -O3` = `1.062×` (x86-64)
  and `0.981×` (AArch64); `ar_do_gate` alone adds `+6,848 B` on x86-64
  ([`compiler_8suite_dual_arch_census.md`](../../../../docs/reports/compiler_8suite_dual_arch_census.md)).
- 3-lane x86-64 run at `37596ed12` (`u_array_16` ×20): LeanQbe / `clang -O3` = `1.070×`,
  `FastInterp` / `clang -O3` = `30.941×`
  ([`fastinterp_arm64_readiness.md`](../../../../docs/reports/fastinterp_arm64_readiness.md)).

**Other results:**

- VibeBV `mul_arisca` slice (`7` cases): `742.062 ms` average solve
  ([`vibebv_cli_overview.md`](../../../../docs/reports/vibebv_cli_overview.md)).
- Hybrid multiplier CEC: `240/240` MAC fusion and `98/184` on the Yosys/ABC multiplier-CEC suite
  ([`docs/details_and_claims.md`](../../../../docs/details_and_claims.md)).
- An earlier, now-retired `arisca_wasm_decide` pilot solved `80/80` on an `80`-problem suite vs.
  `56/80` for `bv_decide` ([`docs/details_and_claims.md`](../../../../docs/details_and_claims.md)).
  The harness [`run_wasm_tactic_bench.py`](../../../../bench/arisca/run_wasm_tactic_bench.py)
  still imports the retired pilot module, so this number has not been re-measured for
  `BvDecideQbe.AriscaRunExec`.

## Layout

| Path | Contents |
| :--- | :--- |
| [`ArtCore.lean`](ArtCore.lean), [`ArtCoreB.lean`](ArtCoreB.lean), [`ArtSound*.lean`](ArtSound.lean) | Pure-Lean ART checkers and soundness (`6` files) |
| [`Src/`](Src/) (`6`) | `45`-function C0 checker: `Header`, `HeaderElab`, `Parse`, `Poly`, `Driver`, `Module` |
| [`Spec/`](Spec/) (`60`), [`Proofs/`](Proofs/) (`95`) | Semantic invariants, per-function contracts and proofs, `BitblastBridge` |
| [`Build/`](Build/) (`149`) | Flat reifications, `310`-function `GuestWm` (`GuestWmS00..S44`), `.wasm` decode provenance (`GuestWmWasm*`, `10` files), `GuestFlat` / `GuestEmit`, static oracles `Oracle/{Amd64,Arm64}/` (`WasmGuestS00..S25` oracle tables migrated onto shared [`OracleDecoder`](../../OracleDecoder.lean) in `784cffa9b`, `-7,228` net LOC) |
| [`WasmFull/`](WasmFull/) (`7`) | `47`-function C0 host, specs, proofs, multi-chunk linking |
| [`WasmGuestFull/`](WasmGuestFull/) (`27`) | C++20 solver (`src/`), freestanding shim (`wasm_shim/`), `build_wasm.py` |

## Further reading

[LeanQbe-README.md](../../../../LeanQbe-README.md) ·
[bv_decide_qbe/README.md](../../../../bv_decide_qbe/README.md) ·
[Wasm/README.md](../../Wasm/README.md) · [Cec/README.md](../Cec/README.md) ·
[Kissat/README.md](../Kissat/README.md) · [tools/vibebv/README.md](../../../../tools/vibebv/README.md) ·
[docs/claims.d/arisca.json](../../../../docs/claims.d/arisca.json) ·
[docs/benchmark_provenance.md](../../../../docs/benchmark_provenance.md)
