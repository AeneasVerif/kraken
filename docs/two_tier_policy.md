# Two-Tier JIT/VM Non-Circularity & Attestation Policy (`docs/two_tier_policy.md`)

LeanQbe enforces a strict, mechanically verified **three-stratum Directed Acyclic Graph (DAG)**
separating the pure `<= std3` compiler, checkers, and ISA/VM soundness theorems (**Tier 0**) from
the audited in-process execution TCB (**TCB Native** & **TCB Attest**) and downstream proof-producing
tactics and showcases (**Tier 1**).

No theorem in Tier 0 can ever depend — directly, transitively, or via `meta` elaboration — on the
native JIT loader, the attestation hook, or any execution-observation axiom (`_native_obs*` /
`_interp_obs*`).

---

## 1. Three-Stratum Dependency DAG

```text
  ┌───────────────────────────────────────────────────────────────────────────────────┐
  │ TIER 0: Root `LeanQbe` Package (`lakefile.toml`, `packages = []`, `<= std3` ONLY) │
  │   - Verified QBE-SSA-to-x86-64/AArch64 compiler (`LeanQbe.T.*`)                   │
  │   - Hardware ISA specs (`Kraken.{X64,AArch64}`, Intel XED, Arm A64 XML, `AsmV2`)  │
  │   - Fuel-free `Pack64VM` / `RB64` & flat-IR `InterpVM` (`LeanQbe.T.FastInterp.*`) │
  │   - Verified C0/IR checkers (`Kissat`, `LratBytes`, `Bitblast`, `Arisca`, `Cec`,  │
  │     `CheckCoreExt`, `HmacHkdf`, `ShardCoverNative`, `MulCutNative`, `WordAig`)    │
  │   - Pure `<= std3` `Quartz` / `Bao1x` hardware specs & bridge cores (`CecCore`,   │
  │     `AriscaBridge`, `Layer4Core`, `SiliconMiterBridge`, `QuartzWordCerts`)        │
  │   - Closed machine-byte `Realization`s (`@[native_realization]`) & `Std3Guard`    │
  │   - Public `LeanQbe/Claims/{Core,X64,Arm64}/*.lean` audit surface                 │
  └─────────────────────────────────────────▲─────────────────────────────────────────┘
                                            │
                       ┌────────────────────┴────────────────────┐
                       │                                         │
  ┌────────────────────┴────────────────────┐   ┌────────────────┴────────────────────┐
  │ TCB NATIVE (`native/lakefile.toml`)     │   │ TCB ATTEST (`attest/lakefile.toml`) │
  │   - Zero-dep `Init`-only package        │◄──┤   - Requires `LeanQbe` + `native`   │
  │   - `LeanQbeNative.lean` (`<= 40` C L)  │   │   - `LeanQbeAttest.lean` (`<= 150`  │
  │   - Strict `W^X` anonymous `mmap` +     │   │     code lines, `1` `.axiomDecl`)   │
  │     `mprotect(PROT_READ|PROT_EXEC)`     │   │   - Calls `Std3GuardElab` before    │
  │     + icache flush, `0` refcount ops    │   │     executing `CodeImage` or VM     │
  └────────────────────▲────────────────────┘   └────────────────▲────────────────────┘
                       │                                         │
                       └────────────────────┬────────────────────┘
                                            │
  ┌─────────────────────────────────────────┴─────────────────────────────────────────┐
  │ TIER 1: Downstream Consumers (`<= std3 + attest_obs` via `LeanQbe.Attest.runExec`)│
  │   - Unified `tier1/` workspace (`tier1/lakefile.toml`):                           │
  │     * `Tier1.PostKit` (`NativeProc.post` unpacking & `SizedBytes` proof builders) │
  │     * `Tier1.Host.{X64,Arm64,None}` + `Tier1.Host.QbeCompiler`                    │
  │     * `SundanceTactic` (`by sundance` over `CheckCoreExt`)                        │
  │     * `Bao1xNetlist` (`Sha256Attest`, `WrapperAudit`, `WholeAttest`,              │
  │       `ZeroGapBridge`, `JitCecCore`, `AriscaMulBridge`, `SyntheticCec`,           │
  │       `Layer4ComposeTest`, opt-in `LiveWholeChip`)                                │
  │     * `Examples/*` (`NativeCollatz*`, `NativeLrat*`, `NativeLimbs*`,              │
  │       `NativeCec/*`, `PolyDenote/*`, `WasmSfiLz4/*`) & `Bench/GrindCheckers/*`    │
  │   - Thin `bv_decide_qbe/` (`bv_decide_qbe/lakefile.lean`, requires `tier1`;       │
  │     full fold into `tier1/` gated on a Tier-0 `NativeBvSolve` realization)        │
  └───────────────────────────────────────────────────────────────────────────────────┘
```

---

## 2. Four Concentric Non-Circularity Invariants

Non-circularity between Tier 0 (`LeanQbe.T` / `Pack64VM` / `byteSem` proofs) and Tier 1 (`runExec`
tactics) is enforced at four independent layers:

1. **Lake Build & `LEAN_PATH` Impossibility (`[J1-e]`, [`lakefile.toml`](../lakefile.toml),
   [`lake-manifest.json`](../lake-manifest.json)):**
   - Root [`lakefile.toml`](../lakefile.toml) uses TOML exclusively (`lakefile.lean` at root is
     forbidden), declares **zero** `[[require]]`, `[[lean_plugin]]`, or `[[extern_lib]]` entries,
     keeps `packages = []` in [`lake-manifest.json`](../lake-manifest.json), and cannot point
     `srcDir` at `native/`, `attest/`, `tier1/`, `bv_decide_qbe/`, `examples/`, or `bench/`.
   - When Lake builds any Tier-0 module, `LeanQbeNative`, `LeanQbeAttest`, `Tier1.*`,
     `SundanceTactic.*`, `Bao1xNetlist.*`, and `BvDecideQbe.*` do not exist on `LEAN_PATH`.
2. **Static Import, Token & Toolchain Firewall (`[J1-a..d]`,
   [`scripts/firewall/rules_jit_tier.py`](../scripts/firewall/rules_jit_tier.py),
   [`scripts/firewall/allowlists.py`](../scripts/firewall/allowlists.py)):**
   - **`[J1-a]` Import Isolation:** Reverse-BFS across all `public`, `private`, `meta`, and `all`
     imports rejects any path from Tier 0 (`LeanQbe/`, `LeanQbeTest/`, `LeanQbeBootstrap0Test/`,
     `Kraken/`, `scripts/`, `test/`, `tools/`, top-level `.lean` roots) to TCB/Tier-1 modules, with
     `J1_TIER0_EXCLUDED_SUBDIRS == ()` (`0` transitional exclusions).
   - **`[J1-b]` Native-Eval & Incomplete-Proof Token Ban:** Scans comment/string-stripped Lean code
     across 100% of tracked non-archive Tier-0 and Tier-1 files (`Kraken/` and `LeanQbe/Bedrock2/`
     legacy subtrees excluded), banning `native_decide`, `decide +native`, `decide (config := ...)`,
     `DecideConfig`, `evalNativeDecide`, `evalDecideCore`, `elabDecideConfig`, `Lean.ofReduceBool`,
     `Lean.ofReduceNat`, `Lean.trustCompiler`, `bv_decide`, `sorry`, `sorryAx`, `mkSorry`, `admit`,
     `axiom`, and `elabAxiom`.
   - **`[J1-c]` Test & Pedagogical Baseline Isolation:** Forbids `LeanQbe/` and `LeanQbe/Claims/`
     from importing `*Test` modules, and forbids all Tier-0 and verified Tier-1 modules from
     importing `WordLoopExec` (`examples/wordloop/WordLoopExec.lean`).
   - **`[J1-d]` Universal `lean-toolchain` Parity:** Enforces byte-for-byte equality across every
     `lean-toolchain` file in the repository and requires every subpackage `lakefile.*` to carry a
     matching `lean-toolchain`.
3. **Pre-Execution `Std3Guard` Gate ([`LeanQbe/T/Native/Std3GuardElab.lean`](../LeanQbe/T/Native/Std3GuardElab.lean)):**
   - Before [`attest/LeanQbeAttest.lean`](../attest/LeanQbeAttest.lean) executes any `CodeImage` or
     flat-IR module or mints any observation axiom, `Std3GuardElab` inspects the live `Environment`
     to verify that the `NativeProc`, `QbeUnit`, and `@[native_realization]` /
     `@[interp_realization]` certificates are safe (`!isUnsafe`), closed, and transitively depend
     **only** on `std3` (`propext`, `Classical.choice`, `Quot.sound`). An attested execution can
     never bootstrap from an earlier `_native_obs` / `_interp_obs` axiom or custom axiom.
4. **Compiled `.olean` Axiom & Purity Auditor ([`scripts/AuditAxioms.lean`](../scripts/AuditAxioms.lean)):**
   - Loads compiled `.olean` closures at `trustLevel := 0` and runs an iterative `O(V + E)` purity
     DFS checking `!isUnsafe`, `!isMarkedMeta`, no `partial`/opaque escapes, and no non-`Init`
     `@[extern]`, `@[implemented_by]`, or `@[csimp]` overrides.
   - **Tier 0 (`--strict-std3`, unconditional default):** Audits `scripts/headlines.d/*.txt` and
     `scripts/headlines.d/claims/**/*.txt`. Every transitive axiom must belong to `std3`; any
     `TIER1_ATTEST_OBS` manifest header is rejected fail-closed.
   - **Tier 1 (`--allow-attest-obs`, opt-in for [`scripts/headlines.d/tier1/`](../scripts/headlines.d/tier1/README.md)):**
     Rejects Tier-0 namespaces fail-closed and verifies every non-`std3` axiom is a closed safe
     `Prop` observation axiom with exact module-pinned `CodeImage.Returns` (`byteSem`) or
     `interpFlatNatResult` type shape whose referenced constants are themselves strictly `<= std3`
     and pure.

---

## 3. TCB Caps & Repo-Wide `.axiomDecl` Allowlist

[`native/check.sh`](../native/check.sh) (invoked statically in `<1 s` by
[`scripts/preflight.sh`](../scripts/preflight.sh) and dynamically with `MemoryDenyWriteExecute=yes`
and 64 KiB page-ABI checks by [`scripts/native_ci.sh`](../scripts/native_ci.sh)) enforces hard caps
on every trusted file:

| TCB Component | File | Enforced Cap & Invariants |
| :--- | :--- | :--- |
| **W^X Native Loader** | [`native/LeanQbeNative.lean`](../native/LeanQbeNative.lean) | **`<= 40` non-blank C lines** across `private @[extern c inline "..."]` declarations; `Init`-only imports; `0` Lean RC ops (`lean_inc*`/`lean_dec*`); `TEXTREL = 0`, `GNU_STACK = RW`; strict two-phase `PROT_READ\|PROT_WRITE` -> `mprotect(PROT_READ\|PROT_EXEC)` + `__builtin___clear_cache`. |
| **Attestation Hook** | [`attest/LeanQbeAttest.lean`](../attest/LeanQbeAttest.lean) | **`<= 150` non-comment code lines**; single trusted file in `attest/`; fixed `8`-module import allowlist; `0` `@[extern]`, `0` `evalExpr`/`evalConst`, `0` `import all`; **exactly `1` `.axiomDecl` mint site**; arbitrary user `.interp` hooks permanently sealed (`B-10`/`B-01`). |
| **`Std3Guard` Verifier** | [`LeanQbe/T/Native/Std3GuardElab.lean`](../LeanQbe/T/Native/Std3GuardElab.lean) | **`<= 480` non-comment code lines**; `0` `.axiomDecl`, `0` `@[extern]`/`@[implemented_by]`, `0` `import all`; rejects any realization outside `std3`. |
| **Runtime-to-Term Marshaling** | [`LeanQbe/T/Native/ExecConfigElab.lean`](../LeanQbe/T/Native/ExecConfigElab.lean) | **`<= 40` non-comment code lines** inside `-- BEGIN TCB_RUNTIME_ENCODE` .. `-- END TCB_RUNTIME_ENCODE` (`kWhnf`, `kNatLit`, `mkSizedBytesArray`, `mkInputsExpr`, `mkObsExpr`, `abiToExpr`, `kCheckProbes`); `0` `addDecl`/`.axiomDecl`. |

### Explicit `.axiomDecl` Allowlist (`native/check.sh`)

Every `.lean` file in the repository is scanned for `.axiomDecl`, `axiomInfo`, `AxiomVal`,
`addDeclWithoutChecking`, and `elabAxiom`. Outside negative tests and one pedagogical mirror,
[`attest/LeanQbeAttest.lean`](../attest/LeanQbeAttest.lean) is the sole in-process mint site
(with `bv_decide_qbe/BvDecideQbe/FFI.lean` retained temporarily for Wave-1 `.so` FFI):

1. [`attest/LeanQbeAttest.lean`](../attest/LeanQbeAttest.lean) — canonical `runExec` /
   `runExecBatch` observation-axiom mint (`1` site).
2. [`bv_decide_qbe/BvDecideQbe/FFI.lean`](../bv_decide_qbe/BvDecideQbe/FFI.lean) — legacy `.so`
   FFI conclusion axioms (scheduled for retirement once `NativeBvSolve` folds into `tier1/`).
3. [`examples/collatz_onefile/CollatzOneFile.lean`](../examples/collatz_onefile/CollatzOneFile.lean)
   — standalone 1-file pedagogical showcase mirroring `LeanQbeAttest` inline (never imported by
   Tier 0 or Tier 1; blocked by `J1_FORBIDDEN_IN_TIER0_MOD_PREFIXES`).
4. Negative test suites: [`LeanQbeTest/T/Std3GuardTest.lean`](../LeanQbeTest/T/Std3GuardTest.lean),
   [`attest/Test/AttestTest.lean`](../attest/Test/AttestTest.lean), and
   [`attest/Test/AttestInterpTest.lean`](../attest/Test/AttestInterpTest.lean).

---

## 4. Repository Package Topology (`9` Tracked Lake Packages)

All `9` tracked `lean-toolchain` files are enforced byte-identical by Firewall Rule `[J1-d]`:

| Package | Stratum | Build Config | Role & Isolation Rationale |
| :--- | :---: | :--- | :--- |
| **Root `LeanQbe`** | **Tier 0** | [`lakefile.toml`](../lakefile.toml) (`packages = []`) | Core verified compiler, ISA models, `FastInterp` (`Pack64VM`), C0/IR checkers, pure `Quartz`/`Bao1x` specs & cores (`CecCore`, `AriscaBridge`, `Layer4Core`), `Claims/`, and `audit_axioms`. Guarded by `[J1-a..e]` and `--strict-std3`. |
| **`native/`** | **TCB Native** | [`native/lakefile.toml`](../native/lakefile.toml) | Zero-dependency (`Init`-only) `W^X` machine-code `mmap` loader (`<= 40` C lines). |
| **`attest/`** | **TCB Attest** | [`attest/lakefile.toml`](../attest/lakefile.toml) | `1`-file `Std3Guard`-gated observation hook (`<= 150` code lines, `1` `.axiomDecl`). |
| **`tier1/`** | **Tier 1** | [`tier1/lakefile.toml`](../tier1/lakefile.toml) | Unified Tier-1 workspace hosting `Tier1.PostKit`, `Tier1.Host*`, `SundanceTactic`, `Bao1xNetlist`, `Examples/{NativeCollatz*,NativeLrat*,NativeLimbs*,NativeCec/*,PolyDenote/*,WasmSfiLz4/*}`, and `Bench/GrindCheckers/*`. Audited by [`scripts/tier1_check.sh`](../scripts/tier1_check.sh) (`--allow-attest-obs`). |
| **`bv_decide_qbe/`** | **Tier 1** | [`bv_decide_qbe/lakefile.lean`](../bv_decide_qbe/lakefile.lean) | Thin downstream `bv_decide_qbe` / `cec_decide` package (`require tier1 from "../tier1"`). All solver backends (`NativeBvSolve`, `NativeCec`, `AriscaWasmShipped`) route through `LeanQbe.Attest` (`0` `.so` solver binaries). |
| **`examples/collatz_onefile/`** | **Pedagogical** | [`examples/collatz_onefile/lakefile.lean`](../examples/collatz_onefile/lakefile.lean) | Self-contained 1-file end-to-end QBE-level tutorial mirroring `LeanQbeAttest` inline for exposition; isolated from Tier 0 and `tier1/`. |
| **`examples/regex_c0/`** | **Pedagogical** | [`examples/regex_c0/lakefile.lean`](../examples/regex_c0/lakefile.lean) | Standalone C0 tutorial using Lake `input_file` tracking; links `../../tier1/host/{x64,arm64,none}` and exercised in [`scripts/native_ci.sh`](../scripts/native_ci.sh). |
| **`examples/wordloop/`** | **Baseline (Out of TCB)** | [`examples/wordloop/lakefile.toml`](../examples/wordloop/lakefile.toml) | Intentionally isolated `Lean.ofReduceBool` / `native_decide` baseline (`J1_NATIVE_DECIDE_ALLOWLIST = {"examples/wordloop/WordLoopExec.lean"}`). Never folded into `tier1/`; blocked from Tier-0 and verified Tier-1 imports by `[J1-c]`. |
| **`examples/wordloop_qbe/`** | **Pedagogical** | [`examples/wordloop_qbe/lakefile.lean`](../examples/wordloop_qbe/lakefile.lean) | Side-by-side QBE-compiled counterpart paired with `examples/wordloop/` (`WordLoopCollatz`), exercised across `.auto`, `.interp`, and `host=none` in [`scripts/native_ci.sh`](../scripts/native_ci.sh). |

*(Stub directories `examples/{native_collatz,native_lrat,native_limbs,native_cec,poly_denote}/`
contain `README.md` pointers to `tier1/Examples/`, and `examples/wasm_sfi_lz4/` holds standalone
C/Python benchmark scripts with no `lakefile.*`. Legacy `examples/_common/` and nested
`LeanQbe/**/lakefile.*` packages are permanently retired.)*

---

## 5. Verification Gates

```bash
# 1. Stop any interactive lean-beam daemon before running Lake builds or audit_axioms
scripts/beam_bounded.sh stop || true

# 2. Fast (<2 s) static firewall [J1], strict hub sync, README/link & native TCB preflight
python3 -B scripts/sync_hubs.py --strict --check
python3 -B scripts/check_firewall.py --require-isa --data-proof --purity-ref --modsys
python3 -B -W error -m unittest discover -s scripts/firewall -p 'test_*.py'
python3 -B scripts/check_readme_claims.py --root . --fast --verify-headlines
bash scripts/preflight.sh

# 3. Tier-1 build & `--allow-attest-obs` provenance audit
bash scripts/tier1_check.sh --suite bao1x --suite examples
```
