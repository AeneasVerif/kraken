# Verified `grind` C0 Checkers & Wasm-SFI Direct Solvers (`LeanQbe.T.Examples.GrindCheckers`)

Byte-level decision procedures and certificate checkers for the theories behind Lean 4's `grind`
(`Init.Grind`), written in pure acyclic [Extended C0](../../Frontend/C0/README.md), proved sound
with `FrameCalc` (`ModuleOk`, `≤ std3`) and packaged as arch-free `QbeUnit` / `NativeProc` /
[`FastInterp`](../../FastInterp/README.md) `Verified6` bundles. All `114` `.lean` modules
(`93,056` LOC) are re-exported by [`Hub.lean`](../Hub.lean); the directory also holds `3`
untrusted Wasm-guest C++20/Python files (`2,272` LOC).

Shared design: problems arrive as little-endian `SizedBytes` buffers
([`NatBytes.lean`](../../Native/NatBytes.lean)) and are denoted by linear kernel-reducible
`*K` functions built from `Nat.rec` / `Bool.rec` / `List.rec` and bit-ops. Certificates (`cert`)
are opaque bytes that are **never** denoted by the kernel: only the checker reads them. Every
entry point uses the 6-argument `(prob, prob_len, cert|aux, cert_len|aux_len, work, work_len)`
ABI and returns `1` on success; any other return value means "no claim".

## Checker Suites

Function counts are from the C0 sources (`grind_c0!` blocks plus linked
[`LcnfC0BigNum`](../../LeanLCNF/LcnfC0BigNum.lean) primitives); all modules have `0` externs and
`≤ 6` args per function. (The docstrings of `AC/Program.lean`, `CC/Program.lean` and
`BvPoly/Program.lean` still quote older counts of `14`, `8` and `9`.)

| Suite (dir) | Wire magic & entry | Linked C0 module | What `rc = 1` proves (headline theorems) |
| :--- | :--- | :--- | :--- |
| [`Linarith/`](Linarith/) `LFK1` | `0x314B464C`, `lfk_check_bytes` | `17` fns = `10` `lfk_*` + `7` `bn_*` | Farkas certificate refutes the hypotheses in any ordered `IntModule` (`lfkModule_ok`, `lfk_callSpec`, `lfk_unsat_sound`, `lfk_unsat_sound_fastinterp`). `i64`/`i128` fast path with BigNum fallback |
| [`Linarith/`](Linarith/) `ORD1` | `0x3144524F`, `order_check_unsat_bytes` | `4` fns, no certificate | Direct Bellman-Ford negative cycle refutes `x_u ≤ x_v + k` constraints (`orderModule_ok`, `order_callSpec`, `order_neg_cycle_sound`, `order_neg_cycle_sound_fastinterp`) |
| [`AC/`](AC/) `AC01` | `0x31304341`, `ac_check_bytes` | `15` fns, pure `u32`/`u64` | Mode 0: direct AC normalization (empty `cert`) for `Assoc`/`AC`/`ACD`/`ACI`/`ACDI`; Mode 1: framed rewrite-chain certificate (`acModule_ok`, `ac_callSpec`, `ac_spec6At`, `ac_check_sound`, `ac_norm_{eq,a,ac,acd,aci,acdi}_sound`, `ac_chain{,_unsat}_sound`, `ac_fastinterp_{sound,norm_eq_sound,chain_sound}`) |
| [`CC/`](CC/) `CC01` | `0x31304343`, `cc_solve_bytes` | `14` fns, empty `cert` | Direct multi-sorted congruence closure over `ATOM`/`APP1`/`APP2` DAGs (`ccModule_ok`, `cc_callSpec`, `cc_spec6At`, `cc_eq{,_typed,_typed_shared}_sound`, `cc_diseq_sound`, `cc_fastinterp_{eq,eq_typed,diseq_unsat}_sound`) |
| [`CommRing/`](CommRing/) `CRP1` | `0x31505243`, `crp_bv64_check` / `crp_int_check` | Profile A (`BitVec 64`): `22` fns = `5` shared `crp_mon*` + `17`; Profile B (any `CommRing`): `35` fns = `8` `bn_*` + `5` + `22` | Mode 0 `RING_EQ` (direct normalization), Mode 1 `IDEAL_EQ`, Mode 2 `IDEAL_UNSAT` (opaque ideal certificates) (`crpBv64_moduleOk`, `crpInt_moduleOk`, `crp{Bv64,Int}_callSpec`, `crp{Bv64,Int}_spec6At`, `crp_bv64_{eq,ideal,unsat}_sound`, `crp_{eq,ideal_eq,ideal_unsat}_sound`) |
| [`Cutsat/`](Cutsat/) `LIA1` + `LIAC` cert | `0x3141494C`, `lia_check_bytes` | `36` fns = `10` `bn_*` + `11` Mode 0 (`i64`/`i128`) + `15` Mode 1 (BigNum) | Step-replay of Farkas, Chvátal-Gomory ceil-div, divisibility combine/tighten and Cooper/branch splits over `Int.Linear` (`liaModule_ok`, `lia_callSpec`, `liaCheck_spec6At`, `liaCheck_unsat_impK`, `lia_unsat_sound`, `liaCheck_runFastInterpRc_unsat`) |
| [`Field/`](Field/) `FRAT1` | `0x0000000154415246` (RPN) / `0x0001000154415246` (`PolyQ`), `field_rat_eq_bytes` | `27` fns = `9` `bn_*` + `18` | Direct rational RPN evaluation (64-bit fast path, `48`-limb fallback) and `PolyQ` common-denominator equality in any `[Field α] [IsCharP α 0]` (`fieldModule_ok`, `field_callSpec`, `fieldSpec6At`, `field_rat_eq_sound`, `field_polyq_eq_sound`, `field_polyq_ofNat_sound`, `field_fastinterp_{sound,rpn_sound,polyq_sound}`) |
| [`BvPoly/`](BvPoly/) `BVP1` | `0x31505642`, `bvpoly_check_bytes` | `16` fns, pure `u64`, `0` division | Sparse `BitVec w` (`w ∈ {8,16,32,64}`) polynomial equality / Nullstellensatz refutation (`bvPoly_eq_sound`, `bvPoly_unsat_sound`, `bvPolyModule_ok`, `bvPoly_callSpec`, `bvPoly_spec6At`, `bvPoly_{post,returns}_{eq,unsat}_sound`, `bvPolyProc_{consistent,exists_returns}`) |

The canonical list of audited headline constants is
[`scripts/headlines.d/grind_checkers.txt`](../../../../scripts/headlines.d/grind_checkers.txt).

### Wasm-SFI direct solvers (`WasmHost` + `LinarithDirect`)

- [`WasmHost/`](WasmHost/): one reusable `1`-function C0 wrapper
  `grind_wasm_solve_and_check_bytes` ([`HostProgram.lean`](WasmHost/HostProgram.lean)) taking
  `(prob, aux, work)` with **no certificate from Lean** (`aux` is an optional 8-byte fuel budget,
  default `100,000,000`). It splits `work` into `vm_ctx`, sandboxed `wasm_mem`
  (`128 KiB ≤ wasm_cap ≤ 1 GiB`) and host `checker_work`, copies `prob` into the sandbox, runs an
  untrusted acyclic Wasm guest, then runs a verified checker on the **untouched host copy** of
  `prob`. [`HostCompose.lean`](WasmHost/HostCompose.lean) gives the generic 3-way link
  (`grindWasmLinkedMod_ok`, `grindWasm_callSpec{,_canon3Buf}`, `grindWasm_spec6At`,
  `grindWasm_fastinterp_rc_sound`, `moduleOk_renorm*`); `grind_wasm_host_wp` and
  `mkGrindWasmHostMod_ok` are in [`HostProofs.lean`](WasmHost/HostProofs.lean).
  [`WasmElab.lean`](WasmHost/WasmElab.lean) (`materialize_wasm_mod!`) and
  [`FlatElab.lean`](WasmHost/FlatElab.lean) (`materialize_flat_mod!`) materialize modules without
  `unsafe`.
- [`LinarithDirect/`](LinarithDirect/) (`LFK1-Direct`): a freestanding C++20 Dutertre-de Moura
  dense-tableau Dual Simplex (exact 64-bit `Rat` with `24`-limb / `768`-bit `BigUInt` promotion,
  at most `200,000` pivots; [`simplex_core.hpp`](LinarithDirect/WasmGuest/simplex_core.hpp),
  [`simplex_wasm_guest.cpp`](LinarithDirect/WasmGuest/simplex_wasm_guest.cpp)) compiled to a
  `10,921 B` 0-WASI module embedded in [`GuestBytes.lean`](LinarithDirect/GuestBytes.lean)
  (`95` raw functions, `96` after normalization). [`DirectProc.lean`](LinarithDirect/DirectProc.lean)
  links it with the `17`-function `lfkModule` and the host wrapper into the `114`-function
  `lfkDirectMod` (`lfkDirectHyps`, `lfk_direct_unsat_sound`, `lfk_direct_fastinterp_sound`);
  [`DirectFlat.lean`](LinarithDirect/DirectFlat.lean) gives the flat form (`lfkDirectFlatMod_ok`).
  The solver has **`0` WP proof LOC**: soundness rests on SFI isolation plus the verified
  `lfk_check_bytes` re-check, so guest or toolchain bugs can only cause `rc = 0`.

### Shared infrastructure

- [`Common/`](Common/): `Elab` (the `grind_c0!` translation-unit elaborator used by every
  `*Program.lean`), `Encode` (LE encoders), `Wire32` / `Wire64` (word streams and `SizedBytes`
  bridges), `ProofKit` (shared `List`/`BitVec`/`array64` and `QbeCallSpec` lemmas) and
  `ProofPrelude` (the single `FrameCalc` + `C0Grind` + `StateLens` import for proof modules).
- [`BenchHarness.lean`](BenchHarness.lean): arch-free problem generators (`G1` Linarith/Order,
  `G2` CommRing, `G3` AC, `G4` Cutsat, `G5` Field), `LratBytes` baseline payloads, and table
  renderers.
- Downstream: `LeanQbe/T/Examples/Cpc/` (CheckCore) and `LeanQbe/T/Examples/Sundance/` import
  the wire formats, programs and proofs of several suites.

---

## Execution Modes

| Mode | Entry | Trust / axioms |
| :--- | :--- | :--- |
| Kernel-only / interpreter / native JIT | [`LeanQbe.Attest.runExec`](../../../../attest/LeanQbeAttest.lean) (`runExecBatch`, `runAttested`) on a suite's `NativeProc` (e.g. `lfkProc`, `acProc`, `crpIntProc`, `liaCheckProc`, `fieldProc`, `bvPolyProc`, `lfkDirectProc`); policy `.auto` / `.nativeOnly` / `.interpOnly` / `.kernelOnly` via `leanqbe.exec.policy` ([`ExecConfig.lean`](../../Native/ExecConfig.lean)) | `.kernelOnly`: `≤ std3`. Interpreter and native results mint one narrow observation axiom (`_interp_obs` / `_native_obs`) |
| Unattested probing | `probeExec` / `probeExecBatch` (same file) | `0` axioms; results cannot close goals |
| Standalone `FastInterp` (`Pack64`) | `*Verified6` bundles (`acVerified6`, `ccVerified6`, `crpBv64_verified6`, `crpInt_verified6`, `liaCheck_verified6`, `fieldVerified6`, `bvPolyVerified6`, `lfkDirectVerified6`, `grindWasmVerified6`) + `*_fastinterp_*` theorems | `≤ std3`, conditional on `FastInterp.compile … = .ok P` and an `hFit … < USize.size` bound; compiled execution trusts the Lean compiler/runtime |
| Closed x86-64 `byteSem` | see table below | `≤ std3` theorems about the compiled image under the `byteSem` model; running it on hardware goes through `runExec` (`_native_obs`) |

Every suite exposes an `@[interp_realization]` (`lfkInterpReal`, `orderInterpReal`,
`acInterpReal`, `ccInterpReal`, `crpBv64InterpReal`, `crpIntInterpReal`, `liaInterpReal`,
`fieldInterpReal`, `bvPolyInterpReal`, `lfkDirectInterpReal`). x86-64 realizations:

| Suite | Realization & theorems | File |
| :--- | :--- | :--- |
| Linarith / Order | `lfkReal`, `orderReal`, `lfkX64_spec`, `orderX64_spec` (library) | [`NativeGrindLinarith.lean`](../../Amd64/Examples/NativeGrindLinarith.lean) |
| AC | `acReal`, `ac_x64_{spec,consistent,exists_returns}` | [`GrindCheckersACX64.lean`](../../../../LeanQbeTest/T/GrindCheckersACX64.lean) |
| CC | `ccReal`, `cc_x64_{spec,eq_sound,diseq_sound,consistent,exists_returns}` | [`GrindDirectCCTest.lean`](../../../../LeanQbeTest/T/GrindDirectCCTest.lean) |
| BvPoly | `bvPolyReal`, `bvPoly_x64_{spec,eq_sound,unsat_sound,consistent,exists_returns}` | [`GrindBvPolyTest.lean`](../../../../LeanQbeTest/T/GrindBvPolyTest.lean) |
| Field | hint-parametric `fieldUnitReal`, `fieldX64_{rat,polyq}_eq_end_to_end` (not a closed `@[native_realization]`) | [`GrindFieldX64Test.lean`](../../../../LeanQbeTest/T/GrindFieldX64Test.lean) |
| LinarithDirect | `lfkDirectReal`, `lfk_direct_x64_{spec,sound}` | [`GrindDirectLinarith/Real.lean`](../../../../LeanQbeTest/T/GrindDirectLinarith/Real.lean) |

`CommRing` and `Cutsat` have no machine-code realization yet, and no suite has an AArch64
realization; those run via `FastInterp`, `.interpOnly` or `.kernelOnly`.
`test_lfk_direct_open_term` (in `GrindDirectLinarithTest.lean`) takes the observation as a
hypothesis; [`AttestGrindDirectTest.lean`](../../../../attest/Test/AttestGrindDirectTest.lean)
states the attested version, discharging it live via `runExec` on `lfkDirectReal`.

---

## Build, Test & Benchmark

```bash
# Library modules (each pulls in its suite's proofs)
scripts/build_bounded.sh -j 2 -m 18G -t 900 -- \
  LeanQbe.T.Examples.GrindCheckers.Linarith.Norm \
  LeanQbe.T.Examples.GrindCheckers.AC.Proc \
  LeanQbe.T.Examples.GrindCheckers.CC.Proc \
  LeanQbe.T.Examples.GrindCheckers.CommRing.Proc \
  LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsModule \
  LeanQbe.T.Examples.GrindCheckers.Field.Proc \
  LeanQbe.T.Examples.GrindCheckers.BvPoly.Cert \
  LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectFlat \
  LeanQbe.T.Examples.GrindCheckers.BenchHarness \
  LeanQbe.T.Amd64.Examples.NativeGrindLinarith

# Test suites (assert_std3 / collectAxioms audits, positive and adversarial cases)
scripts/build_bounded.sh -j 2 -m 18G -t 900 -- \
  LeanQbeTest.T.GrindLinarithTest LeanQbeTest.T.GrindCheckersACX64Test \
  LeanQbeTest.T.GrindDirectCCTest LeanQbeTest.T.GrindCommRingTest \
  LeanQbeTest.T.GrindCutsatTest LeanQbeTest.T.GrindFieldTest \
  LeanQbeTest.T.GrindFieldX64Test LeanQbeTest.T.GrindBvPolyTest \
  LeanQbeTest.T.GrindDirectLinarithTest

# Untrusted Wasm guest: native ASan+UBSan suite, and a determinism check of the
# rebuild (output goes to /tmp; --no-emit-lean leaves GuestBytes.lean untouched)
python3 -B LeanQbe/T/Examples/GrindCheckers/LinarithDirect/WasmGuest/build_wasm.py --test-native
python3 -B LeanQbe/T/Examples/GrindCheckers/LinarithDirect/WasmGuest/build_wasm.py \
  --verify-deterministic --no-emit-lean

# Pinned 4-way benchmarks (grind kernel vs FastInterp vs x86-64 JIT vs clang -O3)
python3 -B bench/grind_checkers/run_4way_grind_bench.py --standalone lfk   # LFK1 + ORD1
python3 -B bench/grind_checkers/run_4way_grind_bench.py --standalone ac    # AC01
python3 -B bench/grind_checkers/run_4way_grind_bench.py --suite lrat       # LratBytes baseline
bash bench/grind_checkers/run_cc_bench.sh                                  # CC01
bash bench/grind_checkers/run_linarith_direct_bench.sh                     # LFK1-Direct
bash bench/grind_checkers/field/run_bench.sh                               # FRAT1
```

`run_4way_grind_bench.py --suite` accepts `lrat`, `linarith`, `order`, `commring_geo`,
`commring_ideal`, `ac`, `cutsat`, `field` (default `all`). The Lean bench drivers live in
`tier1/Bench/GrindCheckers/` (`BenchExec`, `BenchKernel`, `FiBench`, `AcBench`, `CcBench`,
`BenchCutsat`, `Common/`, `field/`) and are built as `tier1` lake targets (`bench_exec`,
`fi_bench`, `field_bench`); C99 baselines and C extraction scripts are in
[`bench/grind_checkers/`](../../../../bench/grind_checkers/).

## Recorded Benchmarks (empirical, not proved)

Numbers are copied from the cited commit messages / docs, not re-run here.

| Suite | Source | Result |
| :--- | :--- | :--- |
| `LinarithDirect` | `d94eba6d1` (merged as `b0bbc007b`) | Meta+Kernel, CPU 0: `Linarith_20` `137.06 ms` → `6.61 ms` JIT (`20.7×`) / `19.90 ms` FI (`6.9×`); `Linarith_35` `3,348.04 ms` → `12.23 ms` JIT (`273.7×`) / `26.74 ms` FI (`125.2×`); `Linarith_50` grind timeout `>45 s` → `32.82 ms` JIT / `169.02 ms` FI; `lin_bigchain3_85` `864.43 ms` → `126.69 ms` JIT (`6.8×`); SAT cases `rc = 0`. x86-64 image: `114` fns, `13,367` directives, `47,658 B` |
| `Linarith` / `Order` | `5cead70b3` | up to `233×` vs `grind` |
| `AC` | `edd4ea08f` / `7166a2cab` | `47×`–`151×` vs `grind` kernel (up to `150.9×` FI, `151.4×` JIT) |
| `CC` | `430717746` | `Diamond_10`: `4.5×` E2E vs `grind` kernel (`6.5×` tactic+kernel); `EufChain_500`, `BinLadder_500`, `Diamond_50` in `<0.09 ms` JIT where `grind` fails |
| `Cutsat` | `bb6e2bd48` | FI `2.4×`–`5.7×`, JIT `2.8×`–`12.1×` faster than `grind`'s kernel check |
| `Field` | `f6ab0c535`, [`field/README.md`](../../../../bench/grind_checkers/field/README.md) | 16 cases: `grind` kernel `14,084.95 ms` total vs FI+kernel `599.50 ms` (`23.49×`) and JIT+kernel `387.19 ms` (`36.38×`) |
| `LratBytes` baseline | `e9ec84936` | `Pack64` attest hook `61×`–`82×` vs legacy `InterpVM` |

---

## Scope, TCB & Non-Claims

- **Soundness only.** `rc = 0` (reject, unknown, scratch too small, overflow, Wasm trap or fuel
  exhaustion) is always allowed; there is no completeness or performance proof.
- **Not wired into Lean core `grind`.** These are standalone checkers, open-term soundness
  bridges and benchmarks (plus `O(1)` hypothesis-normalization lemmas in
  [`Linarith/Norm.lean`](Linarith/Norm.lean)); there are no `LeanQbe/Claims/` hubs for them.
- **`LFK1-Direct` theorems over `lfkDirectPost` are conditional** on that post holding; it is
  discharged by `runExec`, `FastInterp` (`lfk_direct_fastinterp_sound`) or the x86-64
  realization. `materialize_wasm_mod!` runs `decodeNormalizeWasm` at elaboration time and the
  kernel only checks `simplexWMod_valid` / `simplexWMod_acyclic`, so decoder bugs can only cause
  rejection.
- **Outside the proofs:** Extended C0 has no independent C99 semantics (proofs are about the
  elaborated SSA IR). The wire denotations (`hypsHoldK`, `orderHypsHoldK`, `probHypsHoldK`,
  `denote*K`) are the specification and must be reviewed; the Lean kernel and the x86-64
  `byteSem` model are trusted; the C99 baselines are unverified and used only for timing.

## Layout

| Path | `.lean` files | LOC |
| :--- | ---: | ---: |
| [`Linarith/`](Linarith/) (`Wire`, `Bytes`, `LfkProgram`, `LfkProofs{,I128,Bn}`, `OrderProgram`, `OrderProofs`, `Proc`, `Norm`) | `10` | `7,411` |
| [`AC/`](AC/) (`Wire`, `Bytes`, `Program`, `Proofs1..3`, `Proc`) | `7` | `4,392` |
| [`CC/`](CC/) (`Wire`, `Program`, `Proofs1..3`, `Proc`) | `6` | `4,068` |
| [`CommRing/`](CommRing/) (`Wire`, `Spec`, `MonProg`, `Bv64Prog`, `IntProg`, `*Proofs`/`*Lemmas`, `Proc`) | `29` | `23,535` |
| [`Cutsat/`](Cutsat/) (`Wire`, `Sem`, `Spec`, `CertGen`, `Program{,Fast,Bn}`, `Proofs*`, `ProofsModule`) | `26` | `26,161` |
| [`Field/`](Field/) (`Wire`, `Spec`, `Program`, `Proofs/`, `Proc`) | `14` | `18,110` |
| [`BvPoly/`](BvPoly/) (`Spec`, `Program`, `Proofs{,Ops,Parse,Top}`, `Cert`) | `7` | `3,982` |
| [`WasmHost/`](WasmHost/) | `5` | `2,254` |
| [`LinarithDirect/`](LinarithDirect/) (+ `3` guest files, `2,272` LOC) | `3` | `1,229` |
| [`Common/`](Common/) | `6` | `1,595` |
| [`BenchHarness.lean`](BenchHarness.lean) | `1` | `319` |
| `LeanQbeTest/T/Grind*` (incl. `GrindDirectLinarith/`: `Sigs`, `Real`, `CertS00..24`) | `37` | `4,229` |

**Further reading:** [LeanQbe/T/README.md](../../README.md) ·
[Frontend/C0/README.md](../../Frontend/C0/README.md) · [Wasm/README.md](../../Wasm/README.md) ·
[FastInterp/README.md](../../FastInterp/README.md) ·
[LratBytes/README.md](../LratBytes/README.md) ·
[docs/details_and_claims.md](../../../../docs/details_and_claims.md).
