# Native In-Process Combinational CEC (`examples/native_cec`)

This directory only holds this README. The sources were moved into the `tier1/` Lake workspace
(`tier1/Examples/NativeCec/`) in 7f46b7284 (JIT-CONSOL-6). They demonstrate combinational and
sequential equivalence checking (CEC) through `LeanQbe.Attest.runExec` and `Tier1.PostKit`.

## Modules (`tier1/Examples/NativeCec/`)

- **Host shims** `Tier1.Host.{Cec,CecFd}{X64,Arm64}` (Lake libraries `Tier1HostOracleX64` /
  `Tier1HostOracleArm64`): these import the static `@[native_realization]` bundles `cecRealX64`,
  `cecFdRealX64`, `cecRealArm64`, `cecFdRealArm64` from
  `LeanQbe/T/{Amd64,Arm64}/Examples/NativeCec{,Fd}.lean`.
- **[CecCore.lean](../../tier1/Examples/NativeCec/CecCore.lean)** +
  **[NativeCecDemoX64.lean](../../tier1/Examples/NativeCec/NativeCecDemoX64.lean)** /
  **[NativeCecDemoArm64.lean](../../tier1/Examples/NativeCec/NativeCecDemoArm64.lean)**: pure-Lean
  AIG circuit builders and the `native_cec_equiv` / `native_cec_nonequiv` tactics over the
  arch-free 520-function `cecProc` (`mux_andor_eq_xor`, `mux_swap_polarity`, `ripple4_eq_cla4`,
  `buggy_adder_rejected`, `ripple4_ne_buggy4`).
- **[FastBvMiter.lean](../../tier1/Examples/NativeCec/FastBvMiter.lean)**: kernel-fast
  `BvExpr` to `CEC2` wire-bytes reflection (`Trie4`, `packWordsRev`, `fastBvMiterSized_spec`).
- **[CecCircuitCore.lean](../../tier1/Examples/NativeCec/CecCircuitCore.lean)** +
  **[NativeCecCircuitDemoX64.lean](../../tier1/Examples/NativeCec/NativeCecCircuitDemoX64.lean)** /
  **[NativeCecCircuitDemoArm64.lean](../../tier1/Examples/NativeCec/NativeCecCircuitDemoArm64.lean)**:
  `native_bv_equiv`, `native_bv_nonequiv`, and `native_elab_equiv` (`ripple16_eq_cla16`,
  `sub8_eq_twos8`, `mul4_shiftAdd_eq_array`, `elab_add2_eq`, `good8_ne_buggy8`).
- **[CecFdCore.lean](../../tier1/Examples/NativeCec/CecFdCore.lean)** +
  **[NativeCecFdDemoX64.lean](../../tier1/Examples/NativeCec/NativeCecFdDemoX64.lean)** /
  **[NativeCecFdDemoArm64.lean](../../tier1/Examples/NativeCec/NativeCecFdDemoArm64.lean)**:
  combinational and sequential `TraceEquiv` showcase over the 541-function `CecFrontDoorProc`
  (`mux_evalComb_eq`, `combNv_evalComb_eq`, `seqNv_traceEquiv`, `lat_traceEquiv`,
  `combNv_stepSat`).
- **[NativeCecInterpDemo.lean](../../tier1/Examples/NativeCec/NativeCecInterpDemo.lean)**: arch-free
  check under `Tier1.Host.None`. It runs `cecInterpRealization` (the 520-function flat module)
  through `interpFlatCallBA`, with no native realization loaded.

## Building and running

```bash
(cd tier1 && lake build --wfail NativeCecX64 NativeCecInterpDemo)   # NativeCecArm64 on AArch64
(cd tier1 && lake lean Examples/NativeCec/NativeCecInterpDemo.lean)
bash scripts/tier1_check.sh --suite examples --with-oracle
```

`NativeCecInterpDemo` is also part of `NativeExamplesCore`. `scripts/tier1_check.sh` builds
`NativeCec{X64,Arm64}` only with `--with-oracle`. Step 10 of `scripts/native_ci.sh` builds and runs
the two commands above for the host architecture.
