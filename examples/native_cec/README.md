# Native In-Process Combinational CEC (`examples/native_cec`)

Consolidated into the unified `tier1/` Lake workspace (`tier1/Examples/NativeCec/`), demonstrating
verified **in-process Combinational & Sequential Equivalence Checking (CEC)** via
`LeanQbe.Attest.runExec` and `Tier1.PostKit`:

## Modules (`tier1/Examples/NativeCec/`)

- **`Tier1.Host.{Cec,CecFd}{X64,Arm64}` & `Tier1.Host.None`**: static host `@[native_realization]`
  bundles (`cecRealX64`/`cecFdRealX64`, `cecRealArm64`/`cecFdRealArm64`, or zero-ISA `None`).
- **[CecCore.lean](../../tier1/Examples/NativeCec/CecCore.lean)** +
  **[NativeCecDemoX64.lean](../../tier1/Examples/NativeCec/NativeCecDemoX64.lean)** /
  **[NativeCecDemoArm64.lean](../../tier1/Examples/NativeCec/NativeCecDemoArm64.lean)**: pure-Lean
  AIG circuit builders and `native_cec_equiv` / `native_cec_nonequiv` tactics (`mux_andor_eq_xor`,
  `mux_swap_polarity`, `ripple4_eq_cla4`, `buggy_adder_rejected`, `ripple4_ne_buggy4`).
- **[FastBvMiter.lean](../../tier1/Examples/NativeCec/FastBvMiter.lean)**: kernel-fast verified
  `BvExpr` → `CEC2` wire-bytes reflection engine (`Trie4` + `packWordsRev`, `fastBvMiterSized_spec`).
- **[CecCircuitCore.lean](../../tier1/Examples/NativeCec/CecCircuitCore.lean)** +
  **[NativeCecCircuitDemoX64.lean](../../tier1/Examples/NativeCec/NativeCecCircuitDemoX64.lean)** /
  **[NativeCecCircuitDemoArm64.lean](../../tier1/Examples/NativeCec/NativeCecCircuitDemoArm64.lean)**:
  `native_bv_equiv`, `native_bv_nonequiv`, and `native_elab_equiv` (`ripple16_eq_cla16`,
  `sub8_eq_twos8`, `mul4_shiftAdd_eq_array`, `elab_add2_eq`, `good8_ne_buggy8`).
- **[CecFdCore.lean](../../tier1/Examples/NativeCec/CecFdCore.lean)** +
  **[NativeCecFdDemoX64.lean](../../tier1/Examples/NativeCec/NativeCecFdDemoX64.lean)** /
  **[NativeCecFdDemoArm64.lean](../../tier1/Examples/NativeCec/NativeCecFdDemoArm64.lean)**:
  `541`-function `CecFrontDoorProc` combinational and sequential `TraceEquiv` showcase
  (`mux_evalComb_eq`, `combNv_evalComb_eq`, `seqNv_traceEquiv`, `lat_traceEquiv`, `combNv_stepSat`).
- **[NativeCecInterpDemo.lean](../../tier1/Examples/NativeCec/NativeCecInterpDemo.lean)**: arch-free
  `Tier1.Host.None` verification of `cecInterpRealization` (`520` functions) via `interpFlatCallBA`.

## Building & Running

```bash
(cd tier1 && lake build --wfail NativeCecX64 NativeCecInterpDemo)
bash scripts/tier1_check.sh --suite examples
```
