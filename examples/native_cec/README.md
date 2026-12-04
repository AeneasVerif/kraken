# Native In-Process Combinational CEC (`examples/native_cec`)

Self-contained Lean 4 showcase demonstrating verified **in-process Combinational Equivalence
Checking (CEC)** via `LeanQbe.Attest.runExec` over `cecProc` (`LeanQbe.T.Examples.Native.CecProc`,
`523` verified C0 functions: Kissat 4.0.4 + Kitten + Bitblast Core + CEC v2 Core).

## Architecture

- **`CecHost`** (`host/x64`, `host/arm64`, `host/none`): selects the host `@[native_realization]`
  (`cecRealX64` on Linux x86-64, `cecRealArm64` on Linux AArch64, or empty shim on `none`).
- **`NativeCecDemo.lean`**: defines pure-Lean AIG circuit builders and the `native_cec_equiv` /
  `native_cec_nonequiv` tactics, proving:
  1. `mux_andor_eq_xor` & `mux_swap_polarity`: mux algebraic identities.
  2. `ripple4_eq_cla4`: 4-bit Ripple-Carry Adder vs 4-bit Carry-Lookahead Adder equivalence.
  3. `buggy_adder_rejected` & `ripple4_ne_buggy4`: counterexample rejection & formal
     `CombPairNonEquiv` witness (`rc = 10#64` SAT).
- **`NativeCecInterpDemo.lean`**: fast `host/none` (`LEANQBE_NATIVE_HOST=none`) verification of the
  `attest` registry + live `523`-function `decodeFlatModule cecInterpRealization.flatNat` +
  `interpFlatCallBA` fallback on 2:1 mux, 2-bit ripple vs CLA adder, 2-bit buggy CEX, and safe
  rejection. *(Note: `cecInterpRealization` uses unreduced `InterpRealization.ofUnit` over `523`
  functions / `1.1 MiB`, so invoking `.interp` via `runExec`'s `kNatLit` kernel reduction would
  take several minutes; `NativeCecInterpDemo` exercises `interpFlatCallBA` directly.)*

## Building & Running

Native host execution (Linux x86-64 / AArch64):
```bash
lake build NativeCecDemo
```

Verified QBE interpreter fallback (`LEANQBE_NATIVE_HOST=none`):
```bash
LEANQBE_NATIVE_HOST=none lake build -R CecHost NativeCecInterpDemo
```

Run both end-to-end checks:
```bash
bash check.sh
```
