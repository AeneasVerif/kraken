# Native In-Process Combinational CEC (`examples/native_cec`)

Self-contained Lean 4 showcase demonstrating verified **in-process Combinational Equivalence
Checking (CEC)** via `LeanQbe.Attest.runExec` over `cecProc` (`LeanQbe.T.Examples.Native.CecProc`,
`520` verified C0 functions: Kissat 4.0.4 + Kitten + Bitblast Core + CEC v2 Core).

## Architecture

- **`CecHost`** (`examples/_common`, `host/{x64,arm64,none}`): selects the host `@[native_realization]`
  (`cecRealX64` on Linux x86-64, `cecRealArm64` on Linux AArch64, or empty shim on `none`).
- **`NativeCecDemo.lean`**: defines pure-Lean AIG circuit builders and the `native_cec_equiv` /
  `native_cec_nonequiv` tactics, proving:
  1. `mux_andor_eq_xor` & `mux_swap_polarity`: mux algebraic identities.
  2. `ripple4_eq_cla4`: 4-bit Ripple-Carry Adder vs 4-bit Carry-Lookahead Adder equivalence.
  3. `buggy_adder_rejected` & `ripple4_ne_buggy4`: counterexample rejection & formal
     `CombPairNonEquiv` witness (`rc = 10#64` SAT).
- **`FastBvMiter.lean`**: kernel-fast verified `BvExpr` / `CombCircuit` → `CEC2` wire-bytes
  reflection engine (`Trie4` + `packWordsRev`, `fastBvMiterSized_spec`,
  `cecProveBvEquivOfFast`, `cecProveBvNonEquivOfFast`) with `0` extra axioms and `0` `unsafe`.
- **`NativeCecCircuitDemo.lean`**: wires `LeanQbe.T.Examples.Native.CecCircuit` directly into
  `LeanQbe.Attest.runExec` via `native_bv_equiv`, `native_bv_nonequiv`, and `native_elab_equiv`,
  proving at native host speed (`mechanism = .native .x86_64`, `loadedImages = 1`):
  1. `ripple16_eq_cla16`: 16-bit Ripple-Carry Adder vs Kogge-Stone Carry-Lookahead Adder.
  2. `sub8_eq_twos8`: 8-bit Subtraction vs Two's-Complement Adder identity `a + (~b + 1)`.
  3. `mul4_shiftAdd_eq_array`: 4×4 Shift-and-Add vs 3:2 CSA Array Multiplier.
  4. `elab_add2_eq`: combinational `ElabNetlist` gate-level equivalence (`evalNetlistOut`).
  5. `buggy8_rejected` & `good8_ne_buggy8`: negative rejection (`0` axioms) & certified SAT
     counterexample (`rc = 10#64`, `piMask = 0x0808`) on a carry-broken 8-bit adder.
- **`CecFdHost`** (`examples/_common`, `host/{x64,arm64,none}`): selects the `541`-function
  `CecFrontDoorProc` host `@[native_realization]` (`cecFdRealX64` on Linux x86-64,
  `cecFdRealArm64` on Linux AArch64, or empty shim on `none`).
- **`NativeCecFdDemo.lean`**: runs `LeanQbe.T.Examples.Native.CecFrontDoorProc` (`541` fns,
  `cec_fd_check_bytes`) under `leanqbe.exec.policy = "nativeOnly"` against `CecFdHost`
  (`mechanism = .native .x86_64`, `loadedImages = 1`), proving:
  1. `mux_evalComb_eq` & `combNv_evalComb_eq`: `L = 0` combinational `AigerSeq.evalComb`
     equivalence (`2:1` mux + `FullNv` `combGoldBs`/`combImplBs`).
  2. `seqNv_traceEquiv` & `lat_traceEquiv`: `L = 1` and `L = 2/3` `RMAP1` sequential
     `TraceEquiv`.
  3. `combNv_stepSat`, `combNv_miterNonEquiv` & `ne_equiv_rejected`: `rc = 10#64`
     `MiterNonEquiv` counterexample and `0`-axiom negative rejection.
- **`NativeCecInterpDemo.lean`**: fast `host/none` (`LEANQBE_NATIVE_HOST=none`) verification of the
  `attest` registry + live `520`-function `decodeFlatModule cecInterpRealization.flatNat` +
  `interpFlatCallBA` fallback on 2:1 mux, 2-bit ripple vs CLA adder, 2-bit buggy CEX, and safe
  rejection. *(Note: `cecInterpRealization` uses unreduced `InterpRealization.ofUnit` over `520`
  functions / `~1.1 MiB`, so invoking `.interp` via `runExec`'s `kNatLit` kernel reduction would
  take several minutes; `NativeCecInterpDemo` exercises `interpFlatCallBA` directly. Known bug on
  `HEAD`: `NativeCecInterpDemo.lean:138` still checks `fm.fns.size == 523` from before the Kissat
  function trim and needs updating to `520`.)*

## Building & Running

Native host execution (Linux x86-64 / AArch64):
```bash
lake build NativeCecDemo NativeCecCircuitDemo NativeCecFdDemo
```

Verified QBE interpreter fallback (`LEANQBE_NATIVE_HOST=none`):
```bash
LEANQBE_NATIVE_HOST=none lake build -R CecHost CecFdHost NativeCecInterpDemo
```

Run both end-to-end checks:
```bash
bash check.sh
```
