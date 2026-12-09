# Native Attested Collatz Showcase (`examples/native_collatz`)

Consolidated into the unified `tier1/` workspace ([NativeCollatz.lean](../../tier1/Examples/NativeCollatz.lean),
[NativeCollatzX64.lean](../../tier1/Examples/NativeCollatzX64.lean),
[NativeCollatzArm64.lean](../../tier1/Examples/NativeCollatzArm64.lean)):

- **`collatzProc`** (`LeanQbe.T.Examples.Native.Collatz`): arch-free verified `NativeProc` (`<= std3`).
- **`Tier1.Host.{X64,Arm64,None}`**: static host `@[native_realization]` bundles.
- **`native_collatz`**: discharges concrete `collatzReachesOne fuel n` goals (`collatz_27`,
  `collatz_837799`) with `std3` plus one `_native_obs` / `_interp_obs` axiom;
  `collatz_27_fuel50_rejected` verifies clean rejection (`0` extra axioms).

## Build & Run

```bash
(cd tier1 && lake build --wfail NativeExamplesCore NativeExamplesX64)
(cd tier1 && lake lean Examples/NativeCollatzX64.lean)
(cd tier1 && lake lean Examples/NativeCollatz.lean)  # zero-ISA .interp fallback
```

Also exercised in `scripts/native_ci.sh` (native, `.interp`, W^X fallback, 64 KiB page check, and
`.kernelOnly` `<= std3` on `collatz_27`).
