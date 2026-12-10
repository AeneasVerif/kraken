# Native Attested Collatz Showcase (`examples/native_collatz`)

This directory only holds this README. The sources were moved into the `tier1/` workspace in
7f46b7284 (JIT-CONSOL-6): [NativeCollatz.lean](../../tier1/Examples/NativeCollatz.lean),
[NativeCollatzX64.lean](../../tier1/Examples/NativeCollatzX64.lean), and
[NativeCollatzArm64.lean](../../tier1/Examples/NativeCollatzArm64.lean).

- **`collatzProc`** (`LeanQbe.T.Examples.Native.Collatz`): an arch-free verified `NativeProc`.
- **`Tier1.Host.{X64,Arm64,None}`**: static host `@[native_realization]` bundles. The arch-free file
  imports `Tier1.Host.None`, so it runs through the verified interpreter.
- **`native_collatz`** (defined in `NativeCollatz.lean`, via `LeanQbe.Attest.runExec`) closes
  concrete `collatzReachesOne fuel n` goals: `collatz_27` (`collatzReachesOne 200 27`) and
  `collatz_837799` (`collatzReachesOne 1000 837799`). Each proof uses the standard three axioms plus
  one `_native_obs` or `_interp_obs` axiom. `collatz_27_fuel50_rejected` checks that the tactic fails
  for `fuel = 50`. `auditCollatzDemo` checks the axioms and the number of loaded images.

## Build and run

```bash
(cd tier1 && lake build --wfail NativeExamplesCore NativeExamplesX64)   # NativeExamplesArm64 on AArch64
(cd tier1 && lake lean Examples/NativeCollatzX64.lean)
(cd tier1 && lake lean Examples/NativeCollatz.lean)   # interpreter fallback (Tier1.Host.None)
```

`scripts/native_ci.sh` runs it in auto, forced-interp, W^X-denied, and host/none modes. It also runs
it under the 64 KiB page-size check and checks in kernel mode that `collatz_27` depends only on the
standard three axioms.
