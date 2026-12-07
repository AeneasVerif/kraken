# Native Attested Collatz Showcase (`examples/native_collatz`)

Mechanism-agnostic showcase (`CollatzDemo.lean`) built on `LeanQbe.Attest.runExec`
(`attest/LeanQbeAttest.lean`) with zero ISA or `LeanQbeNative` imports:

- **`collatzProc`** (`LeanQbe.T.Examples.Native.Collatz`): arch-free verified `NativeProc`
  (`<= std3`).
- **`CollatzHost`** (`examples/_common`): registers the pre-certified host `@[native_realization]`
  on Linux x86-64/AArch64, or an empty shim under `LEANQBE_NATIVE_HOST=none`.
- **`native_collatz`**: discharges concrete `collatzReachesOne fuel n` goals (`collatz_27`,
  `collatz_837799`) with `std3` plus one `_native_obs` / `_interp_obs` axiom;
  `collatz_27_fuel50_rejected` verifies clean rejection (`0` extra axioms).

## Build & Run

```bash
# Default (.auto): native JIT on Linux x86-64/AArch64
lake build --wfail
lake lean CollatzDemo.lean

# Forced verified interpreter
lake env lean -Dleanqbe.exec.policy=interp CollatzDemo.lean

# Zero-ISA host/none build (no native realization loaded)
LEANQBE_NATIVE_HOST=none lake -R build --wfail
LEANQBE_NATIVE_HOST=none lake lean CollatzDemo.lean
```

Also exercised in `scripts/native_ci.sh` (native, `.interp`, W^X fallback, 64 KiB page check, and
`.kernelOnly` `<= std3` on `collatz_27`).
