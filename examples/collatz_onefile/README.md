# One-File QBE-Level Collatz Showcase (`examples/collatz_onefile`)

Self-contained single-file Lean 4 demo (`CollatzOneFile.lean`) with zero ISA or compiler-internal
imports:

1. **Specification & IR:** pure `collatzStep` / `collatzReachesOne`, `tqbe` IR `collatzCheckFn`
   (with explicit `u64` `3*n+1` overflow guard), and loop-invariant WP proof `collatzMod_ok`.
2. **Realization:** `qbe_realize collatzUnit exports ["collatz_check"]` via `QbeCompiler`
   (`Tier1.Host.QbeCompiler` in `tier1/`), compiling to Linux x86-64/AArch64 machine code or acting
   as a no-op on `host/none`.
3. **Tactic (`qbe_exec`):** runs native code, verified interpreter fallback, or zero-axiom kernel
   evaluation, proving `collatz_27`, `collatz_837799`, pure spec `collatz_6_8_reachesOne`, and
   confirming clean rejection when `fuel = 50`.

## Build & Run

```bash
# Default (.auto): native JIT on Linux x86-64/AArch64 (1 `_native_obs` axiom)
lake build --wfail
lake lean CollatzOneFile.lean

# Verified QBE interpreter fallback (1 `_interp_obs` axiom)
lake env lean -Dleanqbe.exec.policy=interp CollatzOneFile.lean

# Zero-ISA host/none build (falls back to `.interp`)
LEANQBE_NATIVE_HOST=none lake -R build --wfail
LEANQBE_NATIVE_HOST=none lake lean CollatzOneFile.lean
```

Also exercised in `scripts/native_ci.sh` (including W^X fallback and `.kernelOnly` `<= std3`
check on `collatz_27`).
