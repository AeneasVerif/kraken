# One-File QBE-Level Collatz Showcase (`examples/collatz_onefile`)

A single Lean file, [CollatzOneFile.lean](CollatzOneFile.lean) (315 lines), that goes from a pure
specification to a theorem proved by running verified machine code. It imports no ISA or
compiler internals; code generation comes from the `QbeCompiler` library declared in
[lakefile.lean](lakefile.lean).

1. **Specification and IR.** Pure `collatzStep` / `collatzReachesOne`, the `tqbe` IR function
   `collatzCheckFn` (with an explicit `u64` overflow guard on `3*n+1`), its loop-invariant WP
   proof, and `collatzMod_ok : ModuleOk collatzEnv collatzMod`. `collatzUnit`, `collatz_callSpec`
   and `collatzProc` package it as a `QbeUnit` / `NativeProc`.
2. **Realization.** `qbe_realize collatzUnit exports ["collatz_check"]`. The lakefile's
   `QbeCompiler` library re-exports `Tier1.Host.QbeCompiler.{X64,Arm64,None}` from
   `tier1/host/{x64,arm64,none}/`, chosen by `LEANQBE_NATIVE_HOST` (`none`, `x64`, `arm64`) or
   else by the build platform (Linux x86-64 / AArch64; anything else gets `none`, under which
   `qbe_realize` registers nothing).
3. **Tactic.** The file defines `qbe_exec`, which runs the procedure natively, in the verified
   interpreter, or in the kernel, depending on `leanqbe.exec.policy` (`auto`, `native`, `interp`,
   `kernel`). It proves `collatz_27` (`collatzReachesOne 200 27`) and `collatz_837799`
   (`collatzReachesOne 600 837799`). `collatz_6_8_reachesOne` is proved by `simp` alone. A
   `fail_if_success` example checks that `fuel = 50` is rejected for `n = 27`.

## Build and run

Run these from `examples/collatz_onefile`:

```bash
# Default policy (auto): native code on Linux x86-64/AArch64, one `_native_obs` axiom
lake build --wfail
lake lean CollatzOneFile.lean

# Verified interpreter: one `_interp_obs` axiom
lake env lean -Dleanqbe.exec.policy=interp CollatzOneFile.lean

# Zero-ISA host/none build (falls back to the interpreter)
LEANQBE_NATIVE_HOST=none lake -R build --wfail
LEANQBE_NATIVE_HOST=none lake lean CollatzOneFile.lean
```

Step 8 of `scripts/native_ci.sh` runs this example in the auto, interp, W^X-denied
(`MemoryDenyWriteExecute=yes`), kernel, and host/none modes. In kernel mode it checks that
`collatz_27` depends only on `propext`, `Classical.choice`, and `Quot.sound`.
