# Native Binary LRAT Proof Checker Showcase (`examples/native_lrat`)

Mechanism-agnostic showcase (`LratDemo.lean`) verifying Binary LRAT (`RUP + RAT + deletion`)
unsatisfiability certificates through `LeanQbe.Attest.runExec` with zero ISA or `LeanQbeNative`
imports:

- **`lratProc`** (`LeanQbe.T.Examples.Native.LratBytes`): arch-free verified `NativeProc`
  (`<= std3`) with length-only kernel domain checks.
- **`LratHost`** (`examples/_common`): registers the host `@[native_realization]` on Linux
  x86-64/AArch64, or an empty shim under `LEANQBE_NATIVE_HOST=none`.
- **Tactic & theorems:** `native_lrat_unsat` proves `rup_del_unsat` (`'a'` RUP + `'d'` deletion),
  genuine non-RUP RAT `non_rup_rat_bytes_unsat`, and `nvRatCnf_unsat_attested`, while
  `invalid_rup_rejected` and `omitted_rat_hint_rejected` verify clean rejection (`0` extra axioms).

## Build & Run

```bash
# Default (.auto): native JIT on Linux x86-64/AArch64
lake build --wfail
lake lean LratDemo.lean

# Forced verified interpreter
lake env lean -Dleanqbe.exec.policy=interp LratDemo.lean

# Zero-ISA host/none build
LEANQBE_NATIVE_HOST=none lake -R build --wfail
LEANQBE_NATIVE_HOST=none lake lean LratDemo.lean
```

Also exercised across native, `.interp`, W^X fallback, 64 KiB page check, and `host/none` in
`scripts/native_ci.sh`.
