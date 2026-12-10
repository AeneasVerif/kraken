# Native Binary LRAT Proof Checker Showcase (`examples/native_lrat`)

Consolidated into the unified `tier1/` workspace ([NativeLrat.lean](../../tier1/Examples/NativeLrat.lean),
[NativeLratX64.lean](../../tier1/Examples/NativeLratX64.lean),
[NativeLratArm64.lean](../../tier1/Examples/NativeLratArm64.lean)):

- **`lratProc`** (`LeanQbe.T.Examples.Native.LratBytes`): arch-free verified `NativeProc`
  (`<= std3`) with length-only kernel domain checks.
- **`Tier1.Host.{X64,Arm64,None}`**: static host `@[native_realization]` bundles.
- **Tactic & theorems:** `native_lrat_unsat` proves `rup_del_unsat` (`'a'` RUP + `'d'` deletion),
  genuine non-RUP RAT `non_rup_rat_bytes_unsat`, and `nvRatCnf_unsat_attested`, while
  `invalid_rup_rejected` and `omitted_rat_hint_rejected` verify clean rejection (`0` extra axioms).

## Build & Run

```bash
(cd tier1 && lake build --wfail NativeLrat NativeExamplesX64)
(cd tier1 && lake lean Examples/NativeLratX64.lean)
(cd tier1 && lake lean Examples/NativeLrat.lean)  # zero-ISA .interp fallback
```

Also exercised across native, `.interp`, W^X fallback, 64 KiB page check, and `host/none` in
`scripts/native_ci.sh`. See [docs/two_tier_policy.md](../../docs/two_tier_policy.md) for the
two-tier non-circularity policy.
