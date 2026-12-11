# Native Binary LRAT Proof Checker Showcase (`examples/native_lrat`)

This directory only holds this README. The sources were moved into the `tier1/` workspace in
6d74bb1e2 (JIT-CONSOL-7): [NativeLrat.lean](../../tier1/Examples/NativeLrat.lean),
[NativeLratX64.lean](../../tier1/Examples/NativeLratX64.lean), and
[NativeLratArm64.lean](../../tier1/Examples/NativeLratArm64.lean).

- **`lratProc`** (`LeanQbe.T.Examples.Native.LratBytes`): an arch-free verified `NativeProc`.
- **`Tier1.Host.{X64,Arm64,None}`**: static host `@[native_realization]` bundles. The arch-free file
  imports `Tier1.Host.None`, so it runs through the verified interpreter.
- **Tactic and theorems.** `native_lrat_unsat` proves `rup_del_unsat` (RUP additions plus a
  deletion), `non_rup_rat_bytes_unsat` (a RAT step that is not RUP), and
  `nvRatCnf_unsat_attested`. `invalid_rup_rejected` and `omitted_rat_hint_rejected` check that bad
  proofs are rejected. `auditLratDemo` checks the axioms of each theorem.

## Build and run

```bash
(cd tier1 && lake build --wfail NativeLrat NativeExamplesX64)   # NativeExamplesArm64 on AArch64
(cd tier1 && lake lean Examples/NativeLratX64.lean)
(cd tier1 && lake lean Examples/NativeLrat.lean)   # interpreter fallback (Tier1.Host.None)
```

`scripts/native_ci.sh` runs it in auto, forced-interp, W^X-denied, and host/none modes, and under the
64 KiB page-size check. See [docs/two_tier_policy.md](../../docs/two_tier_policy.md) for the
two-tier non-circularity policy.
