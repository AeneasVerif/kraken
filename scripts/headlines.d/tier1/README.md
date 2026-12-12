# Tier-1 Attested-Observation Manifests (`scripts/headlines.d/tier1/`)

This directory holds Tier-1 (`TIER1_ATTEST_OBS`) theorem manifests audited by
[`scripts/AuditAxioms.lean`](../../AuditAxioms.lean) (`audit_axioms`) in opt-in
`--allow-attest-obs` mode. The theorems live in the separate Tier-1 Lake workspace
[`tier1/`](../../../tier1/lakefile.toml) (plus [`bv_decide_qbe/`](../../../bv_decide_qbe/)).
See [`docs/two_tier_policy.md`](../../../docs/two_tier_policy.md) for the full two-tier
architecture, non-circularity invariants, TCB caps, and package topology.

## Two-Tier Axiom Policy

- **Tier 0 (`scripts/headlines.d/*.txt`, `scripts/headlines.d/claims/**/*.txt`):**
  audited by `audit_axioms` in its default `--strict-std3` mode. Every transitive axiom must
  belong to `std3` (`propext`, `Classical.choice`, `Quot.sound`), and any `TIER1_ATTEST_OBS`
  group header is rejected fail-closed.
- **Tier 1 (this directory):** audited explicitly with
  `audit_axioms --allow-attest-obs <tier1_manifest>`. The two flags cannot be combined.

## Manifests

| Manifest | `GROUP` | Entries | Audited by |
| --- | --- | ---: | --- |
| [`tier1_core.txt`](tier1_core.txt) | `tier1_postkit_pure` | 6 | `scripts/tier1_check.sh` (every suite except `bv_decide`) |
| [`tier1_host_x64.txt`](tier1_host_x64.txt) | `tier1_host_x64` | 24 | `scripts/tier1_check.sh` on x86-64 hosts |
| [`tier1_host_arm64.txt`](tier1_host_arm64.txt) | `tier1_host_arm64` | 9 | `scripts/tier1_check.sh` on AArch64 hosts |
| [`tier1_oracle_x64.txt`](tier1_oracle_x64.txt) | `tier1_oracle_x64` | 10 | `scripts/tier1_check.sh --with-oracle` (x86-64) |
| [`tier1_oracle_arm64.txt`](tier1_oracle_arm64.txt) | `tier1_oracle_arm64` | 10 | `scripts/tier1_check.sh --with-oracle` (AArch64) |
| [`examples.txt`](examples.txt) | `tier1_examples` | 14 | `scripts/tier1_check.sh --suite examples` |
| [`sundance.txt`](sundance.txt) | `tier1_sundance` | 11 | `scripts/tier1_check.sh --suite sundance` |
| [`sundance_native_x64.txt`](sundance_native_x64.txt) | `tier1_sundance_native_x64` | 3 | `scripts/tier1_check.sh --suite sundance` (x86-64 only) |
| [`bao1x.txt`](bao1x.txt) | `bao1x` | 20 | `scripts/tier1_check.sh --suite bao1x` (x86-64 only) |
| [`bao1x_oracle_x64.txt`](bao1x_oracle_x64.txt) | `bao1x_oracle_x64` | 9 | `scripts/tier1_check.sh --suite bao1x --with-oracle` (x86-64 only) |
| [`bv_decide_qbe.txt`](bv_decide_qbe.txt) | `tier1_bv_decide_arisca` | 14 | `bv_decide_qbe/scripts/check.sh` (also `scripts/tier1_check.sh --suite bv_decide`) |

`scripts/tier1_check.sh` with no arguments runs the default `tier1` suite set (core, Bao1x,
Sundance, examples, bench); `--all` adds `bv_decide`. Each suite first runs
`lake build --wfail` for its targets inside `tier1/` and then calls
`lake env audit_axioms --allow-attest-obs` on the selected manifests.

## Manifest Syntax

```text
GROUP <suite_name> TIER1_ATTEST_OBS
<Tier1Module> <FullyQualifiedTheorem>
```

## Provenance & Isolation Checks (`--allow-attest-obs`)

For every entry in a `TIER1_ATTEST_OBS` group, `audit_axioms` verifies:

1. **Tier-0 Namespace Guard:** refuses any Tier-0 module or declaration (`LeanQbe*`, `Kraken*`,
   `Main*`, etc.; see `isTier0Module` in `AuditAxioms.lean`) fail-closed.
2. **Strict Auxiliary Observation Name:** every non-`std3` axiom in `Lean.collectAxioms` must be a
   [`LeanQbeAttest`](../../../attest/LeanQbeAttest.lean)-style `_native_obs*` or `_interp_obs*`
   auxiliary name (rejecting `_native_obs_unpinned`, `sorryAx`, compiler-trust axioms, and
   arbitrary custom axioms).
3. **Closed Kernel `Prop` Axiom:** safe (`!isUnsafe`), non-`meta`, universe-monomorphic closed
   axiom declaration whose type checks as `Prop` in `Lean.Kernel.check`.
4. **Pinned Type-Shape Provenance:**
   - `_native_obs*`: `LeanQbe.T.Native.CodeImage.Returns img pin fn abi ins obs` (defined in
     `LeanQbe.T.Native.Spec`) where `pin` is `LeanQbe.T.Amd64.Native.byteSem` (defined in
     `LeanQbe.T.Amd64.Native.ByteSem`) or `LeanQbe.T.Arm64.Native.byteSem` (defined in
     `LeanQbe.T.Arm64.Native.ByteSem`) and `fn` reduces in the kernel to a `String` literal.
   - `_interp_obs*`: `@Eq LeanQbe.T.Native.InterpCallResult
     (LeanQbe.T.Native.interpFlatNatResult fnNat fn abi ins fuel)
     (LeanQbe.T.Native.InterpCallResult.ok obs)` with `InterpCallResult` pinned to module
     `LeanQbe.T.Native.InterpVM`, `interpFlatNatResult` pinned to `LeanQbe.T.Native.InterpCodec`,
     and a kernel string-literal `fn`.
5. **Pure `<= std3` Type Closure:** every constant referenced in the observation axiom's type must
   have transitive axioms `⊆ std3` and pass `checkPurityRec` (`0` `unsafe`, `0` `meta`,
   `0` `partial`/opaque, `0` non-`Init` `@[extern]`/`@[implemented_by]`/`@[csimp]`).
