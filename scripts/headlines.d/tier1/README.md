# Tier-1 Attested-Observation Manifests (`scripts/headlines.d/tier1/`)

This directory holds Tier-1 (`TIER1_ATTEST_OBS`) theorem manifests audited by
[`scripts/AuditAxioms.lean`](../../AuditAxioms.lean) in opt-in `--allow-attest-obs` mode.
See [`docs/two_tier_policy.md`](../../../docs/two_tier_policy.md) for the complete two-tier
architecture, concentric non-circularity invariants, TCB caps, and package topology.

## Two-Tier Axiom Policy

- **Tier 0 (`scripts/headlines.d/*.txt`, `scripts/headlines.d/claims/**/*.txt`):**
  Audited with `audit_axioms --strict-std3 <manifest>` (the unconditional default).
  Every transitive axiom must belong to `std3` (`propext`, `Classical.choice`, `Quot.sound`),
  and any `TIER1_ATTEST_OBS` manifest header is rejected fail-closed.
- **Tier 1 (`scripts/headlines.d/tier1/`):**
  Audited explicitly with `audit_axioms --allow-attest-obs <tier1_manifest>`.

## Manifest Syntax

```text
GROUP <suite_name> TIER1_ATTEST_OBS
<Tier1Module> <FullyQualifiedTheorem>
```

## Provenance & Isolation Checks (`--allow-attest-obs`)

For every entry in a `TIER1_ATTEST_OBS` group, `audit_axioms` verifies:

1. **Tier-0 Namespace Guard:** Refuses any Tier-0 module or declaration (`LeanQbe*`, `Kraken*`,
   `Main*`, etc.) fail-closed.
2. **Strict Auxiliary Observation Name:** Every non-`std3` axiom in `Lean.collectAxioms` must be a
   [`LeanQbeAttest`](../../../attest/LeanQbeAttest.lean)-style `_native_obs*` or `_interp_obs*`
   auxiliary name (rejecting `_native_obs_unpinned`, `sorryAx`, compiler-trust axioms, and
   arbitrary custom axioms).
3. **Closed Kernel `Prop` Axiom:** Safe (`!isUnsafe`), non-`meta`, universe-monomorphic closed
   axiom declaration whose type checks as `Prop` in `Lean.Kernel.check`.
4. **Pinned Type-Shape Provenance:**
   - `_native_obs*`: `LeanQbe.T.Native.CodeImage.Returns img pin fn abi ins obs` (defined in
     `LeanQbe.T.Native.Spec`) where `pin` is `LeanQbe.T.Amd64.Native.byteSem` (defined in
     `LeanQbe.T.Amd64.Native.ByteSem`) or `LeanQbe.T.Arm64.Native.byteSem` (defined in
     `LeanQbe.T.Arm64.Native.ByteSem`) and `fn` reduces in the kernel to a `String` literal.
   - `_interp_obs*`: `@Eq LeanQbe.T.Native.InterpCallResult
     (LeanQbe.T.Native.interpFlatNatResult fnNat fn abi ins fuel)
     (LeanQbe.T.Native.InterpCallResult.ok obs)` with module-pinned `InterpVM` / `InterpCodec`
     constants and kernel string-literal `fn`.
5. **Pure `<= std3` Type Closure:** Every constant referenced in the observation axiom's type must
   have transitive axioms `⊆ std3` and pass `checkPurityRec` (`0` `unsafe`, `0` `meta`,
   `0` `partial`/opaque, `0` non-`Init` `@[extern]`/`@[implemented_by]`/`@[csimp]`).
