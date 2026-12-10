# Native Curve25519 256-Bit Limb Arithmetic (`examples/native_limbs`)

This directory only holds this README. The sources were moved into the `tier1/` workspace in
7f46b7284 (JIT-CONSOL-6): [NativeLimbs.lean](../../tier1/Examples/NativeLimbs.lean),
[NativeLimbsX64.lean](../../tier1/Examples/NativeLimbsX64.lean), and
[NativeLimbsArm64.lean](../../tier1/Examples/NativeLimbsArm64.lean).

- **Three kernels sharing one image** (`LeanQbe.T.Examples.Native.Curve25519Limbs`):
  `mul4x4_limbs`, `addMod25519_limbs`, and `subMod25519_limbs`. Inputs and outputs are marshaled
  as little-endian `u64` limbs in pure Lean, with no GMP.
- **`Tier1.Host.{X64,Arm64,None}`**: on Linux x86-64/AArch64 one mapped executable image serves
  all three entry points. `auditLimbsDemo` checks that exactly one image is loaded natively and
  none under `Tier1.Host.None`, where the verified interpreter is used.
- **Tactics and checks.** `native_mul4x4`, `native_add25519`, and `native_sub25519` prove concrete
  `Nat` equalities (`curve25519_mul4x4_255_193_attested`, `curve25519_mul4x4_255_65_attested`,
  `curve25519_addMod25519_wrap_attested`, `curve25519_subMod25519_borrow_attested`,
  `curve25519_mul4x4_scalar_attested`). `curve25519_wrong_mul_rejected` and
  `curve25519_noncanonical_rejected` check rejection and use only the standard three axioms.
  `auditLimbsDemo` also compares the results with Lean arithmetic on eight boundary pairs and checks
  that malformed inputs return `rc = 0`.

## Build and run

```bash
(cd tier1 && lake build --wfail NativeExamplesCore NativeExamplesX64)   # NativeExamplesArm64 on AArch64
(cd tier1 && lake lean Examples/NativeLimbsX64.lean)
(cd tier1 && lake lean Examples/NativeLimbs.lean)   # interpreter fallback (Tier1.Host.None)
```

`scripts/native_ci.sh` runs it in auto, forced-interp, W^X-denied, and host/none modes.
