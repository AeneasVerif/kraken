# Native Curve25519 256-Bit Limb Arithmetic (`examples/native_limbs`)

Consolidated into the unified `tier1/` workspace ([NativeLimbs.lean](../../tier1/Examples/NativeLimbs.lean),
[NativeLimbsX64.lean](../../tier1/Examples/NativeLimbsX64.lean),
[NativeLimbsArm64.lean](../../tier1/Examples/NativeLimbsArm64.lean)):

- **Three shared-image kernels** (`LeanQbe.T.Examples.Native.Curve25519Limbs`): `mul4x4_limbs`,
  `addMod25519_limbs`, and `subMod25519_limbs`, using pure Lean `SizedBytes` little-endian `u64`
  marshaling (`0` GMP `mpz_t` assumptions).
- **`Tier1.Host.{X64,Arm64,None}`**: loads one shared `mmap`ped executable image serving all three
  entry points on Linux x86-64/AArch64, or falls back to `.interp` under `Tier1.Host.None`.
- **Tactics & checks:** `native_mul4x4`, `native_add25519`, and `native_sub25519` prove concrete
  `Nat` equalities (`curve25519_mul4x4_255_193_attested`, `curve25519_addMod25519_wrap_attested`,
  `curve25519_subMod25519_borrow_attested`, etc.), verify negative rejections (`0` extra axioms),
  and run a boundary differential matrix.

## Build & Run

```bash
(cd tier1 && lake build --wfail NativeExamplesCore NativeExamplesX64)
(cd tier1 && lake lean Examples/NativeLimbsX64.lean)
(cd tier1 && lake lean Examples/NativeLimbs.lean)  # zero-ISA .interp fallback
```

Also exercised across native, `.interp`, W^X fallback, and `host/none` in `scripts/native_ci.sh`.
