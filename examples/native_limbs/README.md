# Native Curve25519 256-Bit Limb Arithmetic (`examples/native_limbs`)

Mechanism-agnostic showcase (`Curve25519LimbsDemo.lean`) executing verified 256-bit Curve25519
limb kernels through `LeanQbe.Attest.runExec` with zero ISA or `LeanQbeNative` imports:

- **Three shared-image kernels** (`LeanQbe.T.Examples.Native.Curve25519Limbs`): `mul4x4_limbs`,
  `addMod25519_limbs`, and `subMod25519_limbs`, using pure Lean `SizedBytes` little-endian `u64`
  marshaling (`0` GMP `mpz_t` assumptions).
- **`LimbsHost`** (`examples/_common`): loads one shared `mmap`ped executable image serving all
  three entry points on Linux x86-64/AArch64, or falls back to `.interp` on `host/none`.
- **Tactics & checks:** `native_mul4x4`, `native_add25519`, and `native_sub25519` prove concrete
  `Nat` equalities (`curve25519_mul4x4_255_193_attested`, `curve25519_addMod25519_wrap_attested`,
  `curve25519_subMod25519_borrow_attested`, etc.), verify negative rejections (`0` extra axioms),
  and run a boundary differential matrix.

## Build & Run

```bash
# Default (.auto): single shared native mmap image on Linux x86-64/AArch64
lake build --wfail
lake lean Curve25519LimbsDemo.lean

# Forced verified interpreter
lake env lean -Dleanqbe.exec.policy=interp Curve25519LimbsDemo.lean

# Zero-ISA host/none build (0 loaded images)
LEANQBE_NATIVE_HOST=none lake -R build --wfail
LEANQBE_NATIVE_HOST=none lake lean Curve25519LimbsDemo.lean
```

Also exercised across native, `.interp`, W^X fallback, and `host/none` in `scripts/native_ci.sh`.
