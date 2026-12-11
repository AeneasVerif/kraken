# BoringSSL P-384 AArch64 Assembly Verification

Functional-correctness verification in Kraken backed by Mathlib (`ZMod`,
`WeierstrassCurve`, `WeierstrassCurve.Affine.Point`, `WeierstrassCurve.Jacobian.Point`)
covering all **20** functions (14 exported AAPCS64 entry points + 6 internal
register-passing helpers) and read-only constant tables (`.Lone_mont`, `.LordC`,
`.LordK`) in BoringSSL's `p384-armv8-asm-linux.s` (from
https://boringssl-review.googlesource.com/c/boringssl/+/107008, commit
`dc47c8b6628ab948d92f8d2526efd49d2dcd6257`).

This directory is kept as an isolated Lake sub-workspace
(`examples/p384_aarch64/lakefile.toml`) so that core `Kraken` remains Mathlib-free.

## Where to Start Reading

If you are auditing or exploring the verification, these are the key files to read first:

1. **Top-level linked theorems — `P384AArch64/Linked.lean`**
   Instantiates all **26** top-level `CallSpec fullProg` theorems directly on the full
   parsed assembly file (`P384AArch64/asm/p384-armv8-asm-linux.s`), with all callees,
   internal labels, and read-only data (`fullRodata` / `fullRodata_eq`) linked together.
   All 9 exported field and scalar functions are proved with universal aliasing
   preconditions (covering disjoint, in-place, and identical-input calls in a single
   theorem), and all 3 point operations cover every aliasing mode (2 for `point_double`,
   2 for `point_add_affine`, 5 for `point_add`).
2. **Axiom audit — `check_axioms.lean`**
   Runs `#print axioms` on all **29** audited theorems (`fullRodata_eq`, all 26 linked
   top-level `CallSpec fullProg` theorems across all 20 functions, and the two table
   selection representation lifts `select1_jac_rep` and `select1_aff_rep`).
3. **Mathematical & cryptographic specifications**
   - `P384AArch64/FieldSpec.lean` — P-384 prime `p`, Montgomery factor `R = 2^384`,
     `Fp = ZMod p`, group order `n`, `Fq = ZMod n`, and 6-limb representation
     (`Limbs6`, `Limbs6.Canonical`, `Limbs6.CanonicalOrd`, `toFp`, `toFpMont`, `toFqMont`).
   - `P384AArch64/MontSpec.lean` & `P384AArch64/OrdSpec.lean` — Word-by-word Montgomery
     reduction identities for `p` and `n` (`LordCAt`, `LordKAt`, `OrdConstsAt`).
   - `P384AArch64/CurveSpec.lean` & `P384AArch64/EccAlgebra.lean` — Short Weierstrass
     curve $y^2 = x^3 - 3x + b$ over `Fp`, nonsingularity (`isUnit_curve_Δ`),
     `AffineRep` / `JacobianRep` (`RawAffinePoint`, `RawJacobianPoint`), and algebraic
     correctness of the complete Jacobian doubling, mixed-addition, and general-addition
     formulas.
4. **Memory predicates & calling conventions — `P384AArch64/Mem.lean`**
   - Separation predicates for 6-limb field elements (`Limbs6At`), points (`AffAt`,
     `JacAt`), and `.Lone_mont` (`LONE_montAt`).
   - `FullRet` extends Kraken's `AAPCS64.Ret` with callee-saved SIMD register
     preservation (`SavedVRegs` for `v8..v15`).
   - Internal register-passing conventions (`RegLimbs`, `AltLimbs`, `ArgLimbs`,
     `SavedAddSub`, `SavedMul`, `SavedSqr`) for the 6 `__ecp_nistz384_*` helpers.
5. **Assembly ingestion — `P384AArch64/AsmFull.lean`**
   Parses `P384AArch64/asm/p384-armv8-asm-linux.s` into `P384AArch64.Asm.fullProg`, which
   `Linked.lean` checks against the `.rodata` header + 20 function slices via kernel
   definitional equality `fullProg_eq_concat : fullProg = concatProg := rfl`.

## Building and Checking Axioms

From `examples/p384_aarch64/`:

```bash
lake exe cache get   # optional: fetch prebuilt Mathlib oleans
lake build
lake env lean check_axioms.lean
```

## Verified Scope (20 / 20 Functions, 26 Modules, 29 Audited Theorems)

| Area | Modules | Functions | Linked / Audited Theorems (`check_axioms.lean`) |
| --- | --- | ---: | --- |
| Foundation & Infrastructure | `P384AArch64`, `FieldSpec`, `CurveSpec`, `AsmFull`, `Asm`, `Mem`, `FragTactics`, `InstrRules`, `CommonFrags` | — | Foundation specs & AArch64 symbolic execution rules |
| Field Add/Sub/Neg/Double/Halve | `FieldAddSub` | 9 | 4 internal (`__ecp_nistz384_{add_to,sub_from,sub_morf,div_by_2}`) + 5 exported (`ecp_nistz384_{neg,div_by_2,mul_by_2,mul_by_3,sub}`, universal aliasing) |
| Field Montgomery Mul/Sqr | `MontSpec`, `MontRed`, `FieldMulMont`, `FieldSqrMont` | 4 | 2 internal (`__ecp_nistz384_{mul,sqr}_mont`) + 2 exported (`ecp_nistz384_{mul,sqr}_mont`, universal aliasing) |
| Scalar (`mod n`) Montgomery Mul/Sqr | `OrdSpec`, `OrdRed`, `OrdMulMont`, `OrdSqrMont` | 2 | 2 exported (`ecp_nistz384_ord_{mul,sqr}_mont`, universal aliasing; loop induction over `1 ≤ rep < 2^64` for `ord_sqr_mont`) |
| Constant-Time NEON Table Selection | `SelectW5`, `SelectW6` | 2 | 2 exported (`ecp_nistz384_select_{w5,w6}`) + 2 rep lifts (`select1_jac_rep`, `select1_aff_rep`) |
| EC Point Operations | `EccAlgebra`, `PointCommon`, `PointDouble`, `PointAddAffine`, `PointAdd` | 3 | 9 exported (`point_double` × 2, `point_add_affine` × 2, `point_add` × 5 aliasing modes) |
| **Linked**: Full Assembly | `Linked` | **20** | **29** total (`fullRodata_eq` + 26 linked `CallSpec fullProg` specs + 2 rep lifts) |

All 29 theorems in `check_axioms.lean` depend strictly on Lean's standard axioms
(`[propext, Classical.choice, Quot.sound]`), with zero `sorry`, custom `axiom`, `admit`,
`bv_decide` (`Lean.ofReduceBool`), `native_decide`, or `unsafe` in any proof term or
specification (compile-time assembly slicing in `P384AArch64/AsmFull.lean` uses an
internal `@[implemented_by]` elaborator helper, checked by kernel `rfl` in `Linked.lean`).

## Assumptions & Caveats

1. **Preprocessed assembly input (no PAC/BTI):** `P384AArch64/asm/p384-armv8-asm-linux.s`
   is the C-preprocessed output of BoringSSL's `gen/bcm/p384-armv8-asm-linux.S` for Linux
   AArch64 ELF without branch protection (`AARCH64_SIGN_LINK_REGISTER`,
   `AARCH64_VALIDATE_LINK_REGISTER`, and `AARCH64_VALID_CALL_TARGET` expanded to empty).
2. **Primality parameterization:** No custom axioms are introduced; `Field Fp` and
   `AddCommGroup JacobianPoint` are parameterized over Mathlib's `[Fact p.Prime]` (and
   `[Fact n.Prime]` for `Field Fq`).
3. **Read-only data & stack alignment:** PC-relative `adr` loads from `.rodata`
   (`.Lone_mont`, `.LordC`, `.LordK`) are modeled in `dmem` via `fullRodata` (and checked
   against the `.quad` directives in `fullProg` via `fullRodata_eq`). AAPCS64 entry
   preconditions require 16-byte stack alignment (`AAPCS64.Call`).
4. **Mixed-addition contract:** `ecp_nistz384_point_add_affine_linked` (and its in-place
   variant) carries `P = Q.toJacobian → P = 0 ∨ P + P = 0`, matching BoringSSL's
   `p384-nistz.h` precondition that `a` and `b` must not represent the same non-infinity
   point.
5. **Toolchain:** Configured to match Kraken's `lean-toolchain` (`nightly-2026-09-21`)
   and `examples/p384/lakefile.toml`'s `mathlib` pin.

## License

Lean verification files in this directory are licensed under the repository's MIT License
(`../../LICENSE`). The BoringSSL assembly file `P384AArch64/asm/p384-armv8-asm-linux.s`
is licensed under the Apache License, Version 2.0 (see `LICENSE.boringssl`).
