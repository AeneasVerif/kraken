# BoringSSL P-384 x86-64 Assembly Verification

Functional-correctness verification in Kraken backed by Mathlib (`ZMod`,
`WeierstrassCurve`, `WeierstrassCurve.Affine.Point`, `WeierstrassCurve.Jacobian.Point`)
covering all **31** functions and read-only constant tables in BoringSSL's
`p384-x86_64-asm-linux.s` (from
https://boringssl-review.googlesource.com/c/boringssl/+/107008, commit
`541effaa9f6e9de02e7bbc455e3aecc34b6aa5e9`).

This directory is kept as an isolated Lake sub-workspace (`examples/p384/lakefile.toml`) so
that core `Kraken` remains Mathlib-free.

## Where to Start Reading

If you are auditing or exploring the verification, these are the key files to read first:

1. **Top-level linked theorems — `P384/Linked.lean`**
   Instantiates all **52** top-level `CallSpec fullProg` theorems directly on the full parsed
   assembly file (`P384/asm/p384-x86_64-asm-linux.s`), with all callees, internal labels, and
   read-only data (`fullRodata` / `fullRodata_eq`) linked together.
2. **Axiom audit — `check_axioms.lean`**
   Lists and runs `#print axioms` on all **145** audited theorems (the 52 linked top-level
   specs, `fullRodata_eq`, mathematical foundation lemmas, and modular specs).
3. **Mathematical & cryptographic specifications**
   - `P384/FieldSpec.lean` — P-384 prime `p`, Montgomery factor `R = 2^384`, `Fp = ZMod p`, and
     6-limb representation (`Limbs6`, `Limbs6.Canonical`, `toFp`, `toFpMont`).
   - `P384/OrdSpec.lean` — Group order `n`, `Fq = ZMod n`, and scalar Montgomery spec.
   - `P384/CurveSpec.lean` — Short Weierstrass curve $y^2 = x^3 - 3x + b$ over `Fp`,
     nonsingularity (`isUnit_curve_Δ`), and `AffineRep` / `JacobianRep` (`RawAffinePoint`,
     `RawJacobianPoint`).
4. **Memory predicates & calling conventions — `P384/Mem.lean`**
   - Separation predicates for 6-limb field elements (`Limbs6At`), points (`AffAt`, `JacAt`),
     and rodata tables (`LpolyAt`, `LONE_montAt`, `LordAt`, `LOne128At`, `LTwo128At`).
   - `P384.InternalCC` for BoringSSL's internal register-passing helpers
     (`__ecp_nistz384_*`), complementing Kraken's `SysV` calling convention used by all
     exported `ecp_nistz384_*` entry points.
5. **Assembly ingestion — `P384/AsmFull.lean`**
   Parses `P384/asm/p384-x86_64-asm-linux.s` into `P384.Asm.fullProg`, which `Linked.lean`
   checks against the 31 function slices + rodata header via `fullProg_eq_concat : fullProg = concatProg := rfl`.

## Building and Checking Axioms

From `examples/p384/`:

```bash
lake build
lake env lean check_axioms.lean
```

## Verified Scope (31 / 31 Functions, 47 Modules, 145 Audited Theorems)

| Chunk | Modules | Functions | Audited Theorems (`check_axioms.lean`) |
| --- | --- | ---: | --- |
| Foundation | `FieldSpec`, `CurveSpec`, `AsmFull`, `Asm`, `Mem`, `InstrRules` | — | 5 (`p_formula`, `R_mul_R_inv_{p,n}`, `isUnit_curve_Δ`, `zero_zero_not_on_curve`) |
| **A**: Leaf Field Add/Sub/Neg/Double | `FieldAddSub` | 9 | 16 `CallSpec`s (`ecp_nistz384_neg`, `__ecp_nistz384_{mul_by_2,add_to,sub_from,sub}{q,x}`) |
| **B**: Field Montgomery Mul/Sqr | `AsmB`, `Mont{Spec,InstrRules,Sep,SysV,Epilogue,Red,MulAccAdx,MulAccNohw}`, `SqrMont{ADXSq,NohwP1,NohwSq}`, `FieldMontCommon`, `Field{Mul,Sqr}Mont{ADX,Nohw}` | 8 | 4 `body_core` + 18 `CallSpec`s (`__ecp_nistz384_{mul,sqr}_mont{q,x}`, `ecp_nistz384_{mul,sqr}_mont_{nohw,adx}`, all 5 aliasing modes for mul) |
| **C**: Scalar (`mod n`) Montgomery Mul/Sqr | `AsmC`, `Ord{Spec,InstrRules,Red,Epilogue,MulAcc}`, `OrdMontCommon`, `Ord{Mul,Sqr}Mont{ADX,Nohw}` | 4 | 4 `core` + 14 `CallSpec`s (`ecp_nistz384_ord_{mul,sqr}_mont_{nohw,adx}`, all 5 aliasing modes for mul, loop induction over `1 ≤ rep < 2^64` for sqr) |
| **D**: Constant-Time Table Selection | `AsmD`, `AvxRules`, `SelectW5`, `SelectW6` | 4 | 2 rep + 4 `CallSpec`s (`ecp_nistz384_select_w{5,6}_{nohw,avx2}`) |
| **E**: EC Point Operations | `AsmE`, `EccAlgebra`, `PointCommon`, `PointDouble`, `PointAddAffine`, `PointAddProceed`, `PointAdd` | 6 | 5 algebra + 2 `core` + 18 `CallSpec`s (`ecp_nistz384_point_{double,add_affine,add}_{nohw,adx}`, including all 3 branches past `.byte 0x3e` and all 5 aliasing modes for `point_add`) |
| **Linked**: Full Assembly | `Linked` | 31 | 53 (`fullRodata_eq` + 52 top-level `CallSpec fullProg` specs on the full parsed `p384-x86_64-asm-linux.s`) |

All 145 theorems in `check_axioms.lean` depend strictly on Lean's standard axioms
(`[propext, Classical.choice, Quot.sound]`, or `[propext]` for `P384.p_formula`), with zero
`sorry`, custom `axiom`, `admit`, `native_decide`, or `unsafe` in any proof term or
specification (compile-time assembly slicing in `P384/AsmFull.lean` uses an internal
`@[implemented_by]` elaborator helper, checked by kernel `rfl` in `Linked.lean`).

## Assumptions & Caveats

1. **Minimal `.byte 0x3e` semantics:** Only `.word 1 (.int64 0x3e)` is modeled as a 64-bit
   no-op branch-taken hint (`require_exec_access p (fun _ => next s)`); segments and CET IBT
   `NOTRACK` are out of scope, and all other `.word` encodings remain `.unimplemented`.
2. **Primality parameterization:** No custom axioms are introduced; `Field Fp` and
   `AddCommGroup JacobianPoint` are parameterized over Mathlib's `[Fact p.Prime]` (and
   `[Fact n.Prime]` for `Field Fq`).
3. **Read-only data & alignment:** `%rip`-relative rodata loads (`.Lpoly`, `.LONE_mont`,
   `.Lord*`, `.LOne`, `.LTwo`) are modeled in `dmem` via `fullRodata`, with explicit 16-/32-byte
   alignment preconditions where the assembly issues aligned loads (`movdqa`, `vmovdqa`, legacy
   SSE `pand` on `.LONE_mont`, and 16-byte stack alignment at entry).
4. **Mixed-addition contract:** `ecp_nistz384_point_add_affine_{nohw,adx}` carries
   `P = Q.toJacobian → P = 0 ∨ P + P = 0`, matching BoringSSL's `p384-nistz.h` precondition
   that `a` and `b` must not represent the same non-infinity point.
5. **Toolchain:** Built and axiom-audited against Kraken's `lean-toolchain`
   (`nightly-2026-09-21`) with a matching `mathlib` pin in `examples/p384/lakefile.toml`.

## License

Lean verification files in this directory are licensed under the repository's MIT License
(`../../LICENSE`). The verbatim BoringSSL assembly file `P384/asm/p384-x86_64-asm-linux.s`
is licensed under the Apache License, Version 2.0 (see `LICENSE.boringssl`).
