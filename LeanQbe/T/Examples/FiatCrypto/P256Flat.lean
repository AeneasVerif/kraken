/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.FiatCrypto.P256Cert
meta import Lean
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.FiatCrypto.P256Cert

/-!
# Materialized Arch-Free `TFlatFn` Module for `p256NativeMod` (`P256Flat`)

Materializes the `4` QBE functions of `p256NativeMod` (`p256_mul`, `p256_sqr`, `p256_mul_limbs`,
`p256_sqr_limbs`) into exposed, noncomputable `p256NativeFlatFns` and `p256NativeFlatMod` with
kernel-checked `rfl` bridges (`p256NativeFlatMod_fns_flat_eq`, `p256NativeFlatMod_fns_eq`,
`p256NativeFlatMod_eq`), allowing x86-64 and ARM64 P-256 realization files to share one arch-free
flattened module so `linked_seg_cert!` auto-activates `MainCertSegStaged`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.P256Flat

open LeanQbe.T
open LeanQbe.T.Examples.FiatCrypto.P256Cert

public section

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `p256NativeFlatMod `p256NativeFlatFns ``p256NativeMod p256NativeMod

end

/-- Whole-module equality between materialized `p256NativeFlatMod` and `p256NativeMod`. -/
theorem p256NativeFlatMod_eq : p256NativeFlatMod = p256NativeMod :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module)) p256NativeFlatMod_fns_eq

end

end LeanQbe.T.Examples.FiatCrypto.P256Flat
