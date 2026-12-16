/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519.asym_load_u64_le
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519.bssl_ed25519_scalar_is_canonical
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519.asym_sha512_3part
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519.bssl_ed25519_verify
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519.bssl_ed25519_sign
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Canonical Upward-Only Proof Hub for `Crypto.Curve25519.Curve25519`

Re-exports all `5` per-function FrameCalc V2.9 WP proofs (`asym_load_u64_le`,
`bssl_ed25519_scalar_is_canonical`, `asym_sha512_3part`, `bssl_ed25519_verify`,
`bssl_ed25519_sign`) and verifies 1-to-1 signature alignment with `Src.Crypto.Curve25519`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519

open LeanQbe.T
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519

/-- Signatures of `Spec.Crypto.Curve25519.Curve25519.specs ro` match `bssl_curve25519_fns` 1-to-1.
-/
public theorem specs_sigs (ro : RoState) :
    (specs ro).map SpecEntry.sig = bssl_curve25519_fns.map Fn.sig :=
  rfl

#assert_std3 specs_sigs

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Curve25519.Curve25519
