/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Whole-Module DOIT Hardware Safety Proof for WebPKI X.509 (`Proofs.Crypto.X509.WebPki.Doit`)

Kernel-checked (`t_kernel_rfl`, `<= std3`, `#assert_std3`, `0` sorry, `0` `public section`)
proof that EVERY ONE of the `46` C++0 functions in `Src.Crypto.X509.WebPki.bssl_webpki_fns`
satisfies `fnIsDoitSafe fn = true` (zero hardware division/modulo/floating-point instructions —
including the division-free POSIX-to-Gregorian UTC converter `bssl_utc_time14_from_posix`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open LeanQbe.T LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki

/-- Exact function count of the standalone WebPKI C++0 module (`46` functions). -/
public theorem bssl_webpki_fns_length : bssl_webpki_fns.length = 46 := by t_kernel_rfl

/-- Boolean whole-module DOIT safety across all `46` WebPKI C++0 functions (`t_kernel_rfl`). -/
public theorem bssl_webpki_doit : bssl_webpki_fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- Universal per-function DOIT safety theorem for `bssl_webpki_fns`. -/
public theorem bssl_webpki_fns_all_doit :
    ∀ fn ∈ bssl_webpki_fns, fnIsDoitSafe fn = true :=
  List.all_eq_true.mp bssl_webpki_doit

#assert_std3 bssl_webpki_fns_length
#assert_std3 bssl_webpki_doit
#assert_std3 bssl_webpki_fns_all_doit

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
