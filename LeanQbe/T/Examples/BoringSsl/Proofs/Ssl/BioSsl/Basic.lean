/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Infrastructure & DOIT Closure for `BIO_f_ssl` (`Proofs.Ssl.BioSsl.Basic`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.BioSsl

open LeanQbe.T LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.BioSsl

/-- Every function in `Src.Ssl.BioSsl` (`7` functions) is DOIT hardware-safe. -/
public theorem bssl_bio_ssl_doit :
    bssl_bio_ssl_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

/-- Exact function count of `Src.Ssl.BioSsl`. -/
public theorem bssl_bio_ssl_fn_count : bssl_bio_ssl_fns.length = 7 := by
  rfl

#assert_std3 bssl_bio_ssl_doit
#assert_std3 bssl_bio_ssl_fn_count

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.BioSsl
