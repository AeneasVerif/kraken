/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.bssl_md_sha256_init
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.bssl_md_sha256_update
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.bssl_md_sha256_final
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.bssl_md_sha384_init
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.bssl_md_sha384_update
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.bssl_md_sha384_final
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.bssl_evp_sha256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests.bssl_evp_sha384
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Canonical Upward-Only Hub for `Crypto.Fipsmodule.Digest.Digests` (`8` Functions)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests

public theorem specs_sigs (ro : RoState) :
    (specs ro).map SpecEntry.sig = bssl_digests_fns.map Fn.sig := rfl

public theorem specs_nodup (ro : RoState) :
    ((specs ro).map SpecEntry.name).Nodup := by
  dsimp only [specs, List.map, SpecEntry.name]; decide

public theorem specs_noExit (ro : RoState) :
    (specs ro).all SpecEntry.noExit = true := rfl

#assert_std3 specs_sigs
#assert_std3 specs_nodup
#assert_std3 specs_noExit

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
