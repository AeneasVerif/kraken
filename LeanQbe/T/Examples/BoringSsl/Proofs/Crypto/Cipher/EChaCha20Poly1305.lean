/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_init
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_sealv
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305.bssl_aead_chacha_openv
public import
 LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305.bssl_evp_aead_chacha20_poly1305
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Canonical Upward-Only Hub for `Crypto.Cipher.EChaCha20Poly1305` (`4` Functions)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305

public theorem specs_sigs (ro : RoState) :
    (specs ro).map SpecEntry.sig = bssl_e_chacha_fns.map Fn.sig := rfl

public theorem specs_nodup (ro : RoState) :
    ((specs ro).map SpecEntry.name).Nodup := by
  dsimp only [specs, List.map, SpecEntry.name]; decide

public theorem specs_noExit (ro : RoState) :
    (specs ro).all SpecEntry.noExit = true := rfl

#assert_std3 specs_sigs
#assert_std3 specs_nodup
#assert_std3 specs_noExit

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305
