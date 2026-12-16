/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.aead_key_init
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_init
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_init
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.bssl_aead_cleanup
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.fill_cfg_words
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_sealv
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes128_openv
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_sealv
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.bssl_aead_aes256_openv
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.bssl_evp_aead_aes128_gcm
public import
  LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.bssl_evp_aead_aes256_gcm
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Canonical Upward-Only Hub for `Crypto.Fipsmodule.Cipher.EAes` (`11` Functions)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes

public theorem specs_sigs (ro : RoState) :
    (specs ro).map SpecEntry.sig = bssl_e_aes_fns.map Fn.sig := rfl

public theorem specs_nodup (ro : RoState) :
    ((specs ro).map SpecEntry.name).Nodup := by
  dsimp only [specs, List.map, SpecEntry.name]; decide

public theorem specs_noExit (ro : RoState) :
    (specs ro).all SpecEntry.noExit = true := rfl

#assert_std3 specs_sigs
#assert_std3 specs_nodup
#assert_std3 specs_noExit

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes
