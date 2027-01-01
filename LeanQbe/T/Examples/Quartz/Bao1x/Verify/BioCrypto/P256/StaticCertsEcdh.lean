/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsCore

/-!
# Static `BLEP-001` Certificates — ECDH Shard (8 Binaries)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

theorem p256_ecdh_1core_cert : checkP256CryptoImage p256_ecdh_1core = true := by decide
theorem p256_ecdh_3core_c0_cert : checkP256CryptoImage p256_ecdh_3core_c0 = true := by decide
theorem p256_ecdh_3core_c1_cert : checkP256CryptoImage p256_ecdh_3core_c1 = true := by decide
theorem p256_ecdh_3core_c2_cert : checkP256CryptoImage p256_ecdh_3core_c2 = true := by decide
theorem p256_ecdh_4core_c0_cert : checkP256CryptoImage p256_ecdh_4core_c0 = true := by decide
theorem p256_ecdh_4core_c1_cert : checkP256CryptoImage p256_ecdh_4core_c1 = true := by decide
theorem p256_ecdh_4core_c2_cert : checkP256CryptoImage p256_ecdh_4core_c2 = true := by decide
theorem p256_ecdh_4core_c3_cert : checkP256CryptoImage p256_ecdh_4core_c3 = true := by decide

theorem p256_ecdh_3core_c1_blep001_free :
    checkBioHalfwords p256_ecdh_3core_c1.textHalfwords = true ∧
    checkBlep001RawHalfwords p256_ecdh_3core_c1.textHalfwords = true :=
  checkP256_textHalfwords_of_pureExec _ _ rfl p256_ecdh_3core_c1_cert

theorem p256_ecdh_3core_c2_blep001_free :
    checkBioHalfwords p256_ecdh_3core_c2.textHalfwords = true ∧
    checkBlep001RawHalfwords p256_ecdh_3core_c2.textHalfwords = true :=
  checkP256_textHalfwords_of_pureExec _ _ rfl p256_ecdh_3core_c2_cert

theorem p256_ecdh_4core_c1_blep001_free :
    checkBioHalfwords p256_ecdh_4core_c1.textHalfwords = true ∧
    checkBlep001RawHalfwords p256_ecdh_4core_c1.textHalfwords = true :=
  checkP256_textHalfwords_of_pureExec _ _ rfl p256_ecdh_4core_c1_cert

theorem p256_ecdh_4core_c2_blep001_free :
    checkBioHalfwords p256_ecdh_4core_c2.textHalfwords = true ∧
    checkBlep001RawHalfwords p256_ecdh_4core_c2.textHalfwords = true :=
  checkP256_textHalfwords_of_pureExec _ _ rfl p256_ecdh_4core_c2_cert

theorem p256_ecdh_4core_c3_blep001_free :
    checkBioHalfwords p256_ecdh_4core_c3.textHalfwords = true ∧
    checkBlep001RawHalfwords p256_ecdh_4core_c3.textHalfwords = true :=
  checkP256_textHalfwords_of_pureExec _ _ rfl p256_ecdh_4core_c3_cert

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
