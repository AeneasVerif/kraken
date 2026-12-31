/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsCore

/-!
# Static `BLEP-001` Certificates — ECDSA Verify Shard (5 Binaries)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

theorem p256_verify_1core_cert : checkP256CryptoImage p256_verify_1core = true := by decide
theorem p256_verify_mega_c0_cert : checkP256CryptoImage p256_verify_mega_c0 = true := by decide
theorem p256_verify_mega_c1_cert : checkP256CryptoImage p256_verify_mega_c1 = true := by decide
theorem p256_verify_mega_c2_cert : checkP256CryptoImage p256_verify_mega_c2 = true := by decide
theorem p256_verify_mega_c3_cert : checkP256CryptoImage p256_verify_mega_c3 = true := by decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
