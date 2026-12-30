/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsCore

/-!
# Static `BLEP-001` Certificates — Single-Core ECDSA / `mul_base` Shard (4 Binaries)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

theorem p256_1core_xyzz_kg_cert : checkP256CryptoImage p256_1core_xyzz_kg = true := by decide
theorem p256_1core_xyzz_ecdsa_cert : checkP256CryptoImage p256_1core_xyzz_ecdsa = true := by decide
theorem p256_1core_online_s_cert : checkP256CryptoImage p256_1core_online_s = true := by decide
theorem p256_1core_phase_b_ecdsa_cert :
    checkP256CryptoImage p256_1core_phase_b_ecdsa = true := by decide

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
