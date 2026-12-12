/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
import LeanQbe.T.Examples.Crypto.X25519.BoringSslProofs
import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslProofs
import LeanQbe.T.Examples.Crypto.ChaChaPoly.BoringSslCtProofs
import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslProofs
import LeanQbe.T.Examples.Crypto.AesGcm.BoringSslCtProofs
import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslCtProofs
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Kernel `#assert_std3` Audit Across All `BSSL-M2-FID-b` Functional & DOIT CT Suites
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.BsslM2FidStd3Audit

open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.FiatCrypto

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let archMods := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !archMods.isEmpty then
    throwError "BsslM2FidStd3Audit leaked arch imports: {archMods.toList}"

#assert_std3 CtKit.isDoitSafe_mul
#assert_std3 CtKit.isDoitSafe_umulw
#assert_std3 CtKit.isDoitSafe_addc
#assert_std3 CtKit.isDoitSafe_subb
#assert_std3 CtKit.isDoitSafe_rotl
#assert_std3 CtKit.wp_and_ct_conj_false

#assert_std3 X25519.x25519BsslMod_ok
#assert_std3 X25519.x25519BsslMod_ct_ok
#assert_std3 X25519.x25519Ecdh_isCT
#assert_std3 X25519.x25519Ecdh_ct_noninterference
#assert_std3 X25519.x25519Ecdh_wp_and_ct
#assert_std3 X25519.x25519Bytes_isCT
#assert_std3 X25519.x25519EcdhBytes_isCT
#assert_std3 X25519.x25519EcdhBytes_wp_and_ct
#assert_std3 X25519.x25519PubFromPriv_ct
#assert_std3 X25519.x25519EcdhSpec_lowOrderPoints_none
#assert_std3 X25519.x25519EcdhSpec_rfc7748_alice_bob
#assert_std3 X25519.x25519PublicFromPrivateSpec_rfc7748_alice

#assert_std3 ChaChaPoly.chaChaPolyBsslMod_ok
#assert_std3 ChaChaPoly.chaChaPolyBsslMod_ct_ok
#assert_std3 ChaChaPoly.chachaCheckAlias_isCT
#assert_std3 ChaChaPoly.chachaCheckAlias_noninterference
#assert_std3 ChaChaPoly.chacha20XorCore_inplace_ct
#assert_std3 ChaChaPoly.aeadChaChaBsslSeal_ct_sound
#assert_std3 ChaChaPoly.aeadChaChaBsslOpen_ct_sound
#assert_std3 ChaChaPoly.aeadChaChaInplaceOpenEntry_ct_sound

#assert_std3 AesGcm.aesGcmBsslMod_ok
#assert_std3 AesGcm.aesGcmBsslMod_ct_ok
#assert_std3 AesGcm.gcmCheckAlias_isCT
#assert_std3 AesGcm.gcmCheckAlias_noninterference
#assert_std3 AesGcm.gcmCtEqN_isCT
#assert_std3 AesGcm.gcmCtEqN_noninterference
#assert_std3 AesGcm.aes128GcmBsslSeal_ct
#assert_std3 AesGcm.aes256GcmBsslSeal_ct
#assert_std3 AesGcm.aes128GcmBsslOpen_ct
#assert_std3 AesGcm.aes256GcmBsslOpen_ct
#assert_std3 AesGcm.aes128GcmInplaceOpenEntry_ct
#assert_std3 AesGcm.aes256GcmInplaceOpenEntry_ct

#assert_std3 P256Ecc.p256BsslMod_ok
#assert_std3 P256Ecc.p256BsslMod_ct_ok
#assert_std3 P256Ecc.p256PointOnCurve_isCT
#assert_std3 P256Ecc.p256ScalarValid_isCT
#assert_std3 P256Ecc.p256Be32Swap_isCT
#assert_std3 P256Ecc.p256ScalarmultChecked_isCT
#assert_std3 P256Ecc.p256ScalarmultBytesChecked_isCT
#assert_std3 P256Ecc.p256EcdhSec1Ws_isCT
#assert_std3 P256Ecc.p256KeygenSec1Ws_isCT
#assert_std3 P256Ecc.p256EcdhSec1_ct_ok
#assert_std3 P256Ecc.p256KeygenSec1_ct_ok
#assert_std3 P256Ecc.rfc5903_keygen_i_sec1
#assert_std3 P256Ecc.rfc5903_ecdh_ir_sec1
#assert_std3 P256Ecc.wycheproof1_ecdh_sec1
#assert_std3 P256Ecc.wycheproof_reject_invalid_curve_gy1
#assert_std3 P256Ecc.wycheproof_reject_infinity_0_0
#assert_std3 P256Ecc.wycheproof_reject_scalar_n256

public theorem bsslM2Fid_std3_audited : True := trivial

end LeanQbeTest.T.Common.BsslM2FidStd3Audit
