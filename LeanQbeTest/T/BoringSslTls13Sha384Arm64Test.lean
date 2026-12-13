/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslTls13DualCommon
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Arm64.Native.CtCheck
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbeTest.T.BoringSslTls13DualCommon
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Closed AAPCS64 AArch64 `byteSem` Realization for `Sha384` (`BoringSslTls13Sha384Arm64Test`)

Strictly AArch64 arch-isolated leaf test (`0` `Amd64` / `Kraken.X64` imports, `0` `public import`,
`<= std3`) instantiating `BoringSslTls13DualCommon` onto `Arm64.Native.byteSem`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Sha384Arm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Sha384
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbeTest.T.BoringSslTls13DualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "BoringSslTls13Sha384Arm64Test"
end

open scoped LeanQbe.T in
linked_seg_cert! sha384Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean sha384Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

qbe_realize sha384Unit
  exports ["sha384_hash", "hmac_sha384", "hmac_sha384_verify",
           "hkdf_extract_sha384", "hkdf_expand_sha384"]
  (name := sha384Arm64) (cert := sha384Arm64Cert) (imageShards := 4)

private theorem sha384Arm64_ctOpClean : ctOpCleanProg sha384Arm64Cert.code = true := by
  t_kernel_rfl

private theorem sha384Hash_arm64_sound : Sha384HashSoundProp sha384Arm64Real :=
  sha384Hash_sound_of sha384Arm64Real rfl

private theorem hmacSha384_arm64_sound : HmacSha384SoundProp sha384Arm64Real :=
  hmacSha384_sound_of sha384Arm64Real rfl

private theorem hmacSha384Verify_arm64_sound : HmacSha384VerifySoundProp sha384Arm64Real :=
  hmacSha384Verify_sound_of sha384Arm64Real rfl

private theorem hmacSha384Verify_arm64_tamper_reject :
    HmacSha384VerifyTamperProp sha384Arm64Real :=
  hmacSha384Verify_tamper_of sha384Arm64Real rfl

private theorem hkdfExtractSha384_arm64_sound : HkdfExtractSha384SoundProp sha384Arm64Real :=
  hkdfExtractSha384_sound_of sha384Arm64Real rfl

private theorem hkdfExpandSha384_arm64_sound : HkdfExpandSha384SoundProp sha384Arm64Real :=
  hkdfExpandSha384_sound_of sha384Arm64Real rfl

private theorem sha384Hash_arm64_exists_returns : Sha384HashReturnsProp sha384Arm64Real :=
  sha384Hash_returns_of sha384Arm64Real rfl

private theorem hmacSha384_arm64_exists_returns : HmacSha384ReturnsProp sha384Arm64Real :=
  hmacSha384_returns_of sha384Arm64Real rfl

private theorem hkdfExtractSha384_arm64_exists_returns :
    HkdfExtractSha384ReturnsProp sha384Arm64Real :=
  hkdfExtractSha384_returns_of sha384Arm64Real rfl

private theorem sha384Hash_arm64_consistent : Sha384HashConsistentProp :=
  sha384Hash_consistent_of sha384Arm64Real rfl

private theorem hkdf384_arm64_extract_expand : HkdfSha384ExtractExpandProp sha384Arm64Real :=
  hkdf384_extract_expand_of sha384Arm64Real rfl

private theorem sha384_arm64_suite_std3 : True :=
  let _ := @sha384Arm64Cert
  let _ := @sha384Arm64_abiClean
  let _ := @sha384Arm64_ctOpClean
  let _ := @sha384Arm64_noLitAddr
  let _ := @sha384Arm64Real
  let _ := @sha384Hash_arm64_sound
  let _ := @hmacSha384_arm64_sound
  let _ := @hmacSha384Verify_arm64_sound
  let _ := @hmacSha384Verify_arm64_tamper_reject
  let _ := @hkdfExtractSha384_arm64_sound
  let _ := @hkdfExpandSha384_arm64_sound
  let _ := @sha384Hash_arm64_exists_returns
  let _ := @hmacSha384_arm64_exists_returns
  let _ := @hkdfExtractSha384_arm64_exists_returns
  let _ := @sha384Hash_arm64_consistent
  let _ := @hkdf384_arm64_extract_expand
  trivial

#assert_std3 realizeLinked
#assert_std3 sha384Unit
#assert_std3 realizeLinked
#assert_std3 sha384Unit
#assert_std3 sha384_arm64_suite_std3

end LeanQbeTest.T.BoringSslTls13Sha384Arm64Test
