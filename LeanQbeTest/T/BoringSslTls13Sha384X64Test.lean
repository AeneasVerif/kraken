/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslTls13DualCommon
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Amd64.Native.CtCheck
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbeTest.T.BoringSslTls13DualCommon
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SysV x86-64 `byteSem` Realization: FIPS 180-4 SHA-384 / HMAC-SHA384 / HKDF-SHA384
(`BoringSslTls13Sha384X64Test`)

Strictly x86-64 arch-isolated leaf test (`0` `Arm64` imports, `0` `public import`, `<= std3`)
instantiating `BoringSslTls13DualCommon` onto `Amd64.Native.byteSem`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Sha384X64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Sha384
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbeTest.T.BoringSslTls13DualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "BoringSslTls13Sha384X64Test"
end

open scoped LeanQbe.T in
linked_seg_cert! sha384X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean sha384Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

qbe_realize sha384Unit
  exports ["sha384_hash", "hmac_sha384", "hmac_sha384_verify",
           "hkdf_extract_sha384", "hkdf_expand_sha384"]
  (name := sha384X64) (cert := sha384X64Cert) (imageShards := 4)

private theorem sha384X64_ctOpClean : ctOpCleanProg sha384X64Cert.code = true := by
  t_kernel_rfl

private theorem sha384Hash_x64_sound : Sha384HashSoundProp sha384X64Real :=
  sha384Hash_sound_of sha384X64Real rfl

private theorem hmacSha384_x64_sound : HmacSha384SoundProp sha384X64Real :=
  hmacSha384_sound_of sha384X64Real rfl

private theorem hmacSha384Verify_x64_sound : HmacSha384VerifySoundProp sha384X64Real :=
  hmacSha384Verify_sound_of sha384X64Real rfl

private theorem hmacSha384Verify_x64_tamper_reject : HmacSha384VerifyTamperProp sha384X64Real :=
  hmacSha384Verify_tamper_of sha384X64Real rfl

private theorem hkdfExtractSha384_x64_sound : HkdfExtractSha384SoundProp sha384X64Real :=
  hkdfExtractSha384_sound_of sha384X64Real rfl

private theorem hkdfExpandSha384_x64_sound : HkdfExpandSha384SoundProp sha384X64Real :=
  hkdfExpandSha384_sound_of sha384X64Real rfl

private theorem sha384Hash_x64_exists_returns : Sha384HashReturnsProp sha384X64Real :=
  sha384Hash_returns_of sha384X64Real rfl

private theorem hmacSha384_x64_exists_returns : HmacSha384ReturnsProp sha384X64Real :=
  hmacSha384_returns_of sha384X64Real rfl

private theorem hkdfExtractSha384_x64_exists_returns : HkdfExtractSha384ReturnsProp sha384X64Real :=
  hkdfExtractSha384_returns_of sha384X64Real rfl

private theorem sha384Hash_x64_consistent : Sha384HashConsistentProp :=
  sha384Hash_consistent_of sha384X64Real rfl

private theorem sha384_x64_hkdf_extract_expand : HkdfSha384ExtractExpandProp sha384X64Real :=
  hkdf384_extract_expand_of sha384X64Real rfl

private theorem sha384_x64_suite_std3 : True :=
  let _ := @sha384X64Cert
  let _ := @sha384X64Img.valid
  let _ := @sha384X64Img.chain
  let _ := @sha384X64Img.loaded
  let _ := @sha384X64_abiClean
  let _ := @sha384X64_ctOpClean
  let _ := @sha384X64_noBareRelLabel
  let _ := @sha384X64Real
  let _ := @sha384Hash_x64_sound
  let _ := @hmacSha384_x64_sound
  let _ := @hmacSha384Verify_x64_sound
  let _ := @hmacSha384Verify_x64_tamper_reject
  let _ := @hkdfExtractSha384_x64_sound
  let _ := @hkdfExpandSha384_x64_sound
  let _ := @sha384Hash_x64_exists_returns
  let _ := @hmacSha384_x64_exists_returns
  let _ := @hkdfExtractSha384_x64_exists_returns
  let _ := @sha384Hash_x64_consistent
  let _ := @sha384_x64_hkdf_extract_expand
  trivial

#assert_std3 realizeLinked
#assert_std3 sha384Unit
#assert_std3 realizeLinked
#assert_std3 sha384Unit
#assert_std3 sha384_x64_suite_std3

end LeanQbeTest.T.BoringSslTls13Sha384X64Test
