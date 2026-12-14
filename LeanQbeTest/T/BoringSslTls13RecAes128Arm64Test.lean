/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslTls13DualCommon
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbeTest.T.BoringSslTls13DualCommon
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Closed AAPCS64 AArch64 `byteSem` Realization for `tls13RecordAesUnit` (`AES-128-GCM`)
(`BoringSslTls13RecAes128Arm64Test`)

Strictly AArch64 arch-isolated leaf test (`0` `Amd64` / `Kraken.X64` imports, `0` `public import`,
`<= std3`) instantiating `BoringSslTls13DualCommon` onto `Arm64.Native.byteSem`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13RecAes128Arm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbeTest.T.BoringSslTls13DualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "BoringSslTls13RecAes128Arm64Test"
end

open scoped LeanQbe.T in
linked_seg_cert! tls13RecordAesArm64Cert
  armTarget armLayout armLegalTarget armLabelClean tls13RecordAesUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

qbe_realize tls13RecordAesUnit
  exports ["tls13_record_seal_aes128", "tls13_record_open_aes128"]
  (name := tls13RecordAesArm64) (cert := tls13RecordAesArm64Cert) (imageShards := 6)

private theorem tls13RecordSealAes128_arm64_sound :
    Tls13RecordSealSoundProp .aes128GcmSha256 tls13RecordAesArm64Real :=
  tls13RecordSeal_sound_of .aes128GcmSha256 tls13RecordAesArm64Real rfl

private theorem tls13RecordOpenAes128_arm64_sound :
    Tls13RecordOpenSoundProp .aes128GcmSha256 tls13RecordAesArm64Real :=
  tls13RecordOpen_sound_of .aes128GcmSha256 tls13RecordAesArm64Real rfl

private theorem tls13RecordAes128_arm64_roundtrip :
    Tls13RecordRoundtripProp .aes128GcmSha256 tls13RecordAesArm64Real :=
  tls13Record_roundtrip_of .aes128GcmSha256 tls13RecordAesArm64Real rfl

private theorem tls13RecordAes128_arm64_tamper_reject :
    Tls13RecordTamperRejectProp .aes128GcmSha256 tls13RecordAesArm64Real :=
  tls13Record_tamper_reject_of .aes128GcmSha256 tls13RecordAesArm64Real rfl

private theorem recAes128_arm64_suite_std3 : True :=
  let _ := @tls13RecordAesArm64Cert
  let _ := @tls13RecordAesArm64_abiClean
  let _ := @tls13RecordAesArm64_noLitAddr
  let _ := @tls13RecordAesArm64Real
  let _ := @tls13RecordSealAes128_arm64_sound
  let _ := @tls13RecordOpenAes128_arm64_sound
  let _ := @tls13RecordAes128_arm64_roundtrip
  let _ := @tls13RecordAes128_arm64_tamper_reject
  trivial

#assert_std3 realizeLinked
#assert_std3 tls13Record_roundtrip_of
#assert_std3 tls13Record_tamper_reject_of
#assert_std3 recAes128_arm64_suite_std3

end LeanQbeTest.T.BoringSslTls13RecAes128Arm64Test
