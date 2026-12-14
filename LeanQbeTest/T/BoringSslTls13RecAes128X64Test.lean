/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslTls13DualCommon
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbeTest.T.BoringSslTls13DualCommon
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SysV x86-64 `byteSem` Realization: TLS 1.3 `AES-128-GCM` Record Layer
(`BoringSslTls13RecAes128X64Test`)

Strictly x86-64 arch-isolated leaf test (`0` `Arm64` imports, `0` `public import`, `<= std3`)
instantiating `BoringSslTls13DualCommon` onto `Amd64.Native.byteSem`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13RecAes128X64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbeTest.T.BoringSslTls13DualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "BoringSslTls13RecAes128X64Test"
end

open scoped LeanQbe.T in
linked_seg_cert! tls13RecordAesX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean tls13RecordAesUnit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

qbe_realize tls13RecordAesUnit
  exports ["tls13_record_seal_aes128", "tls13_record_open_aes128"]
  (name := tls13RecordAesX64) (cert := tls13RecordAesX64Cert) (imageShards := 6)

private theorem tls13RecordSealAes128_x64_sound :
    Tls13RecordSealSoundProp .aes128GcmSha256 tls13RecordAesX64Real :=
  tls13RecordSeal_sound_of .aes128GcmSha256 tls13RecordAesX64Real rfl

private theorem tls13RecordOpenAes128_x64_sound :
    Tls13RecordOpenSoundProp .aes128GcmSha256 tls13RecordAesX64Real :=
  tls13RecordOpen_sound_of .aes128GcmSha256 tls13RecordAesX64Real rfl

private theorem tls13RecordAes128_x64_roundtrip :
    Tls13RecordRoundtripProp .aes128GcmSha256 tls13RecordAesX64Real :=
  tls13Record_roundtrip_of .aes128GcmSha256 tls13RecordAesX64Real rfl

private theorem tls13RecordAes128_x64_tamper_reject :
    Tls13RecordTamperRejectProp .aes128GcmSha256 tls13RecordAesX64Real :=
  tls13Record_tamper_reject_of .aes128GcmSha256 tls13RecordAesX64Real rfl

private theorem recAes128_x64_suite_std3 : True :=
  let _ := @tls13RecordAesX64Cert
  let _ := @tls13RecordAesX64Img.valid
  let _ := @tls13RecordAesX64Img.chain
  let _ := @tls13RecordAesX64Img.loaded
  let _ := @tls13RecordAesX64_abiClean
  let _ := @tls13RecordAesX64_noBareRelLabel
  let _ := @tls13RecordAesX64Real
  let _ := @tls13RecordSealAes128_x64_sound
  let _ := @tls13RecordOpenAes128_x64_sound
  let _ := @tls13RecordAes128_x64_roundtrip
  let _ := @tls13RecordAes128_x64_tamper_reject
  trivial

#assert_std3 realizeLinked
#assert_std3 tls13Record_roundtrip_of
#assert_std3 tls13Record_tamper_reject_of
#assert_std3 recAes128_x64_suite_std3

end LeanQbeTest.T.BoringSslTls13RecAes128X64Test
