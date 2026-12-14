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
# SysV x86-64 `byteSem` Realization: TLS 1.3 `AES-256-GCM` Record Layer
(`BoringSslTls13RecAes256X64Test`)

Strictly x86-64 arch-isolated leaf test (`0` `Arm64` imports, `0` `public import`, `<= std3`)
instantiating `BoringSslTls13DualCommon` onto `Amd64.Native.byteSem`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13RecAes256X64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbeTest.T.BoringSslTls13DualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "BoringSslTls13RecAes256X64Test"
end

open scoped LeanQbe.T in
linked_seg_cert! tls13RecordAes256X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean tls13RecordAes256Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

qbe_realize tls13RecordAes256Unit
  exports ["tls13_record_seal_aes256", "tls13_record_open_aes256"]
  (name := tls13RecordAes256X64) (cert := tls13RecordAes256X64Cert) (imageShards := 6)

private theorem tls13RecordSealAes256_x64_sound :
    Tls13RecordSealSoundProp .aes256GcmSha384 tls13RecordAes256X64Real :=
  tls13RecordSeal_sound_of .aes256GcmSha384 tls13RecordAes256X64Real rfl

private theorem tls13RecordOpenAes256_x64_sound :
    Tls13RecordOpenSoundProp .aes256GcmSha384 tls13RecordAes256X64Real :=
  tls13RecordOpen_sound_of .aes256GcmSha384 tls13RecordAes256X64Real rfl

private theorem tls13RecordAes256_x64_roundtrip :
    Tls13RecordRoundtripProp .aes256GcmSha384 tls13RecordAes256X64Real :=
  tls13Record_roundtrip_of .aes256GcmSha384 tls13RecordAes256X64Real rfl

private theorem tls13RecordAes256_x64_tamper_reject :
    Tls13RecordTamperRejectProp .aes256GcmSha384 tls13RecordAes256X64Real :=
  tls13Record_tamper_reject_of .aes256GcmSha384 tls13RecordAes256X64Real rfl

private theorem recAes256_x64_suite_std3 : True :=
  let _ := @tls13RecordAes256X64Cert
  let _ := @tls13RecordAes256X64Img.valid
  let _ := @tls13RecordAes256X64Img.chain
  let _ := @tls13RecordAes256X64Img.loaded
  let _ := @tls13RecordAes256X64_abiClean
  let _ := @tls13RecordAes256X64_noBareRelLabel
  let _ := @tls13RecordAes256X64Real
  let _ := @tls13RecordSealAes256_x64_sound
  let _ := @tls13RecordOpenAes256_x64_sound
  let _ := @tls13RecordAes256_x64_roundtrip
  let _ := @tls13RecordAes256_x64_tamper_reject
  trivial

#assert_std3 realizeLinked
#assert_std3 tls13Record_roundtrip_of
#assert_std3 tls13Record_tamper_reject_of
#assert_std3 recAes256_x64_suite_std3

end LeanQbeTest.T.BoringSslTls13RecAes256X64Test
