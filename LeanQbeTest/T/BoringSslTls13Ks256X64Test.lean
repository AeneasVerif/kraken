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
# SysV x86-64 `byteSem` Realization: TLS 1.3 `TLS_AES_128_GCM_SHA256` Key Schedule
(`BoringSslTls13Ks256X64Test`)

Strictly x86-64 arch-isolated leaf test (`0` `Arm64` imports, `0` `public import`, `<= std3`)
instantiating `BoringSslTls13DualCommon` onto `Amd64.Native.byteSem`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13Ks256X64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbeTest.T.BoringSslTls13DualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "BoringSslTls13Ks256X64Test"
end

open scoped LeanQbe.T in
linked_seg_cert! tls13KeySched256X64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean tls13KeySched256Unit.mod
  (hints := live) (chunkSize := 1) (maxBound := 4096)

qbe_realize tls13KeySched256Unit exports ["tls13_key_schedule_sha256"]
  (name := tls13KeySched256X64) (cert := tls13KeySched256X64Cert) (imageShards := 4)

private theorem tls13KeySched256_x64_sound : Ks256SoundProp tls13KeySched256X64Real :=
  ks256_sound_of tls13KeySched256X64Real rfl

private theorem tls13KeySched256_x64_exists_returns : Ks256ReturnsProp tls13KeySched256X64Real :=
  ks256_exists_returns_of tls13KeySched256X64Real rfl

private theorem tls13KeySched256_x64_consistent : Ks256ConsistentProp :=
  ks256_consistent_of tls13KeySched256X64Real rfl

private theorem ks256_x64_suite_std3 : True :=
  let _ := @tls13KeySched256X64Cert
  let _ := @tls13KeySched256X64Img.valid
  let _ := @tls13KeySched256X64Img.chain
  let _ := @tls13KeySched256X64Img.loaded
  let _ := @tls13KeySched256X64_abiClean
  let _ := @tls13KeySched256X64_noBareRelLabel
  let _ := @tls13KeySched256X64Real
  let _ := @tls13KeySched256_x64_sound
  let _ := @tls13KeySched256_x64_exists_returns
  let _ := @tls13KeySched256_x64_consistent
  trivial

#assert_std3 realizeLinked
#assert_std3 tls13KeySched256Unit
#assert_std3 realizeLinked
#assert_std3 tls13KeySched256Unit
#assert_std3 ks256_x64_suite_std3

end LeanQbeTest.T.BoringSslTls13Ks256X64Test
