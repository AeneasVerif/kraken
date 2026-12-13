/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslTls13CbsDualCommon
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbeTest.T.BoringSslTls13CbsDualCommon
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# SysV x86-64 `byteSem` Realization: BoringSSL `CBS` / `CBB` (`BoringSslTls13CbsX64Test`)

Strictly x86-64 arch-isolated leaf test (`0` `Arm64` imports, `0` `public import`, `<= std3`)
instantiating `BoringSslTls13CbsDualCommon` onto `Amd64.Native.byteSem`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13CbsX64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.CbsCbb
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbeTest.T.BoringSslTls13CbsDualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "BoringSslTls13CbsX64Test"
end

qbe_realize cbsCbbUnit exports ["cbs_cbb_roundtrip_entry"]
  (name := cbsCbbX64) (imageShards := 4)

private theorem cbsCbbX64_sound : CbsCbbSoundProp cbsCbbX64Real :=
  cbsCbb_sound_of cbsCbbX64Real rfl

private theorem cbsCbbX64_exists_returns : CbsCbbReturnsProp cbsCbbX64Real :=
  cbsCbb_exists_returns_of cbsCbbX64Real rfl

private theorem cbsCbbX64_consistent : CbsCbbConsistentProp :=
  cbsCbb_consistent_of cbsCbbX64Real rfl

private theorem cbsCbb_x64_suite_std3 : True :=
  let _ := @cbsCbbX64Cert
  let _ := @cbsCbbX64Img.valid
  let _ := @cbsCbbX64Img.chain
  let _ := @cbsCbbX64Img.loaded
  let _ := @cbsCbbX64_abiClean
  let _ := @cbsCbbX64_noBareRelLabel
  let _ := @cbsCbbX64Real
  let _ := @cbsCbbX64_sound
  let _ := @cbsCbbX64_exists_returns
  let _ := @cbsCbbX64_consistent
  trivial

#assert_std3 realizeLinked
#assert_std3 cbsCbbUnit
#assert_std3 realizeLinked
#assert_std3 cbsCbbUnit
#assert_std3 cbsCbb_x64_suite_std3

end LeanQbeTest.T.BoringSslTls13CbsX64Test
