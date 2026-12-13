/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.BoringSslTls13CbsDualCommon
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbeTest.T.BoringSslTls13CbsDualCommon
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Closed AAPCS64 AArch64 `byteSem` Realization for `CbsCbb` (`BoringSslTls13CbsArm64Test`)

Strictly AArch64 arch-isolated leaf test (`0` `Amd64` / `Kraken.X64` imports, `0` `public import`,
`<= std3`) instantiating `BoringSslTls13CbsDualCommon` onto `Arm64.Native.byteSem`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13CbsArm64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Crypto.CbsCbb
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbeTest.T.BoringSslTls13CbsDualCommon

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "BoringSslTls13CbsArm64Test"
end

qbe_realize cbsCbbUnit exports ["cbs_cbb_roundtrip_entry"]
  (name := cbsCbbArm64) (imageShards := 4)

private theorem cbsCbbArm64_sound : CbsCbbSoundProp cbsCbbArm64Real :=
  cbsCbb_sound_of cbsCbbArm64Real rfl

private theorem cbsCbbArm64_exists_returns : CbsCbbReturnsProp cbsCbbArm64Real :=
  cbsCbb_exists_returns_of cbsCbbArm64Real rfl

private theorem cbsCbbArm64_consistent : CbsCbbConsistentProp :=
  cbsCbb_consistent_of cbsCbbArm64Real rfl

private theorem cbsCbb_arm64_suite_std3 : True :=
  let _ := @cbsCbbArm64Cert
  let _ := @cbsCbbArm64_abiClean
  let _ := @cbsCbbArm64_noLitAddr
  let _ := @cbsCbbArm64Real
  let _ := @cbsCbbArm64_sound
  let _ := @cbsCbbArm64_exists_returns
  let _ := @cbsCbbArm64_consistent
  trivial

#assert_std3 realizeLinked
#assert_std3 cbsCbbUnit
#assert_std3 realizeLinked
#assert_std3 cbsCbbUnit
#assert_std3 cbsCbb_arm64_suite_std3

end LeanQbeTest.T.BoringSslTls13CbsArm64Test
