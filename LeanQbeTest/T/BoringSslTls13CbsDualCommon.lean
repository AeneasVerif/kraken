/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.CbsCbb.Cert
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Free `CbsCbb` `Realization` Contracts & Lifts (`BoringSslTls13CbsDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `0` hub imports, `<= std3`):
1. Dual arch-isolation guard (`checkEnvNoArmOrVll` + `checkEnvNoX64OrVll`).
2. Shared `Realization sem cbsCbbUnit` soundness, totality (`exists_returns`), and consistency
   specifications and lifting theorems for BoringSSL `CBS` / `CBB`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslTls13CbsDualCommon

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.CbsCbb

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "BoringSslTls13CbsDualCommon"
  checkEnvNoX64OrVll "BoringSslTls13CbsDualCommon"
end

@[expose] public section

def CbsCbbSoundProp {sem : NativeSem} (R : Realization sem cbsCbbUnit) : Prop :=
  ∀ {label ctx : List UInt8} {obs : NativeObs},
    label.length + ctx.length + 688 ≤ maxNativeArenaBytes →
    R.image.Returns sem "cbs_cbb_roundtrip_entry" cbsCbbRoundtripAbi #[label, ctx] obs →
    let expected :=
      encodeU16BE ((encodeHkdfLabel 32 label ctx).length + 4) ++
        encodeHkdfLabel 32 label ctx ++ [0x01, 0x02, 0x03, 0x04]
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = 520 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 ↔ label.length ≤ 249 ∧ ctx.length ≤ 255) ∧
    (obs.rc = 1#64 → obs.outs[0]!.take expected.length = expected)

def CbsCbbReturnsProp {sem : NativeSem} (R : Realization sem cbsCbbUnit) : Prop :=
  ∀ {label ctx : List UInt8},
    label.length + ctx.length + 688 ≤ maxNativeArenaBytes →
    ∃ obs,
      R.image.Returns sem "cbs_cbb_roundtrip_entry" cbsCbbRoundtripAbi #[label, ctx] obs ∧
      cbsCbbRoundtripProc.Returns #[label, ctx] obs ∧
      cbsCbbRoundtripPost #[label, ctx] obs

def CbsCbbConsistentProp : Prop :=
  ∀ {label ctx : List UInt8},
    label.length + ctx.length + 688 ≤ maxNativeArenaBytes →
    ¬ QbeCallSpec cbsCbbUnit "cbs_cbb_roundtrip_entry" cbsCbbRoundtripAbi
        cbsCbbRoundtripDom (fun _ _ => False)

end

public section

theorem cbsCbb_sound_of {sem : NativeSem} (R : Realization sem cbsCbbUnit)
    (hExp : R.exports = cbsCbbExports) : CbsCbbSoundProp R :=
  fun hfit hret => cbsCbbRoundtrip_realized_sound R (hExp ▸ List.mem_cons_self) hfit hret

theorem cbsCbb_exists_returns_of {sem : NativeSem} (R : Realization sem cbsCbbUnit)
    (hExp : R.exports = cbsCbbExports) : CbsCbbReturnsProp R :=
  fun hfit => cbsCbbRoundtrip_realized_exists_returns R (hExp ▸ List.mem_cons_self) hfit

theorem cbsCbb_consistent_of {sem : NativeSem} (R : Realization sem cbsCbbUnit)
    (hExp : R.exports = cbsCbbExports) : CbsCbbConsistentProp :=
  fun hfit => cbsCbbRoundtrip_realized_consistent R (hExp ▸ List.mem_cons_self) hfit

end

private theorem bssl_cbs_dual_common_std3 : True :=
  let _ := @cbsCbb_sound_of
  let _ := @cbsCbb_exists_returns_of
  let _ := @cbsCbb_consistent_of
  trivial

#assert_std3 bssl_cbs_dual_common_std3

end LeanQbeTest.T.BoringSslTls13CbsDualCommon
