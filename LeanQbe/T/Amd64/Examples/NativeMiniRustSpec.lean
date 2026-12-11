/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Frontend.MiniRustSpec.Examples
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Frontend.MiniRustSpec.Examples

/-!
# Closed x86-64 Realization of Verbatim AeneasBelt `MiniRust` (`Amd64.Examples.NativeMiniRustSpec`)

End-to-end verified compilation from **unmodified AeneasBelt `MiniRust` operational semantics**
(`MiniRust.Machine.new`, `MiniRust.Machine.step`, `Specr.SafeStepsIO`, `AeneasMachineCallWp`)
through `MiniRustSpec.Compile` (`compileFunc_sound_aeneas` and
`compileFunc_sound_safeStepsIO_u64_bin`) and LeanQbe's verified SysV x86-64 backend (`qbe_realize`)
down to Kraken x86-64 `byteSem` machine code:
- Zero `hbuild` hypotheses, `0` Arm64 imports, `0` sorry, `0` axiom, strictly `<= std3`.
- Realizes both `mrSpecGcdUnit` (`"mr_spec_gcd"`) and **`aeneasGcdUnit`** (`"aeneas_gcd"`, the
  verbatim 7-local Charon `gcdFn` from `minirust-lean/Proofs/LLBC/Tactics.lean:3464`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeMiniRustSpec

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Frontend.MiniRustSpec.Examples
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

qbe_realize mrSpecGcdUnit exports ["mr_spec_gcd"] (name := mrSpecGcd)

/-- Closed host-free Kraken x86-64 `CodeImage.Spec` for `mr_spec_gcd(a, b)`. -/
public theorem mrSpecGcd_x64_spec (a b : UInt64) :
    mrSpecGcdImg.Spec byteSem (mrSpecGcdDom a b) "mr_spec_gcd"
      (mrSpecGcdAbi a b) (mrSpecGcdPost a b) :=
  mrSpecGcdReal.lift List.mem_cons_self (mrSpecGcd_callSpec a b)

/-- Consistency: no contract of `mr_spec_gcd` is vacuous. -/
public theorem mrSpecGcd_x64_consistent (a b : UInt64) :
    ¬ QbeCallSpec mrSpecGcdUnit "mr_spec_gcd" (mrSpecGcdAbi a b) (mrSpecGcdDom a b)
        (fun _ _ => False) :=
  mrSpecGcdReal.consistent (P := mrSpecGcdProc a b) List.mem_cons_self (mrSpecGcdDom_empty a b)

/-- Totality on Kraken x86-64 `byteSem` for `mr_spec_gcd(a, b)`. -/
public theorem mrSpecGcd_x64_exists_returns (a b : UInt64) :
    ∃ obs, mrSpecGcdImg.Returns byteSem "mr_spec_gcd" (mrSpecGcdAbi a b) #[] obs ∧
      (mrSpecGcdProc a b).Returns #[] obs ∧ mrSpecGcdPost a b #[] obs :=
  mrSpecGcdReal.exists_returns (P := mrSpecGcdProc a b) List.mem_cons_self
    (mrSpecGcdDom_empty a b)

qbe_realize aeneasGcdUnit exports ["aeneas_gcd"] (name := aeneasGcd)

/-- Closed host-free Kraken x86-64 `CodeImage.Spec` for verbatim Charon `aeneas_gcd(a, b)`
(proved directly from whole-program AeneasBelt `SafeStepsIO` via
`compileFunc_sound_safeStepsIO_u64_bin` + `qbe_realize`). -/
public theorem aeneasGcd_x64_spec (a b : UInt64) :
    aeneasGcdImg.Spec byteSem (aeneasGcdDom a b) "aeneas_gcd"
      (aeneasGcdAbi a b) (aeneasGcdPost a b) :=
  aeneasGcdReal.lift List.mem_cons_self (aeneasGcd_callSpec a b)

/-- Consistency for verbatim Charon `aeneas_gcd`. -/
public theorem aeneasGcd_x64_consistent (a b : UInt64) :
    ¬ QbeCallSpec aeneasGcdUnit "aeneas_gcd" (aeneasGcdAbi a b) (aeneasGcdDom a b)
        (fun _ _ => False) :=
  aeneasGcdReal.consistent (P := aeneasGcdProc a b) List.mem_cons_self (aeneasGcdDom_empty a b)

/-- Totality on Kraken x86-64 `byteSem` for verbatim Charon `aeneas_gcd(a, b)`. -/
public theorem aeneasGcd_x64_exists_returns (a b : UInt64) :
    ∃ obs, aeneasGcdImg.Returns byteSem "aeneas_gcd" (aeneasGcdAbi a b) #[] obs ∧
      (aeneasGcdProc a b).Returns #[] obs ∧ aeneasGcdPost a b #[] obs :=
  aeneasGcdReal.exists_returns (P := aeneasGcdProc a b) List.mem_cons_self
    (aeneasGcdDom_empty a b)

/--
info: 'LeanQbe.T.Amd64.Examples.NativeMiniRustSpec.mrSpecGcd_x64_spec' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrSpecGcd_x64_spec

/--
info: 'LeanQbe.T.Amd64.Examples.NativeMiniRustSpec.aeneasGcd_x64_spec' depends on axioms: [propext,
  Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms aeneasGcd_x64_spec

end LeanQbe.T.Amd64.Examples.NativeMiniRustSpec
