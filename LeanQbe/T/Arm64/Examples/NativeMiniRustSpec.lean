/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Frontend.MiniRustSpec.Examples
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Frontend.MiniRustSpec.Examples

/-!
# Closed AArch64 Realization of Verbatim AeneasBelt `MiniRust` (`Arm64.Examples.NativeMiniRustSpec`)

End-to-end verified compilation from **unmodified AeneasBelt `MiniRust` operational semantics**
(`MiniRust.Machine.new`, `MiniRust.Machine.step`, `Specr.SafeStepsIO`, `AeneasMachineCallWp`)
through `MiniRustSpec.Compile` (`compileFunc_sound_aeneas` and
`compileFunc_sound_safeStepsIO_u64_bin`) and LeanQbe's verified AAPCS64 AArch64 backend
(`qbe_realize`) down to Kraken AArch64 `byteSem` machine code:
- Zero `hbuild` hypotheses, `0` x86-64 imports, `0` sorry, `0` axiom, strictly `<= std3`.
- Realizes both `mrSpecGcdUnit` (`"mr_spec_gcd"`) and **`aeneasGcdUnit`** (`"aeneas_gcd"`, the
  verbatim 7-local Charon `gcdFn` from `minirust-lean/Proofs/LLBC/Tactics.lean:3464`).
- Note: the source `MiniRust` program is instantiated at upstream AeneasBelt's LP64 little-endian
  `MiniRust.X86_64` `Target` (which shares identical 64-bit pointer width, endianness, and scalar
  layouts with AAPCS64 LP64) and lowered via arch-independent QBE IR to Kraken AArch64 `byteSem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeMiniRustSpec

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Frontend.MiniRustSpec.Examples
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

qbe_realize mrSpecGcdUnit exports ["mr_spec_gcd"] (name := mrSpecGcd)

/-- Closed host-free Kraken AArch64 `CodeImage.Spec` for `mr_spec_gcd(a, b)`. -/
public theorem mrSpecGcd_arm64_spec (a b : UInt64) :
    mrSpecGcdImg.image.Spec byteSem (mrSpecGcdDom a b) "mr_spec_gcd"
      (mrSpecGcdAbi a b) (mrSpecGcdPost a b) :=
  mrSpecGcdReal.lift List.mem_cons_self (mrSpecGcd_callSpec a b)

/-- Consistency: no contract of `mr_spec_gcd` is vacuous. -/
public theorem mrSpecGcd_arm64_consistent (a b : UInt64) :
    ¬ QbeCallSpec mrSpecGcdUnit "mr_spec_gcd" (mrSpecGcdAbi a b) (mrSpecGcdDom a b)
        (fun _ _ => False) :=
  mrSpecGcdReal.consistent (P := mrSpecGcdProc a b) List.mem_cons_self (mrSpecGcdDom_empty a b)

/-- Totality on Kraken AArch64 `byteSem` for `mr_spec_gcd(a, b)`. -/
public theorem mrSpecGcd_arm64_exists_returns (a b : UInt64) :
    ∃ obs, mrSpecGcdImg.image.Returns byteSem "mr_spec_gcd" (mrSpecGcdAbi a b) #[] obs ∧
      (mrSpecGcdProc a b).Returns #[] obs ∧ mrSpecGcdPost a b #[] obs :=
  mrSpecGcdReal.exists_returns (P := mrSpecGcdProc a b) List.mem_cons_self
    (mrSpecGcdDom_empty a b)

qbe_realize aeneasGcdUnit exports ["aeneas_gcd"] (name := aeneasGcd)

/-- Closed host-free Kraken AArch64 `CodeImage.Spec` for verbatim Charon `aeneas_gcd(a, b)`. -/
public theorem aeneasGcd_arm64_spec (a b : UInt64) :
    aeneasGcdImg.image.Spec byteSem (aeneasGcdDom a b) "aeneas_gcd"
      (aeneasGcdAbi a b) (aeneasGcdPost a b) :=
  aeneasGcdReal.lift List.mem_cons_self (aeneasGcd_callSpec a b)

/-- Consistency for verbatim Charon `aeneas_gcd` on AArch64. -/
public theorem aeneasGcd_arm64_consistent (a b : UInt64) :
    ¬ QbeCallSpec aeneasGcdUnit "aeneas_gcd" (aeneasGcdAbi a b) (aeneasGcdDom a b)
        (fun _ _ => False) :=
  aeneasGcdReal.consistent (P := aeneasGcdProc a b) List.mem_cons_self (aeneasGcdDom_empty a b)

/-- Totality on Kraken AArch64 `byteSem` for verbatim Charon `aeneas_gcd(a, b)`. -/
public theorem aeneasGcd_arm64_exists_returns (a b : UInt64) :
    ∃ obs, aeneasGcdImg.image.Returns byteSem "aeneas_gcd" (aeneasGcdAbi a b) #[] obs ∧
      (aeneasGcdProc a b).Returns #[] obs ∧ aeneasGcdPost a b #[] obs :=
  aeneasGcdReal.exists_returns (P := aeneasGcdProc a b) List.mem_cons_self
    (aeneasGcdDom_empty a b)

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRustSpec.mrSpecGcd_arm64_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mrSpecGcd_arm64_spec

/--
info: 'LeanQbe.T.Arm64.Examples.NativeMiniRustSpec.aeneasGcd_arm64_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms aeneasGcd_arm64_spec

end LeanQbe.T.Arm64.Examples.NativeMiniRustSpec
