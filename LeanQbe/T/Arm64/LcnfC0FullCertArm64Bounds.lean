module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.LcnfC0FullCertArm64Oracle

/-!
# Exported Stack-Bound Prefix Table for `rtC0CoreMod` (AAPCS64 Arm64)

Aliases `rtC0CoreArm64AllExt : List (SigEntry × Nat)` onto `LcnfC0FullCertArm64Oracle.allExt`
across all `80` functions in `rtC0CoreMod.fns` on `armTarget` (`exits := ["lcnf_panic"]`,
`nX := 64`), with zero `MainHints` or `Spill` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-- Pre-verified callee accumulator `(sig, stackBound)` covering all `80` functions of
`rtC0CoreMod` on `armTarget`. -/
@[expose] def rtC0CoreArm64AllExt : List (SigEntry × Nat) :=
  LcnfC0FullCertArm64Oracle.allExt

/-- Pre-verified callee accumulator `(sig, stackBound)` covering `rtC0CoreMod.fns.take k`. -/
@[expose] def rtC0Arm64ExtBefore (k : Nat) : List (SigEntry × Nat) :=
  rtC0CoreArm64AllExt.drop (80 - k)

end LeanQbe.T.Arm64
