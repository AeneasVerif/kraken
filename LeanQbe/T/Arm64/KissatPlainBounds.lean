module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.KissatPlainOracle

/-!
# AAPCS64 Arm64 Exported Stack-Bound Prefix Table for `plainFns`

Aliases `plainAllExt : List (SigEntry × Nat)` onto `KissatPlainOracle.allExt` across all `59`
functions in `plainFns`, preserving downstream slices with zero `MainHints` or `Spill` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatPlainBounds

open LeanQbe.T

/-- Pre-verified callee accumulator `(sig, stackBound)` covering all `59` `plainFns` on Arm64. -/
@[expose] def plainAllExt : List (SigEntry × Nat) :=
  KissatPlainOracle.allExt

/-- Pre-verified callee accumulator `(sig, stackBound)` covering `plainFns.take k`. -/
@[expose] def plainExtPrefix (k : Nat) : List (SigEntry × Nat) :=
  plainAllExt.drop (59 - k)

end LeanQbe.T.Arm64.KissatPlainBounds
