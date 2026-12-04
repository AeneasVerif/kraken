module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.LcnfC0FullCertX64Oracle

/-!
# Exported Stack-Bound Prefix Table for `rtC0CoreMod`

Aliases `rtC0CoreAllExt : List (SigEntry × Nat)` onto `LcnfC0FullCertX64Oracle.allExt` across
all `80` functions in `rtC0CoreMod.fns` on `x64Target` (`exits := ["lcnf_panic"]`, `nX := 64`),
preserving `Bootstrap0.Mod0` and downstream slices with zero `MainHints` or `Spill` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T

/-- Pre-verified callee accumulator `(sig, stackBound)` covering all `80` functions of
`rtC0CoreMod` on `x64Target`. -/
@[expose] def rtC0CoreAllExt : List (SigEntry × Nat) :=
  LcnfC0FullCertX64Oracle.allExt

/-- Pre-verified callee accumulator `(sig, stackBound)` covering `rtC0CoreMod.fns.take k`. -/
@[expose] def rtC0ExtBefore (k : Nat) : List (SigEntry × Nat) :=
  rtC0CoreAllExt.drop (80 - k)

end LeanQbe.T.Amd64
