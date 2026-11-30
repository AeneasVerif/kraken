/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Hdr
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Base Helpers for `Spec.Tseitin.*` (`Spec.Tseitin.Base`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Tseitin

public section

/-- Convert raw C0 byte marks (`0` vs non-zero) to `Array Bool` for `Ref.Tseitin`. -/
@[expose] def marksToBool (marks : List UInt8) : Array Bool :=
  (marks.map (· != 0)).toArray

end

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin
