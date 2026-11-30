/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kitten_max_vars` (`Spec.Kitten.kitten_max_vars`)

Pure `FullMem`-free contract (`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Kitten

open LeanQbe.T

/-- Pure contract for `kitten_max_vars(cap)`. -/
@[expose] def kittenMaxVarsSpec : Spec [i64] [i64] := fun (cap, ()) m Q _ =>
  Q (BitVec.ofNat 64 (kittenMaxVars cap.toNat), ()) m

end LeanQbe.T.Examples.Kissat.Spec.Kitten
