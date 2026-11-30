/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_fixed_bytes` (`Spec.Internal.kissat_fixed_bytes`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref

/-- Small-footprint contract for `kissat_fixed_bytes(max_v)`. -/
@[expose] def kissatFixedBytesSpec : Spec [i64] [i64] := fun (max_v, ()) m Q _ =>
  max_v.toNat < 2 * dimacsBound ∧ Q (BitVec.ofNat 64 (fullFixedBytes max_v.toNat), ()) m

theorem kissatFixedBytesSpec_xfree : Spec.XFree kissatFixedBytesSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Internal
