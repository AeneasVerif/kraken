/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `r2_cmp_byte_slices` (`Runtime.Spec.Containers.r2_cmp_byte_slices`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `r2_cmp_byte_slices(ap, la, bp, lb) -> ord`: lexicographical compare (`0=lt, 1=eq, 2=gt`). -/
@[expose] public def r2CmpByteSlicesSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ap, la, bp, lb, ()) m Q _ =>
  ∃ (bsA bsB : List UInt8) (RA RB : Mem 64 → Prop),
    bsA.length = la.toNat ∧ bsB.length = lb.toNat ∧
    (bytes ap bsA ⋆ RA) m ∧ (bytes bp bsB ⋆ RB) m ∧
    Q (cmpByteSlices bsA bsB, ()) m

public theorem r2CmpByteSlicesSpec_xfree : Spec.XFree r2CmpByteSlicesSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
