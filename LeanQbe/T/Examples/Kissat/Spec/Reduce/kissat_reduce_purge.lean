/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base

/-!
# Specification of `kissat_reduce_purge` (`Spec.Reduce.kissat_reduce_purge`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reduce

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint (`ArrSet`-framed) specification of `kissat_reduce_purge(h)`: forced
non-compacting clause purge over the `21`-array footprint `reducePurgeArrays`, preserving
`FullHdr.CfgEq` and `F_cur`. -/
@[expose] def reducePurgeSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (R : Mem 64 → Prop),
      ReducePurgeInvW F0 F_cur hp h ext vs ∧
      (ReducePurgeMem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        ReducePurgePost F0 F_cur hp h h' ext' vs vs' r →
        (ReducePurgeMem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

theorem reducePurgeSpec_xfree : Spec.XFree reducePurgeSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Reduce
