/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_init_header` (`Spec.Internal.kissat_init_header`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `FullHdr` contract for `kissat_init_header(h, mv, max_v, fuel)`. -/
@[expose] def kissatInitHeaderSpec : Spec [i64, i64, i64, i64] [] :=
  fun (hp, mv, max_v, fuel, ()) m Q _ =>
    ∃ (hd : FullHdr) (R : Mem 64 → Prop),
      (Eq (hd.At hp) ⋆ R) m ∧
      ∀ m', (Eq ((initHeaderUpd hd mv max_v fuel).At hp) ⋆ R) m' → Q () m'

theorem kissatInitHeaderSpec_xfree : Spec.XFree kissatInitHeaderSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Internal
