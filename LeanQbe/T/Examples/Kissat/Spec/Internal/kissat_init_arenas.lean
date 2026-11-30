/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_init_arenas` (`Spec.Internal.kissat_init_arenas`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint `FullHdr` contract for `kissat_init_arenas(h, hdr_addr, max_v, avail_dyn)`. -/
@[expose] def kissatInitArenasSpec : Spec [i64, i64, i64, i64] [] :=
  fun (hp, hdr_addr, max_v, avail_dyn, ()) m Q _ =>
    ∃ (hd : FullHdr) (R : Mem 64 → Prop),
      max_v.toNat < 2 * dimacsBound ∧
      hd.delayed_cap.toNat < dimacsBound ∧
      hd.extend_cap.toNat < dimacsBound ∧
      (Eq (hd.At hp) ⋆ R) m ∧
      ∀ m',
        (Eq ((initArenasUpd hd hdr_addr max_v.toNat avail_dyn.toNat).At hp) ⋆ R) m' →
        Q () m'

theorem kissatInitArenasSpec_xfree : Spec.XFree kissatInitArenasSpec := by xfree

end LeanQbe.T.Examples.Kissat.Spec.Internal
