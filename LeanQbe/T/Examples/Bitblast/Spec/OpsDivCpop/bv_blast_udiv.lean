/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.Base
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_udiv_umod

/-!
# Spec for `bv_blast_udiv` (`Spec.OpsDivCpop.bv_blast_udiv`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec

public section

/-- Canonical spec for `bv_blast_udiv`. -/
@[expose] def bvBlastUdivSpec : Spec [i64, i32, i32, i32] [i32] :=
  fun ⟨h, n_off, d_off, w, ⟨⟩⟩ m Q X =>
    bvBlastUdivUmodSpec ⟨h, n_off, d_off, w, 0#32, ⟨⟩⟩ m Q X

theorem bvBlastUdivSpec_xfree : bvBlastUdivSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
