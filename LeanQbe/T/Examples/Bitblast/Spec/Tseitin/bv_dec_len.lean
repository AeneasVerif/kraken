/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.Base

/-!
# Spec for `bv_dec_len` (`Spec.Tseitin.bv_dec_len`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Tseitin

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src

public section

/-- Canonical spec for `bv_dec_len(v)`. -/
@[expose] def bvDecLenSpec : Spec [i32] [i64] :=
  fun ⟨v, ⟨⟩⟩ m Q _X =>
    Q (BitVec.ofNat 64 (natToBytes v.toNat).length, ⟨⟩) m

theorem bvDecLenSpec_xfree : bvDecLenSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin
