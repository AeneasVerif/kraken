/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.Base

/-!
# Spec for `bv_lit_bytes` (`Spec.Tseitin.bv_lit_bytes`)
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

/-- Canonical spec for `bv_lit_bytes(lit)`. -/
@[expose] def bvLitBytesSpec : Spec [i32] [i64] :=
  fun ⟨lit, ⟨⟩⟩ m Q _X =>
    Q (BitVec.ofNat 64 (encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length, ⟨⟩) m

theorem bvLitBytesSpec_xfree : bvLitBytesSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin
