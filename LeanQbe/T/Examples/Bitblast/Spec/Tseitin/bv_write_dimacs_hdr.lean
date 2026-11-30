/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.Base

/-!
# Spec for `bv_write_dimacs_hdr` (`Spec.Tseitin.bv_write_dimacs_hdr`)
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

/-- Canonical spec for `bv_write_dimacs_hdr(p, mv, nc)`. -/
@[expose] def bvWriteDimacsHdrSpec : Spec [i64, i32, i32] [i64] :=
  fun ⟨p, mv, nc, ⟨⟩⟩ m Q _X =>
    let bs := dimacsHeaderPrefix ++ natToBytes mv.toNat ++ [asciiSpace] ++
      natToBytes nc.toNat ++ [asciiNewline]
    ∃ R : Mem 64 → Prop,
      p.toNat + bs.length < 2 ^ 64 ∧
      (region p bs.length ⋆ R) m ∧
      ∀ m' : Mem 64,
        (bytes p bs ⋆ R) m' →
        Q (p + BitVec.ofNat 64 bs.length, ⟨⟩) m'

theorem bvWriteDimacsHdrSpec_xfree : bvWriteDimacsHdrSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin
