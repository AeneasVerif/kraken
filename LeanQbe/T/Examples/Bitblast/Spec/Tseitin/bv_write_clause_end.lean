/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.Base

/-!
# Spec for `bv_write_clause_end` (`Spec.Tseitin.bv_write_clause_end`)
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

/-- Canonical spec for `bv_write_clause_end(p)`. -/
@[expose] def bvWriteClauseEndSpec : Spec [i64] [i64] :=
  fun ⟨p, ⟨⟩⟩ m Q _X =>
    ∃ R : Mem 64 → Prop,
      p.toNat + 2 < 2 ^ 64 ∧
      (region p 2 ⋆ R) m ∧
      ∀ m' : Mem 64,
        (bytes p [asciiZero, asciiNewline] ⋆ R) m' →
        Q (p + 2#64, ⟨⟩) m'

theorem bvWriteClauseEndSpec_xfree : bvWriteClauseEndSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin
