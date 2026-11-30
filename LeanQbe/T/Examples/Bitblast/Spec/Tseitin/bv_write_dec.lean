/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.Base

/-!
# Spec for `bv_write_dec` (`Spec.Tseitin.bv_write_dec`)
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

/-- Canonical spec for `bv_write_dec(p, v)`. -/
@[expose] def bvWriteDecSpec : Spec [i64, i32] [i64] :=
  fun ⟨p, v, ⟨⟩⟩ m Q _X =>
    let bs := natToBytes v.toNat
    ∃ R : Mem 64 → Prop,
      p.toNat + bs.length < 2 ^ 64 ∧
      (region p bs.length ⋆ R) m ∧
      ∀ m' : Mem 64,
        (bytes p bs ⋆ R) m' →
        Q (p + BitVec.ofNat 64 bs.length, ⟨⟩) m'

theorem bvWriteDecSpec_xfree : bvWriteDecSpec.XFree :=
  fun _ _ _ _ _ h => h

end

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin
