/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `bv_write_clause_end` (`Proofs.Tseitin.bv_write_clause_end`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

/-- WP soundness proof for `bv_write_clause_end` against `bvWriteClauseEndSpec`. -/
public theorem bv_write_clause_end_wp (Γ : Env) :
    ∀ xs m Q X, bvWriteClauseEndSpec xs m Q X →
      Func.wp Γ bv_write_clause_end_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  rw [show (2 : Nat) = 1 + 1 from rfl, region_split (by decide)] at hm
  have h48 : Int.toBytes 1 (48#8 : BitVec 8).toInt = [asciiZero] := rfl
  have h10 : Int.toBytes 1 (10#8 : BitVec 8).toInt = [asciiNewline] := rfl
  sym =>
    fsteps
    ftactic =>
      rw [show [asciiZero, asciiNewline] = [asciiZero] ++ [asciiNewline] from rfl,
        bytes_append_split p [asciiZero] [asciiNewline] 1 rfl (by decide), ← h48, ← h10]
      fperm!

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
