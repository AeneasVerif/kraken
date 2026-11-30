/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_clause_end
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_write_clause_end` (`Proofs.Tseitin.bv_write_clause_end`)

Proves `bv_write_clause_end_wp` (`Γ`-parametric `Func.wp` soundness for `bv_write_clause_end`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

@[local framecalc ←] private theorem bytes_cons2_fc (a : BitVec 64) (x y : UInt8)
    (xs : List UInt8) (hfit : FC.Later (1 + (y :: xs).length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a [x] ⋆ bytes (a + BitVec.ofNat 64 1) (y :: xs)) m) :
    bytes a (x :: y :: xs) m :=
  FC.bytes_append_imp a [x] (y :: xs) hfit m h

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
    framecalc

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
