/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Bitblast.Src.Header
import LeanQbe.T.Examples.Bitblast.Src.HeaderElab
meta import LeanQbe.T.Examples.Bitblast.Src.Header

/-!
# Split Bitblast C0 Module (`Bitblast/Src/Split.lean`)

Splits the `64`-function `bitblastFns` list cleanly into:
- `bbCoreFns` (`63` pure AIG/Tseitin/op-blasting fns, `0` Kissat dependency, shared across
  `Kissat+Bitblast` and `Bitblast+Arisca`), and
- `bvSolveBytesFn` (the `64`th entry function `"bv_solve_bytes"`, sole caller of
  `kissat_solve_bytes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Src.Split

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full

public section

theorem bitblastFns_ne_nil : bitblastFns ≠ [] := by
  simp [bitblastFns, Driver.fns, Driver.driver_fns]

/-- Top-level `bv_solve_bytes` C0 function (`bitblastFns.getLast`). -/
@[expose] def bvSolveBytesFn : Fn :=
  bitblastFns.getLast bitblastFns_ne_nil

/-- Shared `63`-function Bitblast core (`bitblastFns.dropLast`, zero `kissat_solve_bytes` calls). -/
@[expose] def bbCoreFns : List Fn :=
  bitblastFns.dropLast

/-- Closed `63`-function acyclic module for the shared Bitblast core (`0` externs, `0` exits). -/
@[expose] def bbCoreModule : LeanQbe.T.Module :=
  { fns := bbCoreFns, externs := [], exits := [] }

/-- Entry module containing solely `bv_solve_bytes` with extern `kissat_solve_bytes`. -/
@[expose] def bbKEntryModule : LeanQbe.T.Module :=
  { fns := [bvSolveBytesFn], externs := bitblastExterns, exits := [] }

theorem bitblastFns_split : bitblastFns = bbCoreFns ++ [bvSolveBytesFn] := by
  simpa [bbCoreFns, bvSolveBytesFn, List.concat_eq_append] using
    (List.dropLast_concat_getLast bitblastFns_ne_nil).symm

theorem bitblastFns_length : bitblastFns.length = 64 := rfl

theorem bbCoreFns_length : bbCoreFns.length = 63 := by
  rw [bbCoreFns, List.length_dropLast, bitblastFns_length]

theorem bbCoreFns_eq_take : bbCoreFns = bitblastFns.take 63 := by
  rw [bbCoreFns, List.dropLast_eq_take, bitblastFns_length]

theorem bvSolveBytesFn_eq_drop : [bvSolveBytesFn] = bitblastFns.drop 63 := by
  have h := congrArg (List.drop 63) bitblastFns_split
  rw [List.drop_append] at h
  simp [bbCoreFns_length] at h
  exact h.symm

theorem bvSolveBytesFn_name : bvSolveBytesFn.name = "bv_solve_bytes" := by
  decide

theorem bvSolveBytesFn_as : bvSolveBytesFn.as = [i64, i64, i64, i64, i64] := by
  decide

theorem bvSolveBytesFn_rs : bvSolveBytesFn.rs = [i64] := by
  decide

theorem bbCoreModule_checkAcyclic : bbCoreModule.checkAcyclic = true := by
  bitblast_kernel_rfl

theorem bbCoreModule_wf : ∀ f ∈ bbCoreModule.fns, f.Wf := fun f hf =>
  bitblastModule_wf f (by
    rw [bitblastModule_fns, bitblastFns_split]
    exact List.mem_append_left _ hf)

end

end LeanQbe.T.Examples.Bitblast.Src.Split
