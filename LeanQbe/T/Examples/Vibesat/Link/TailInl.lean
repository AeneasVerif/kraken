/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlinePlanSeg
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.Cardinality
public import LeanQbe.T.Examples.Vibesat.Src.Search
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
meta import LeanQbe.T.Examples.Vibesat.Src.Cardinality
meta import LeanQbe.T.Examples.Vibesat.Src.Search

/-!
# Flat-Materialized Tail Segment (`Vibesat.Link.TailInl`)

Declarative `inline_seg!` materializing the `25` Vibesat host tail functions
(`(XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns`) with an empty inline plan
(`[]`), emitting `inl.flatFns`, `inl.fns`, `inl.fns_flat_eq`, and `inl.inl_eq` for `seg_cert!`.
Zero ISA imports (`M4`-clean).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Link.TailInl

open LeanQbe.T
open LeanQbe.T.Examples.Vibesat.Src
open scoped LeanQbe.T

/-- Source tail function list (`(XorGaussWasm ++ Cardinality) ++ Vibesat.Src.Search`, `25` fns). -/
@[expose] def tailSrcFns : List Fn :=
  (XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns

/-- Intra-tail inline plan inlining `vibesat_simplify_m6` into `vibesat_search_m6` and
`vibesat_solve_bytes_wasm` into `vibesat_solve_bytes` to preserve the `1648 B` Arm64 and
`1816 B` x64 entry stack budgets. -/
@[expose] def tailPlan : InlPlan :=
  [("vibesat_search_m6", ["vibesat_simplify_m6"]),
   ("vibesat_solve_bytes", ["vibesat_solve_bytes_wasm"])]

/-- Empty export list for tail segment. -/
@[expose] def emptyExports : List Fn := []

inline_seg! inl tailSrcFns
  (plan := tailPlan)
  (exports := emptyExports)

/-- Helper functions `f0..f8` (`vg_rd32..vg_clear_marks`, stack bound `0` on both ISAs). -/
@[expose] noncomputable def s0Fns : List Fn :=
  [inl.fn.f0, inl.fn.f1, inl.fn.f2, inl.fn.f3, inl.fn.f4,
   inl.fn.f5, inl.fn.f6, inl.fn.f7, inl.fn.f8]

/-- Phase-2/3 export and checker functions `f9..f12` (`vibesat_export_vin1..vg_check_bin_evs`). -/
@[expose] noncomputable def s1Fns : List Fn :=
  [inl.fn.f9, inl.fn.f10, inl.fn.f11, inl.fn.f12]

/-- Deriv/commit/Wasm wrapper and Cardinality functions `f13..f19`
(`vg_check_deriv_steps..vibesat_card_refute`). -/
@[expose] noncomputable def s2Fns : List Fn :=
  [inl.fn.f13, inl.fn.f14, inl.fn.f15, inl.fn.f16, inl.fn.f17, inl.fn.f18, inl.fn.f19]

/-- Top-level Search functions `f20..f24` (`vibesat_preprocess_m6..vibesat_solve_bytes`). -/
@[expose] noncomputable def s3Fns : List Fn :=
  [inl.fn.f20, inl.fn.f21, inl.fn.f22, inl.fn.f23, inl.fn.f24]

/-- Partition equality `inl.fns = s0Fns ++ s1Fns ++ s2Fns ++ s3Fns`. -/
theorem inl_fns_split_eq : inl.fns = s0Fns ++ s1Fns ++ s2Fns ++ s3Fns := rfl

/-- Zero-stack helper bounds `f0..f8` shared across x64 and Arm64. -/
@[expose] def vgHelperExt : List (SigEntry × Nat) :=
  [(("vg_rd32", [i64, i64], [i32]), 0),
   (("vg_wr32", [i64, i64, i32], []), 0),
   (("vg_rd16", [i64, i64], [i32]), 0),
   (("vg_wr16", [i64, i64, i32], []), 0),
   (("vg_rd8", [i64, i64], [i32]), 0),
   (("vg_wr8", [i64, i64, i32], []), 0),
   (("vg_popcnt32", [i32], [i32]), 0),
   (("vg_expected_mask", [i32, i32], [i32]), 0),
   (("vg_clear_marks", [i64, i64, i64], []), 0)]

/-- Stack bounds for `f9..f12` (`176, 96, 224, 128`) matching both x64 and Arm64. -/
@[expose] def vgPhase3Ext : List (SigEntry × Nat) :=
  [(("vibesat_export_vin1", [i64, i64, i64], [.bool, i32, i32]), 176),
   (("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), 96),
   (("vg_check_clause_evs", [i64, i64, i64, i64], [.bool]), 224),
   (("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]), 128)]

end LeanQbe.T.Examples.Vibesat.Link.TailInl
