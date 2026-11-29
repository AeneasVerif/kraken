/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Heap Invariants & Footprint (`Spec.Heap.Base`)

Shared well-formedness predicate `HeapOk` and spatial footprint abbreviation `HeapMem` for the
`4` functions in `Src/Heap.lean` (zero `Spec` function contracts, zero `Src.*` imports, zero
`Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Heap

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Well-formedness of `(h, heap, pos, score)` for binary max-heap operations:
`cur_vars < 2^32` (fits in `u32`, so `(u32)` index casts in `push`/`bubble_down` never truncate)
and all three arrays cover `[0 ..< cur_vars)`. -/
structure HeapOk (h : FullHdr) (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) : Prop where
  cur_vars_lt : h.cur_vars.toNat < 2 ^ 32
  hp_len : h.cur_vars.toNat ≤ hp.length
  ps_len : h.cur_vars.toNat ≤ ps.length
  sc_len : h.cur_vars.toNat ≤ sc.length

/-- Spatial footprint of VSIDS binary max-heap operations: `FullHdr` at `p`, `heap` (`i32[]`),
`pos` (`i32[]`), and read-only `score` (`i64[]`). -/
abbrev HeapMem (p : BitVec 64) (h : FullHdr)
    (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) : Mem 64 → Prop :=
  Eq (h.At p) ⋆ array (t := i32) h.heap hp ⋆ array (t := i32) h.pos ps ⋆ array64 h.score sc

end LeanQbe.T.Examples.Kissat.Spec.Heap
