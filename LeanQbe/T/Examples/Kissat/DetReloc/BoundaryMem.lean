/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.BoundaryKit
public import LeanQbe.T.Examples.Kissat.DetReloc.SolverSpec
public import LeanQbe.T.Examples.Kissat.DetReloc.PlacementHelpers

/-!
# Kissat Boundary Memory & Alignment Primitives (`Kissat.DetReloc.BoundaryMem`)

Lightweight leaf wrappers (`bv64_mod8_0`, `bytes_At_inter_empty`, `solveBytesSpec_mem`) delegating
to `LeanQbe.T.Det.BoundaryKit`, shared by `BoundaryCore` and `PlacementBridge`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Det.BoundaryKit
open scoped LeanQbe.T.FC

public theorem bv64_mod8_0 {w : BitVec 64} (hw : w.toNat % 8 = 0) :
    ((8 - (w &&& 7) &&& 7 : BitVec 64)) = 0 :=
  LeanQbe.T.Det.BoundaryKit.bv64_mod8_0 hw

public theorem bytes_At_inter_empty {p₁ p₂ : BitVec 64} {bs₁ bs₂ : List UInt8}
    (h1 : p₁.toNat + bs₁.length < 2 ^ 64) (h2 : p₂.toNat + bs₂.length < 2 ^ 64)
    (hdj : DisjointBytes p₁ bs₁.length p₂ bs₂.length) :
    (bs₁.At p₁).inter (bs₂.At p₂) = ∅ :=
  LeanQbe.T.Det.BoundaryKit.bytes_At_inter_empty h1 h2 hdj

public theorem solveBytesSpec_mem {inPtr workPtr : BitVec 64}
    {cnfBytes w : List UInt8} {wlen : Nat}
    (hwl : w.length = wlen)
    (hin_fit : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hw_fit : workPtr.toNat + wlen < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen) :
    (bytes inPtr cnfBytes ⋆ region workPtr wlen ⋆ emp)
      ((cnfBytes.At inPtr).union (w.At workPtr)) :=
  LeanQbe.T.Det.BoundaryKit.solveBytesSpec_mem hwl hin_fit hw_fit hdj

end LeanQbe.T.Examples.Kissat.DetReloc
