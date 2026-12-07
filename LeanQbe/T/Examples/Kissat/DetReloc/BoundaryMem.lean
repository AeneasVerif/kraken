/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.SolverSpec
public import LeanQbe.T.Examples.Kissat.DetReloc.PlacementHelpers
public import LeanQbe.T.Det.Frame
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes

/-!
# Kissat Boundary Memory & Alignment Primitives (`Kissat.DetReloc.BoundaryMem`)

Lightweight leaf lemmas (`bv64_mod8_0`, `bytes_At_inter_empty`, `solveBytesSpec_mem`) shared by
`BoundaryCore` and `PlacementBridge`, decoupling `PlacementBridge` from `BoundaryCallees` and
`BoundaryCore`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

public theorem bv64_mod8_0 {w : BitVec 64} (hw : w.toNat % 8 = 0) :
    ((8 - (w &&& 7) &&& 7 : BitVec 64)) = 0 := by
  have h0 : (w &&& 7 : BitVec 64) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0 : BitVec 64).toNat = 0 from rfl]
    omega
  rw [h0]
  decide

public theorem bytes_At_inter_empty {p₁ p₂ : BitVec 64} {bs₁ bs₂ : List UInt8}
    (h1 : p₁.toNat + bs₁.length < 2 ^ 64) (h2 : p₂.toNat + bs₂.length < 2 ^ 64)
    (hdj : DisjointBytes p₁ bs₁.length p₂ bs₂.length) :
    (bs₁.At p₁).inter (bs₂.At p₂) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]
  intro a ha
  rw [inter_eq, mem_inter_iff, mem_At_iff, mem_At_iff] at ha
  rcases ha with ⟨⟨i, hi, rfl⟩, ⟨j, hj, hij⟩⟩
  have hnat := congrArg BitVec.toNat hij
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  rcases hdj with h0 | h0 | hlt | hlt <;> omega

public theorem solveBytesSpec_mem {inPtr workPtr : BitVec 64}
    {cnfBytes w : List UInt8} {wlen : Nat}
    (hwl : w.length = wlen)
    (hin_fit : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hw_fit : workPtr.toNat + wlen < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen) :
    (bytes inPtr cnfBytes ⋆ region workPtr wlen ⋆ emp)
      ((cnfBytes.At inPtr).union (w.At workPtr)) := by
  subst hwl
  have hdisj := bytes_At_inter_empty hin_fit hw_fit hdj
  have hm_b : (bytes inPtr cnfBytes ⋆ bytes workPtr w) ((cnfBytes.At inPtr).union (w.At workPtr)) :=
    sep_iff.mpr ⟨cnfBytes.At inPtr, w.At workPtr, rfl, hdisj, rfl, rfl⟩
  have hreg : (bytes inPtr cnfBytes ⋆ region workPtr w.length)
      ((cnfBytes.At inPtr).union (w.At workPtr)) :=
    sep_mono_r (fun _ hb => bytes_to_region hb) hm_b
  rwa [sep_emp]

end LeanQbe.T.Examples.Kissat.DetReloc
