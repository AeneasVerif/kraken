/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Spec.CertCheck
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Data.BitVec.Lemmas
import Init.Omega
import Init.Grind
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Witness-Bridge Discharges (Part 2): AABB BVH Construction, Cover Trees, & `hBvhModels`
  (`BRep/Proofs/MasterBridgeBvh.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` ISA imports) reusable witness-bridge discharge library
for `MasterSoundness.lean` and the arch-independent BVH preconditions of `NativeBRepSoundness`:
1. Order-key AABB constructors (`ivBox3KeysOfF64Bits`, exact integer IEEE-754 order keys) and
   per-node box enclosure invariant `BvhNodesBoxSound`.
2. Single-leaf (`mkSingletonBvh`) and arbitrary multi-level binary BVH tree (`BvhTree`,
   `BvhTree.flatten`) with proven `BvhTreeCoverWf`, `BvhNodesBoxSound`
   (via `ivbox3Keys_union_sound`), and root enclosure `hRootEncA` / `hRootEncB` directly from
   rational Bézier control nets via `bezier_convex_hull_sound`!
3. Disjointness witness bridge (`BvhLeafDisjCert` / `hBvhModels` discharge!) from:
   - `IvBox3Keys.overlaps = false` (`Tier0Math.ivbox3Keys_overlaps_false_sound`),
   - `Box3Rat.overlaps = false` (`Set3Math.box3_disjoint_of_overlaps_false`),
   - 14-DOP separation (`Tier0Math.dop14_disjoint_sound`), and
   - separating coordinate axis.
4. Bottom-up cover-step soundness (`BvhCoverStepsValid` + `BvhTreeCoverWf` → `hBvhRootDisj`) and
   direct multi-level `BvhTree` pair root-disjointness discharge!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Order-Key AABB Helpers & Per-Node Box Enclosure Invariant -/

/-- Per-node AABB soundness invariant matching `BvhNodeAt`: every node has a well-formed finite
order-key box enclosing its `pointSet` in `ℝ³`. -/
@[expose] public def BvhNodesBoxSound (nodes : List BvhNodeModel) : Prop :=
  ∀ n ∈ nodes, n.bbox.Wf ∧ ∀ pt : Pt3, n.pointSet pt → InBox3 pt n.bbox.toBox3Rat

/-- Exact IEEE-754 `binary64` canonical order-keys for common small integer coordinates. -/
@[expose] public def f64KeyNeg2 : BitVec 64 := 0x3FFFFFFFFFFFFFFF#64
@[expose] public def f64KeyNeg1 : BitVec 64 := 0x400FFFFFFFFFFFFF#64
@[expose] public def f64Key0    : BitVec 64 := 0x8000000000000000#64
@[expose] public def f64Key1    : BitVec 64 := 0xBFF0000000000000#64
@[expose] public def f64Key2    : BitVec 64 := 0xC000000000000000#64
@[expose] public def f64Key3    : BitVec 64 := 0xC008000000000000#64
@[expose] public def f64Key4    : BitVec 64 := 0xC010000000000000#64

private theorem dyadicVal_mul_two_pow_neg (k : Int) (s : Nat) :
    dyadicVal (k * ((2 ^ s : Nat) : Int)) (-(s : Int)) = (k : Rat) := by
  rw [dyadicVal_eq_zpow, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow]
  have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
  have hpos : (0 : Rat) < (2 : Rat) ^ s := Rat.pow_pos (by decide)
  have hne : ((2 : Rat) ^ s) ≠ 0 := fun h => by rw [h] at hpos; exact absurd hpos (by decide)
  rw [h2, Rat.zpow_neg, Rat.zpow_natCast, Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one]

private theorem keyToRat_eval_concrete (k : BitVec 64) :
    (k = f64Key0 → keyIsFinite k = true ∧ keyToRat k = 0) ∧
    (k = f64Key1 → keyIsFinite k = true ∧ keyToRat k = 1) ∧
    (k = f64Key2 → keyIsFinite k = true ∧ keyToRat k = 2) ∧
    (k = f64Key3 → keyIsFinite k = true ∧ keyToRat k = 3) ∧
    (k = f64Key4 → keyIsFinite k = true ∧ keyToRat k = 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; refine ⟨by decide, ?_⟩
    unfold keyToRat keyToF64Bits f64BitsToRat f64ExpBits f64FracBits f64SignBit f64Key0
    simp only [beq_self_eq_true, ↓reduceIte]
    exact dyadicVal_zero (-1074)
  · rintro rfl; refine ⟨by decide, ?_⟩
    unfold keyToRat keyToF64Bits f64BitsToRat f64ExpBits f64FracBits f64SignBit f64Key1
    have h0 : ((0xBFF0000000000000#64 : BitVec 64) == 0x8000000000000000#64) = false := by decide
    have h1 : ((0xBFF0000000000000#64 &&& 0x8000000000000000#64) != 0#64) = true := by decide
    have hx : (0xBFF0000000000000#64 ^^^ 0x8000000000000000#64) = 0x3FF0000000000000#64 := by decide
    simp only [h0, h1, hx, Bool.false_eq_true, ↓reduceIte]
    have he : ((0x3FF0000000000000#64 >>> 52) &&& 0x7FF#64).toNat = 1023 := by decide
    have hf : (0x3FF0000000000000#64 &&& 0xFFFFFFFFFFFFF#64).toNat = 0 := by decide
    have hs : ((0x3FF0000000000000#64 >>> 63) != 0#64) = false := by decide
    have hnz : (1023 == 0) = false := by decide
    simp only [he, hf, hs, hnz, Bool.false_eq_true, ↓reduceIte]
    have hm : Int.ofNat ((1 <<< 52) + 0) = 1 * ((2 ^ 52 : Nat) : Int) := by decide
    have hex : Int.ofNat 1023 - 1075 = -((52 : Nat) : Int) := by decide
    rw [hm, hex, dyadicVal_mul_two_pow_neg]; rfl
  · rintro rfl; refine ⟨by decide, ?_⟩
    unfold keyToRat keyToF64Bits f64BitsToRat f64ExpBits f64FracBits f64SignBit f64Key2
    have h0 : ((0xC000000000000000#64 : BitVec 64) == 0x8000000000000000#64) = false := by decide
    have h1 : ((0xC000000000000000#64 &&& 0x8000000000000000#64) != 0#64) = true := by decide
    have hx : (0xC000000000000000#64 ^^^ 0x8000000000000000#64) = 0x4000000000000000#64 := by decide
    simp only [h0, h1, hx, Bool.false_eq_true, ↓reduceIte]
    have he : ((0x4000000000000000#64 >>> 52) &&& 0x7FF#64).toNat = 1024 := by decide
    have hf : (0x4000000000000000#64 &&& 0xFFFFFFFFFFFFF#64).toNat = 0 := by decide
    have hs : ((0x4000000000000000#64 >>> 63) != 0#64) = false := by decide
    have hnz : (1024 == 0) = false := by decide
    simp only [he, hf, hs, hnz, Bool.false_eq_true, ↓reduceIte]
    have hm : Int.ofNat ((1 <<< 52) + 0) = 2 * ((2 ^ 51 : Nat) : Int) := by decide
    have hex : Int.ofNat 1024 - 1075 = -((51 : Nat) : Int) := by decide
    rw [hm, hex, dyadicVal_mul_two_pow_neg]; rfl
  · rintro rfl; refine ⟨by decide, ?_⟩
    unfold keyToRat keyToF64Bits f64BitsToRat f64ExpBits f64FracBits f64SignBit f64Key3
    have h0 : ((0xC008000000000000#64 : BitVec 64) == 0x8000000000000000#64) = false := by decide
    have h1 : ((0xC008000000000000#64 &&& 0x8000000000000000#64) != 0#64) = true := by decide
    have hx : (0xC008000000000000#64 ^^^ 0x8000000000000000#64) = 0x4008000000000000#64 := by decide
    simp only [h0, h1, hx, Bool.false_eq_true, ↓reduceIte]
    have he : ((0x4008000000000000#64 >>> 52) &&& 0x7FF#64).toNat = 1024 := by decide
    have hf : (0x4008000000000000#64 &&& 0xFFFFFFFFFFFFF#64).toNat = 2 ^ 51 := by decide
    have hs : ((0x4008000000000000#64 >>> 63) != 0#64) = false := by decide
    have hnz : (1024 == 0) = false := by decide
    simp only [he, hf, hs, hnz, Bool.false_eq_true, ↓reduceIte]
    have hm : Int.ofNat ((1 <<< 52) + 2 ^ 51) = 3 * ((2 ^ 51 : Nat) : Int) := by decide
    have hex : Int.ofNat 1024 - 1075 = -((51 : Nat) : Int) := by decide
    rw [hm, hex, dyadicVal_mul_two_pow_neg]; rfl
  · rintro rfl; refine ⟨by decide, ?_⟩
    unfold keyToRat keyToF64Bits f64BitsToRat f64ExpBits f64FracBits f64SignBit f64Key4
    have h0 : ((0xC010000000000000#64 : BitVec 64) == 0x8000000000000000#64) = false := by decide
    have h1 : ((0xC010000000000000#64 &&& 0x8000000000000000#64) != 0#64) = true := by decide
    have hx : (0xC010000000000000#64 ^^^ 0x8000000000000000#64) = 0x4010000000000000#64 := by decide
    simp only [h0, h1, hx, Bool.false_eq_true, ↓reduceIte]
    have he : ((0x4010000000000000#64 >>> 52) &&& 0x7FF#64).toNat = 1025 := by decide
    have hf : (0x4010000000000000#64 &&& 0xFFFFFFFFFFFFF#64).toNat = 0 := by decide
    have hs : ((0x4010000000000000#64 >>> 63) != 0#64) = false := by decide
    have hnz : (1025 == 0) = false := by decide
    simp only [he, hf, hs, hnz, Bool.false_eq_true, ↓reduceIte]
    have hm : Int.ofNat ((1 <<< 52) + 0) = 4 * ((2 ^ 50 : Nat) : Int) := by decide
    have hex : Int.ofNat 1025 - 1075 = -((50 : Nat) : Int) := by decide
    rw [hm, hex, dyadicVal_mul_two_pow_neg]; rfl

public theorem f64Key_canonical_facts :
    (keyIsFinite f64Key0 = true ∧ keyToRat f64Key0 = 0) ∧
    (keyIsFinite f64Key1 = true ∧ keyToRat f64Key1 = 1) ∧
    (keyIsFinite f64Key2 = true ∧ keyToRat f64Key2 = 2) ∧
    (keyIsFinite f64Key3 = true ∧ keyToRat f64Key3 = 3) ∧
    (keyIsFinite f64Key4 = true ∧ keyToRat f64Key4 = 4) :=
  ⟨(keyToRat_eval_concrete f64Key0).1 rfl,
   (keyToRat_eval_concrete f64Key1).2.1 rfl,
   (keyToRat_eval_concrete f64Key2).2.2.1 rfl,
   (keyToRat_eval_concrete f64Key3).2.2.2.1 rfl,
   (keyToRat_eval_concrete f64Key4).2.2.2.2 rfl⟩

/-- Build an `IvBox3Keys` directly from 6 raw finite IEEE-754 `binary64` bit patterns. -/
@[expose] public def ivBox3KeysOfF64Bits
    (xmin xmax ymin ymax zmin zmax : BitVec 64) : IvBox3Keys :=
  { xmin_k := f64BitsToKey xmin
    xmax_k := f64BitsToKey xmax
    ymin_k := f64BitsToKey ymin
    ymax_k := f64BitsToKey ymax
    zmin_k := f64BitsToKey zmin
    zmax_k := f64BitsToKey zmax }

public theorem ivBox3KeysOfF64Bits_wf
    {xmin xmax ymin ymax zmin zmax : BitVec 64}
    (hfx0 : f64BitsIsFinite xmin = true) (hfx1 : f64BitsIsFinite xmax = true)
    (hfy0 : f64BitsIsFinite ymin = true) (hfy1 : f64BitsIsFinite ymax = true)
    (hfz0 : f64BitsIsFinite zmin = true) (hfz1 : f64BitsIsFinite zmax = true)
    (hx : f64BitsToRat xmin ≤ f64BitsToRat xmax)
    (hy : f64BitsToRat ymin ≤ f64BitsToRat ymax)
    (hz : f64BitsToRat zmin ≤ f64BitsToRat zmax) :
    (ivBox3KeysOfF64Bits xmin xmax ymin ymax zmin zmax).Wf ∧
    (ivBox3KeysOfF64Bits xmin xmax ymin ymax zmin zmax).toBox3Rat =
      { xmin := f64BitsToRat xmin, xmax := f64BitsToRat xmax
      , ymin := f64BitsToRat ymin, ymax := f64BitsToRat ymax
      , zmin := f64BitsToRat zmin, zmax := f64BitsToRat zmax } := by
  have ⟨hx0F, hx0R⟩ := f64BitsToKey_finite_and_rat hfx0
  have ⟨hx1F, hx1R⟩ := f64BitsToKey_finite_and_rat hfx1
  have ⟨hy0F, hy0R⟩ := f64BitsToKey_finite_and_rat hfy0
  have ⟨hy1F, hy1R⟩ := f64BitsToKey_finite_and_rat hfy1
  have ⟨hz0F, hz0R⟩ := f64BitsToKey_finite_and_rat hfz0
  have ⟨hz1F, hz1R⟩ := f64BitsToKey_finite_and_rat hfz1
  refine ⟨?_, ?_⟩
  · unfold IvBox3Keys.Wf ivBox3KeysOfF64Bits
    dsimp only
    exact ⟨hx0F, hx1F, hy0F, hy1F, hz0F, hz1F,
      (key_le_iff_rat_le hx0F hx1F).mpr (by rw [hx0R, hx1R]; exact hx),
      (key_le_iff_rat_le hy0F hy1F).mpr (by rw [hy0R, hy1R]; exact hy),
      (key_le_iff_rat_le hz0F hz1F).mpr (by rw [hz0R, hz1R]; exact hz)⟩
  · unfold IvBox3Keys.toBox3Rat ivBox3KeysOfF64Bits
    dsimp only
    rw [hx0R, hx1R, hy0R, hy1R, hz0R, hz1R]

/-! ## 2. Single-Leaf & Multi-Level Binary AABB BVH Constructions -/

/-- Construct one leaf `BvhNodeModel` (`flags = 1#32`). -/
@[expose] public def mkLeafBvhNode (bbox : IvBox3Keys) (faceIdx : Nat) (S : Set3) : BvhNodeModel :=
  { bbox := bbox
    leftOrFirst := faceIdx
    rightOrCnt := 1
    flags := 1#32
    pointSet := S }

/-- Construct one internal `BvhNodeModel` (`flags = 0#32`). -/
@[expose] public def mkInternalBvhNode (bbox : IvBox3Keys) (leftIdx rightIdx : Nat)
    (S : Set3) : BvhNodeModel :=
  { bbox := bbox
    leftOrFirst := leftIdx
    rightOrCnt := rightIdx
    flags := 0#32
    pointSet := S }

/-- Single-leaf AABB BVH list `[leaf]`. -/
@[expose] public def mkSingletonBvh (bbox : IvBox3Keys) (S : Set3) : List BvhNodeModel :=
  [mkLeafBvhNode bbox 0 S]

public theorem mkSingletonBvh_coverWf (bbox : IvBox3Keys) (S : Set3) :
    BvhTreeCoverWf (mkSingletonBvh bbox S) := by
  intro k hk
  dsimp only
  intro hint
  simp only [mkSingletonBvh, List.length_singleton] at hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [mkSingletonBvh, List.getElem_cons_zero, mkLeafBvhNode] at hint
  exact absurd hint (by decide)

public theorem mkSingletonBvh_boxSound {bbox : IvBox3Keys} {S : Set3}
    (hWf : bbox.Wf) (hEnc : ∀ p, S p → InBox3 p bbox.toBox3Rat) :
    BvhNodesBoxSound (mkSingletonBvh bbox S) := by
  intro n hn
  simp only [mkSingletonBvh, List.mem_singleton] at hn
  rw [hn]
  exact ⟨hWf, hEnc⟩

public theorem mkSingletonBvh_rootEnc {bbox : IvBox3Keys} {B : BRepRef} {S : Set3}
    (hSub : ∀ p, GeomBoundary B p → S p) :
    ∀ (ha : 0 < (mkSingletonBvh bbox S).length) (p : Pt3),
      GeomBoundary B p → ((mkSingletonBvh bbox S)[0]'ha).pointSet p :=
  fun _ p hp => hSub p hp

/-- Inductive multi-level binary AABB BVH tree whose internal boxes are the sound `IvBox3Keys.union`
of their children and whose internal point sets are the union of their children's point sets. -/
public inductive BvhTree where
  | leaf (bbox : IvBox3Keys) (faceIdx : Nat) (pointSet : Set3)
  | node (left right : BvhTree)

@[expose] public def BvhTree.size : BvhTree → Nat
  | .leaf _ _ _ => 1
  | .node l r => 1 + l.size + r.size

@[expose] public def BvhTree.bbox : BvhTree → IvBox3Keys
  | .leaf b _ _ => b
  | .node l r => IvBox3Keys.union l.bbox r.bbox

@[expose] public def BvhTree.pointSet : BvhTree → Set3
  | .leaf _ _ S => S
  | .node l r => fun p => l.pointSet p ∨ r.pointSet p

/-- Leaf-level AABB enclosure invariant on a `BvhTree`. -/
@[expose] public def BvhTree.LeafSound : BvhTree → Prop
  | .leaf b _ S => b.Wf ∧ ∀ p : Pt3, S p → InBox3 p b.toBox3Rat
  | .node l r => l.LeafSound ∧ r.LeafSound

/-- Preorder flattening of a `BvhTree` into a contiguous `List BvhNodeModel` rooted at index
`base` (`flatten := flattenAt 0`). -/
@[expose] public def BvhTree.flattenAt (base : Nat) : BvhTree → List BvhNodeModel
  | .leaf b fi S => [mkLeafBvhNode b fi S]
  | .node l r =>
      let root := mkInternalBvhNode (IvBox3Keys.union l.bbox r.bbox)
        (base + 1) (base + 1 + l.size) (fun p => l.pointSet p ∨ r.pointSet p)
      root :: (l.flattenAt (base + 1) ++ r.flattenAt (base + 1 + l.size))

@[expose] public def BvhTree.flatten (t : BvhTree) : List BvhNodeModel :=
  t.flattenAt 0

public theorem bvhTree_size_pos (t : BvhTree) : 0 < t.size := by
  cases t <;> simp [BvhTree.size] <;> omega

public theorem bvhTree_flattenAt_length (t : BvhTree) (base : Nat) :
    (t.flattenAt base).length = t.size := by
  induction t generalizing base with
  | leaf _ _ _ => rfl
  | node l r ihl ihr =>
    simp only [BvhTree.flattenAt, BvhTree.size, List.length_cons, List.length_append, ihl, ihr]
    omega

public theorem bvhTree_flatten_length_pos (t : BvhTree) : 0 < t.flatten.length := by
  rw [BvhTree.flatten, bvhTree_flattenAt_length]
  exact bvhTree_size_pos t

public theorem bvhTree_flattenAt_head (t : BvhTree) (base : Nat)
    (h0 : 0 < (t.flattenAt base).length) :
    ((t.flattenAt base)[0]'h0).bbox = t.bbox ∧
    ((t.flattenAt base)[0]'h0).pointSet = t.pointSet := by
  cases t <;> simp [BvhTree.flattenAt, BvhTree.bbox, BvhTree.pointSet,
    mkLeafBvhNode, mkInternalBvhNode]

private def BvhTreeCoverWfAt (base : Nat) (nodes : List BvhNodeModel) : Prop :=
  ∀ (k : Nat) (hk : k < nodes.length),
    let n := nodes[k]'hk
    (n.flags &&& 1#32) = 0#32 →
    base ≤ n.leftOrFirst ∧ base ≤ n.rightOrCnt ∧
    ∃ (hl : n.leftOrFirst - base < nodes.length) (hr : n.rightOrCnt - base < nodes.length),
      ∀ pt : Pt3, n.pointSet pt →
        (nodes[n.leftOrFirst - base]'hl).pointSet pt ∨
        (nodes[n.rightOrCnt - base]'hr).pointSet pt

private theorem bvhTree_flattenAt_coverWfAt (t : BvhTree) (base : Nat) :
    BvhTreeCoverWfAt base (t.flattenAt base) := by
  induction t generalizing base with
  | leaf b fi S =>
    intro k hk
    dsimp only
    intro hint
    simp only [BvhTree.flattenAt, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [BvhTree.flattenAt, List.getElem_cons_zero, mkLeafBvhNode] at hint
    exact absurd hint (by decide)
  | node l r ihl ihr =>
    intro k hk
    dsimp only
    intro hint
    have hlLen : (l.flattenAt (base + 1)).length = l.size := bvhTree_flattenAt_length l (base + 1)
    have hrLen : (r.flattenAt (base + 1 + l.size)).length = r.size :=
      bvhTree_flattenAt_length r (base + 1 + l.size)
    have hlPos : 0 < l.size := bvhTree_size_pos l
    have hrPos : 0 < r.size := bvhTree_size_pos r
    let root := mkInternalBvhNode (IvBox3Keys.union l.bbox r.bbox)
      (base + 1) (base + 1 + l.size) (fun p => l.pointSet p ∨ r.pointSet p)
    let all := root :: (l.flattenAt (base + 1) ++ r.flattenAt (base + 1 + l.size))
    change k < all.length at hk
    change (all[k]'hk).flags &&& 1#32 = 0#32 at hint
    change base ≤ (all[k]'hk).leftOrFirst ∧ base ≤ (all[k]'hk).rightOrCnt ∧
      ∃ (hl : (all[k]'hk).leftOrFirst - base < all.length)
        (hr : (all[k]'hk).rightOrCnt - base < all.length),
        ∀ pt : Pt3, (all[k]'hk).pointSet pt →
          (all[(all[k]'hk).leftOrFirst - base]'hl).pointSet pt ∨
          (all[(all[k]'hk).rightOrCnt - base]'hr).pointSet pt
    cases k with
    | zero =>
      have hSubL : base + 1 - base = 1 := by omega
      have hSubR : base + 1 + l.size - base = l.size + 1 := by omega
      have hLlt : (all[0]'hk).leftOrFirst - base < all.length := by
        simp only [all, root, mkInternalBvhNode, List.getElem_cons_zero, List.length_cons,
          List.length_append, hlLen, hrLen]; omega
      have hRlt : (all[0]'hk).rightOrCnt - base < all.length := by
        simp only [all, root, mkInternalBvhNode, List.getElem_cons_zero, List.length_cons,
          List.length_append, hlLen, hrLen]; omega
      refine ⟨by simp [all, root, mkInternalBvhNode],
        by simp [all, root, mkInternalBvhNode]; omega, hLlt, hRlt, fun pt hpt => ?_⟩
      have hHeadL := (bvhTree_flattenAt_head l (base + 1) (by omega)).2
      have hHeadR := (bvhTree_flattenAt_head r (base + 1 + l.size) (by omega)).2
      have hGetL : all[(all[0]'hk).leftOrFirst - base]'hLlt =
          (l.flattenAt (base + 1))[0]'(by omega) := by
        simp only [all, root, mkInternalBvhNode, List.getElem_cons_zero, hSubL,
          List.getElem_cons_succ]
        exact List.getElem_append_left (by omega)
      have hGetR : all[(all[0]'hk).rightOrCnt - base]'hRlt =
          (r.flattenAt (base + 1 + l.size))[0]'(by omega) := by
        simp only [all, root, mkInternalBvhNode, List.getElem_cons_zero, hSubR,
          List.getElem_cons_succ]
        rw [List.getElem_append_right (by omega : (l.flattenAt (base + 1)).length ≤ l.size)]
        simp only [hlLen, Nat.sub_self]
      rw [hGetL, hGetR, hHeadL, hHeadR]
      exact hpt
    | succ j =>
      by_cases hj : j < (l.flattenAt (base + 1)).length
      · have hNode : all[j + 1]'hk = (l.flattenAt (base + 1))[j]'hj := by
          dsimp only [all]; rw [List.getElem_cons_succ, List.getElem_append_left hj]
        have hint' : ((l.flattenAt (base + 1))[j]'hj).flags &&& 1#32 = 0#32 := by
          rwa [← hNode]
        obtain ⟨hloL, hloR, hlLt, hrLt, hCov⟩ := ihl (base + 1) j hj hint'
        have hLlt' : (all[j + 1]'hk).leftOrFirst - base < all.length := by
          rw [hNode]; simp only [all, List.length_cons, List.length_append]; omega
        have hRlt' : (all[j + 1]'hk).rightOrCnt - base < all.length := by
          rw [hNode]; simp only [all, List.length_cons, List.length_append]; omega
        refine ⟨by rw [hNode]; omega, by rw [hNode]; omega, hLlt', hRlt', fun pt hpt => ?_⟩
        have hEqL : (all[j + 1]'hk).leftOrFirst - base =
            (((l.flattenAt (base + 1))[j]'hj).leftOrFirst - (base + 1)) + 1 := by
          rw [hNode]; omega
        have hEqR : (all[j + 1]'hk).rightOrCnt - base =
            (((l.flattenAt (base + 1))[j]'hj).rightOrCnt - (base + 1)) + 1 := by
          rw [hNode]; omega
        have hGL : all[(all[j + 1]'hk).leftOrFirst - base]'hLlt' =
            (l.flattenAt (base + 1))[
              ((l.flattenAt (base + 1))[j]'hj).leftOrFirst - (base + 1)]'hlLt := by
          simp only [hEqL]; dsimp only [all]
          rw [List.getElem_cons_succ, List.getElem_append_left hlLt]
        have hGR : all[(all[j + 1]'hk).rightOrCnt - base]'hRlt' =
            (l.flattenAt (base + 1))[
              ((l.flattenAt (base + 1))[j]'hj).rightOrCnt - (base + 1)]'hrLt := by
          simp only [hEqR]; dsimp only [all]
          rw [List.getElem_cons_succ, List.getElem_append_left hrLt]
        rw [hGL, hGR]
        rw [hNode] at hpt
        exact hCov pt hpt
      · have hjGe : (l.flattenAt (base + 1)).length ≤ j := by omega
        have hjR : j - (l.flattenAt (base + 1)).length <
            (r.flattenAt (base + 1 + l.size)).length := by
          simp only [all, List.length_cons, List.length_append] at hk; omega
        have hNode : all[j + 1]'hk =
            (r.flattenAt (base + 1 + l.size))[j - (l.flattenAt (base + 1)).length]'hjR := by
          dsimp only [all]; rw [List.getElem_cons_succ, List.getElem_append_right hjGe]
        have hint' : ((r.flattenAt (base + 1 + l.size))[
            j - (l.flattenAt (base + 1)).length]'hjR).flags &&& 1#32 = 0#32 := by
          rwa [← hNode]
        obtain ⟨hloL, hloR, hlLt, hrLt, hCov⟩ :=
          ihr (base + 1 + l.size) (j - (l.flattenAt (base + 1)).length) hjR hint'
        let n := (r.flattenAt (base + 1 + l.size))[j - (l.flattenAt (base + 1)).length]'hjR
        have hloLn : base + 1 + l.size ≤ n.leftOrFirst := hloL
        have hloRn : base + 1 + l.size ≤ n.rightOrCnt := hloR
        have hlLt' : n.leftOrFirst - (base + 1 + l.size) < r.size := by
          rw [← hrLen]; exact hlLt
        have hrLt' : n.rightOrCnt - (base + 1 + l.size) < r.size := by
          rw [← hrLen]; exact hrLt
        have hAllLen : all.length = 1 + l.size + r.size := by
          simp only [all, List.length_cons, List.length_append, hlLen, hrLen]; omega
        have hLlt' : (all[j + 1]'hk).leftOrFirst - base < all.length := by
          rw [hNode]; change n.leftOrFirst - base < all.length; omega
        have hRlt' : (all[j + 1]'hk).rightOrCnt - base < all.length := by
          rw [hNode]; change n.rightOrCnt - base < all.length; omega
        refine ⟨by rw [hNode]; change base ≤ n.leftOrFirst; omega,
          by rw [hNode]; change base ≤ n.rightOrCnt; omega, hLlt', hRlt', fun pt hpt => ?_⟩
        have hEqL : (all[j + 1]'hk).leftOrFirst - base = (n.leftOrFirst - (base + 1)) + 1 := by
          rw [hNode]; change n.leftOrFirst - base = _; omega
        have hEqR : (all[j + 1]'hk).rightOrCnt - base = (n.rightOrCnt - (base + 1)) + 1 := by
          rw [hNode]; change n.rightOrCnt - base = _; omega
        have hSubL2 : n.leftOrFirst - (base + 1) - (l.flattenAt (base + 1)).length =
            n.leftOrFirst - (base + 1 + l.size) := by rw [hlLen]; omega
        have hSubR2 : n.rightOrCnt - (base + 1) - (l.flattenAt (base + 1)).length =
            n.rightOrCnt - (base + 1 + l.size) := by rw [hlLen]; omega
        have hGL : all[(all[j + 1]'hk).leftOrFirst - base]'hLlt' =
            (r.flattenAt (base + 1 + l.size))[n.leftOrFirst - (base + 1 + l.size)]'hlLt := by
          simp only [hEqL]; dsimp only [all]
          rw [List.getElem_cons_succ, List.getElem_append_right (by rw [hlLen]; omega :
            (l.flattenAt (base + 1)).length ≤ n.leftOrFirst - (base + 1))]
          simp only [hSubL2]
        have hGR : all[(all[j + 1]'hk).rightOrCnt - base]'hRlt' =
            (r.flattenAt (base + 1 + l.size))[n.rightOrCnt - (base + 1 + l.size)]'hrLt := by
          simp only [hEqR]; dsimp only [all]
          rw [List.getElem_cons_succ, List.getElem_append_right (by rw [hlLen]; omega :
            (l.flattenAt (base + 1)).length ≤ n.rightOrCnt - (base + 1))]
          simp only [hSubR2]
        rw [hGL, hGR]
        rw [hNode] at hpt
        exact hCov pt hpt

/-- **Multi-Level Binary BVH `BvhTreeCoverWf` Discharge:** every flattened `BvhTree`
unconditionally satisfies `BvhTreeCoverWf`! -/
public theorem bvhTree_flatten_coverWf (t : BvhTree) : BvhTreeCoverWf t.flatten := by
  intro k hk
  dsimp only
  intro hint
  obtain ⟨_, _, hl, hr, hCov⟩ := bvhTree_flattenAt_coverWfAt t 0 k hk hint
  simp only [Nat.sub_zero] at hl hr hCov
  exact ⟨hl, hr, hCov⟩

/-- Soundness of root AABB enclosure across an arbitrary multi-level `BvhTree` (via
`Tier0Math.ivbox3Keys_union_sound`). -/
public theorem bvhTree_root_boxSound {t : BvhTree} (hL : t.LeafSound) :
    t.bbox.Wf ∧ ∀ p : Pt3, t.pointSet p → InBox3 p t.bbox.toBox3Rat := by
  induction t with
  | leaf b fi S => exact hL
  | node l r ihl ihr =>
    obtain ⟨hlWf, hlEnc⟩ := ihl hL.1
    obtain ⟨hrWf, hrEnc⟩ := ihr hL.2
    obtain ⟨huWf, huEnc⟩ := ivbox3Keys_union_sound l.bbox r.bbox hlWf hrWf
    refine ⟨huWf, fun p hp => ?_⟩
    rcases hp with hpL | hpR
    · exact huEnc p (Or.inl (hlEnc p hpL))
    · exact huEnc p (Or.inr (hrEnc p hpR))

private theorem bvhTree_flattenAt_boxSound {t : BvhTree} (hL : t.LeafSound) (base : Nat) :
    BvhNodesBoxSound (t.flattenAt base) := by
  induction t generalizing base with
  | leaf b fi S =>
    intro n hn
    simp only [BvhTree.flattenAt, List.mem_singleton] at hn
    rw [hn]; exact hL
  | node l r ihl ihr =>
    intro n hn
    simp only [BvhTree.flattenAt, List.mem_cons, List.mem_append] at hn
    rcases hn with rfl | hmemL | hmemR
    · exact bvhTree_root_boxSound (t := .node l r) hL
    · exact ihl hL.1 (base + 1) n hmemL
    · exact ihr hL.2 (base + 1 + l.size) n hmemR

/-- Every node (leaf AND internal) in `t.flatten` satisfies `BvhNodesBoxSound`. -/
public theorem bvhTree_flatten_boxSound {t : BvhTree} (hL : t.LeafSound) :
    BvhNodesBoxSound t.flatten :=
  bvhTree_flattenAt_boxSound hL 0

/-! ## 3. Root Enclosure Discharge from Rational Bézier Control Nets (`hRootEncA`/`hRootEncB`) -/

/-- Build a multi-level binary BVH tree from a non-empty list of `(TrimmedFaceRef, IvBox3Keys)`
pairs. -/
@[expose] public def bvhTreeOfFaceBoxes (idx : Nat) :
    (TrimmedFaceRef × IvBox3Keys) → List (TrimmedFaceRef × IvBox3Keys) → BvhTree
  | (f, b), [] => .leaf b idx f.PointSet
  | (f, b), next :: rest =>
      .node (.leaf b idx f.PointSet) (bvhTreeOfFaceBoxes (idx + 1) next rest)

public theorem bvhTreeOfFaceBoxes_leafSound (idx : Nat)
    (hd : TrimmedFaceRef × IvBox3Keys) (tl : List (TrimmedFaceRef × IvBox3Keys))
    (hWf : ∀ fb ∈ hd :: tl, fb.2.Wf ∧ fb.1.patch.PosWeights ∧ fb.1.patch.CtrlInBox fb.2.toBox3Rat) :
    (bvhTreeOfFaceBoxes idx hd tl).LeafSound := by
  induction tl generalizing idx hd with
  | nil =>
    have ⟨hbWf, hPos, hCtrl⟩ := hWf hd (by simp)
    refine ⟨hbWf, fun p hp => ?_⟩
    obtain ⟨u, v, hu0, hu1, hv0, hv1, _, hev⟩ := hp
    rw [← hev]
    exact bezier_convex_hull_sound hd.1.patch hPos hCtrl u v hu0 hu1 hv0 hv1
  | cons next rest ih =>
    have ⟨hbWf, hPos, hCtrl⟩ := hWf hd (by simp)
    refine ⟨⟨hbWf, fun p hp => ?_⟩, ih (idx + 1) next fun fb hfb => hWf fb (by simp [hfb])⟩
    obtain ⟨u, v, hu0, hu1, hv0, hv1, _, hev⟩ := hp
    rw [← hev]
    exact bezier_convex_hull_sound hd.1.patch hPos hCtrl u v hu0 hu1 hv0 hv1

public theorem bvhTreeOfFaceBoxes_covers_faces (idx : Nat)
    (hd : TrimmedFaceRef × IvBox3Keys) (tl : List (TrimmedFaceRef × IvBox3Keys)) :
    ∀ fb ∈ hd :: tl, ∀ p : Pt3, fb.1.PointSet p → (bvhTreeOfFaceBoxes idx hd tl).pointSet p := by
  induction tl generalizing idx hd with
  | nil =>
    intro fb hfb p hp
    simp only [List.mem_singleton] at hfb
    rw [hfb] at hp
    exact hp
  | cons next rest ih =>
    intro fb hfb p hp
    simp only [List.mem_cons] at hfb
    rcases hfb with rfl | htl
    · exact Or.inl hp
    · exact Or.inr (ih (idx + 1) next fb (List.mem_cons.mpr htl) p hp)

/-- **Root Enclosure (`hRootEnc`) Discharge from Bézier Control Nets:** if every face of `B` is
listed in `hd :: tl`, then the root node `(t.flatten[0]'ha)` encloses all of `GeomBoundary B`! -/
public theorem bvhTree_rootEnc_of_faces {B : BRepRef}
    (hd : TrimmedFaceRef × IvBox3Keys) (tl : List (TrimmedFaceRef × IvBox3Keys))
    (hAll : ∀ s ∈ B.sheets, ∀ f ∈ s.faces, ∃ box, (f, box) ∈ hd :: tl) :
    let nodes := (bvhTreeOfFaceBoxes 0 hd tl).flatten
    ∀ (ha : 0 < nodes.length) (p : Pt3), GeomBoundary B p → (nodes[0]'ha).pointSet p := by
  intro nodes ha p hp
  obtain ⟨s, hs, f, hf, hfp⟩ := hp
  obtain ⟨box, hmem⟩ := hAll s hs f hf
  have hHead := (bvhTree_flattenAt_head (bvhTreeOfFaceBoxes 0 hd tl) 0 ha).2
  dsimp only [nodes, BvhTree.flatten]
  rw [hHead]
  exact bvhTreeOfFaceBoxes_covers_faces 0 hd tl (f, box) hmem p hfp

/-! ## 4. Disjointness Bridge (`hBvhModels` / `BvhLeafDisjCert`) & Cover-Tree Root Lift -/

/-- Exact leaf-pair disjointness predicate matching `brepCheckBvhCoverTreeSpec` and
`NativeBRepSoundness`'s `hBvhModels`! -/
@[expose] public def BvhLeafDisjCert (nodesA nodesB : List BvhNodeModel)
    (items : List DisjointItemModel) : Prop :=
  ∀ it ∈ items,
    ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
      SetDisjoint3 (nodesA[it.nodeA]'ha).pointSet (nodesB[it.nodeB]'hb).pointSet

/-- **Discharging `BvhLeafDisjCert` (and `NativeBRepSoundness.hBvhModels`) from `IvBox3Keys`
Non-Overlap (`brep_ivbox3_overlaps = 0`):** whenever every item pair has non-overlapping finite
order-key AABBs, all leaf pairs are strictly disjoint in `ℝ³`! -/
public theorem bvhLeafDisjCert_of_ivBox3_no_overlap
    {nodesA nodesB : List BvhNodeModel} {items : List DisjointItemModel}
    (hSoundA : BvhNodesBoxSound nodesA) (hSoundB : BvhNodesBoxSound nodesB)
    (hNoOv : ∀ it ∈ items,
      ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
        IvBox3Keys.overlaps (nodesA[it.nodeA]'ha).bbox (nodesB[it.nodeB]'hb).bbox = false) :
    BvhLeafDisjCert nodesA nodesB items := by
  intro it hit
  obtain ⟨ha, hb, hov⟩ := hNoOv it hit
  have ⟨hwfA, hencA⟩ := hSoundA (nodesA[it.nodeA]'ha) (List.getElem_mem ha)
  have ⟨hwfB, hencB⟩ := hSoundB (nodesB[it.nodeB]'hb) (List.getElem_mem hb)
  have hDisjBox := ivbox3Keys_overlaps_false_sound _ _ hwfA hwfB hov
  exact ⟨ha, hb, fun p hpA hpB => hDisjBox p (hencA p hpA) (hencB p hpB)⟩

/-- **Exact `NativeBRepSoundness` `hBvhModels` Shape Discharge:** directly produces the exact
conjunction `nodesA.length = nA ∧ nodesB.length = nB ∧ ∀ it ∈ items, ∃ ha hb, SetDisjoint3 ...`
expected by both x86-64 and AArch64 `NativeBRepSoundness`! -/
public theorem bvhModels_discharge_of_ivBox3
    {nodesA nodesB : List BvhNodeModel} {nA nB : Nat} {items : List DisjointItemModel}
    (hLenA : nodesA.length = nA) (hLenB : nodesB.length = nB)
    (hSoundA : BvhNodesBoxSound nodesA) (hSoundB : BvhNodesBoxSound nodesB)
    (hNoOv : ∀ it ∈ items,
      ∃ (ha : it.nodeA < nodesA.length) (hb : it.nodeB < nodesB.length),
        IvBox3Keys.overlaps (nodesA[it.nodeA]'ha).bbox (nodesB[it.nodeB]'hb).bbox = false) :
    nodesA.length = nA ∧ nodesB.length = nB ∧ BvhLeafDisjCert nodesA nodesB items :=
  ⟨hLenA, hLenB, bvhLeafDisjCert_of_ivBox3_no_overlap hSoundA hSoundB hNoOv⟩

/-- Discharging node-pair disjointness from `Box3Rat.overlaps = false` (arbitrary rationals). -/
public theorem bvhNode_disjoint_of_box3Rat_no_overlap
    {nA nB : BvhNodeModel} {bA bB : Box3Rat}
    (hEncA : ∀ p, nA.pointSet p → InBox3 p bA)
    (hEncB : ∀ p, nB.pointSet p → InBox3 p bB)
    (hNoOv : Box3Rat.overlaps bA bB = false) :
    SetDisjoint3 nA.pointSet nB.pointSet :=
  fun p hpA hpB => box3_disjoint_of_overlaps_false bA bB hNoOv p (hEncA p hpA) (hEncB p hpB)

/-- Discharging node-pair disjointness from 14-DOP separation (`Tier0Math.dop14_disjoint_sound`). -/
public theorem bvhNode_disjoint_of_dop14
    {nA nB : BvhNodeModel} {loA hiA loB hiB : List (BitVec 64)}
    (hEncA : ∀ p, nA.pointSet p → InDop14 p loA hiA)
    (hEncB : ∀ p, nB.pointSet p → InDop14 p loB hiB)
    (hfinA : ∀ i, i < 7 →
      keyIsFinite (loA.getD i 0#64) = true ∧ keyIsFinite (hiA.getD i 0#64) = true)
    (hfinB : ∀ i, i < 7 →
      keyIsFinite (loB.getD i 0#64) = true ∧ keyIsFinite (hiB.getD i 0#64) = true)
    (hsep : ∃ i, i < 7 ∧
      (hiA.getD i 0#64 < loB.getD i 0#64 ∨ hiB.getD i 0#64 < loA.getD i 0#64)) :
    SetDisjoint3 nA.pointSet nB.pointSet :=
  fun p hpA hpB =>
    dop14_disjoint_sound loA hiA loB hiB hfinA hfinB hsep p (hEncA p hpA) (hEncB p hpB)

/-- Exact bottom-up cover-step certificate validity mirroring `brep_check_bvh_cover_tree`
(`kind = 0` LEAF, `kind = 1` SPLIT_A, `kind = 2` SPLIT_B). -/
@[expose] public def BvhCoverStepsValid (nodesA nodesB : List BvhNodeModel)
    (items : List DisjointItemModel) (steps : List BvhCoverStepModel) : Prop :=
  0 < nodesA.length ∧ 0 < nodesB.length ∧ 0 < steps.length ∧
  (∃ hLast : steps.length - 1 < steps.length,
    (steps[steps.length - 1]'hLast).nodeA = 0 ∧ (steps[steps.length - 1]'hLast).nodeB = 0) ∧
  ∀ (k : Nat) (hk : k < steps.length),
    let st := steps[k]'hk
    (st.kind = 0#32 ∧
      ∃ (hi : st.child0 < items.length),
        (items[st.child0]'hi).nodeA = st.nodeA ∧ (items[st.child0]'hi).nodeB = st.nodeB) ∨
    (st.kind = 1#32 ∧
      ∃ (hna : st.nodeA < nodesA.length) (hnb : st.nodeB < nodesB.length)
        (hc0 : st.child0 < k) (hc1 : st.child1 < k),
        ((nodesA[st.nodeA]'hna).flags &&& 1#32) = 0#32 ∧
        (steps[st.child0]'(by omega)).nodeA = (nodesA[st.nodeA]'hna).leftOrFirst ∧
        (steps[st.child0]'(by omega)).nodeB = st.nodeB ∧
        (steps[st.child1]'(by omega)).nodeA = (nodesA[st.nodeA]'hna).rightOrCnt ∧
        (steps[st.child1]'(by omega)).nodeB = st.nodeB) ∨
    (st.kind = 2#32 ∧
      ∃ (hna : st.nodeA < nodesA.length) (hnb : st.nodeB < nodesB.length)
        (hc0 : st.child0 < k) (hc1 : st.child1 < k),
        ((nodesB[st.nodeB]'hnb).flags &&& 1#32) = 0#32 ∧
        (steps[st.child0]'(by omega)).nodeA = st.nodeA ∧
        (steps[st.child0]'(by omega)).nodeB = (nodesB[st.nodeB]'hnb).leftOrFirst ∧
        (steps[st.child1]'(by omega)).nodeA = st.nodeA ∧
        (steps[st.child1]'(by omega)).nodeB = (nodesB[st.nodeB]'hnb).rightOrCnt)

private theorem bvhCoverSteps_prefix_disjoint
    {nodesA nodesB : List BvhNodeModel} {items : List DisjointItemModel}
    {steps : List BvhCoverStepModel}
    (hWfA : BvhTreeCoverWf nodesA) (hWfB : BvhTreeCoverWf nodesB)
    (hLeaf : BvhLeafDisjCert nodesA nodesB items)
    (hValid : BvhCoverStepsValid nodesA nodesB items steps) :
    ∀ (m : Nat) (k : Nat) (hk : k < steps.length), k < m →
      ∃ (ha : (steps[k]'hk).nodeA < nodesA.length) (hb : (steps[k]'hk).nodeB < nodesB.length),
        SetDisjoint3 (nodesA[(steps[k]'hk).nodeA]'ha).pointSet
          (nodesB[(steps[k]'hk).nodeB]'hb).pointSet := by
  intro m
  induction m with
  | zero => intro k _ hlt; omega
  | succ m' ih =>
    intro k hk hkm
    rcases hValid.2.2.2.2 k hk with
      ⟨_, hi, hAeq, hBeq⟩ |
      ⟨_, hna, hnb, hc0, hc1, hintA, hs0A, hs0B, hs1A, hs1B⟩ |
      ⟨_, hna, hnb, hc0, hc1, hintB, hs0A, hs0B, hs1A, hs1B⟩
    · obtain ⟨ha, hb, hDisj⟩ := hLeaf (items[steps[k].child0]'hi) (List.getElem_mem hi)
      refine ⟨by rwa [← hAeq], by rwa [← hBeq], ?_⟩
      simpa [hAeq, hBeq] using hDisj
    · obtain ⟨hlA, hrA, hCovA⟩ := hWfA (steps[k]'hk).nodeA hna hintA
      obtain ⟨_, _, hD0⟩ := ih (steps[k]'hk).child0 (by omega) (by omega)
      obtain ⟨_, _, hD1⟩ := ih (steps[k]'hk).child1 (by omega) (by omega)
      refine ⟨hna, hnb, fun pt hpA hpB => ?_⟩
      rcases hCovA pt hpA with hpL | hpR
      · exact (by simpa [hs0A, hs0B] using hD0 : SetDisjoint3 _ _) pt hpL hpB
      · exact (by simpa [hs1A, hs1B] using hD1 : SetDisjoint3 _ _) pt hpR hpB
    · obtain ⟨hlB, hrB, hCovB⟩ := hWfB (steps[k]'hk).nodeB hnb hintB
      obtain ⟨_, _, hD0⟩ := ih (steps[k]'hk).child0 (by omega) (by omega)
      obtain ⟨_, _, hD1⟩ := ih (steps[k]'hk).child1 (by omega) (by omega)
      refine ⟨hna, hnb, fun pt hpA hpB => ?_⟩
      rcases hCovB pt hpB with hpL | hpR
      · exact (by simpa [hs0A, hs0B] using hD0 : SetDisjoint3 _ _) pt hpA hpL
      · exact (by simpa [hs1A, hs1B] using hD1 : SetDisjoint3 _ _) pt hpA hpR

/-- **Cover-Tree Root-Disjointness Lift (`hBvhRootDisj` discharge!):** lifts `BvhLeafDisjCert`
and `BvhCoverStepsValid` across `BvhTreeCoverWf nodesA` and `BvhTreeCoverWf nodesB` directly to
`hBvhRootDisj` of `MasterSoundness.brep_disjoint_boolean_cert_sound_set3`! -/
public theorem bvhRootDisj_of_coverSteps
    {nodesA nodesB : List BvhNodeModel} {items : List DisjointItemModel}
    {steps : List BvhCoverStepModel}
    (hWfA : BvhTreeCoverWf nodesA) (hWfB : BvhTreeCoverWf nodesB)
    (hLeaf : BvhLeafDisjCert nodesA nodesB items)
    (hValid : BvhCoverStepsValid nodesA nodesB items steps) :
    ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
      SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet := by
  obtain ⟨hLast, hA0, hB0⟩ := hValid.2.2.2.1
  obtain ⟨ha, hb, hDisj⟩ := bvhCoverSteps_prefix_disjoint hWfA hWfB hLeaf hValid
    steps.length (steps.length - 1) hLast (by omega)
  refine ⟨by rwa [← hA0], by rwa [← hB0], ?_⟩
  simpa [hA0, hB0] using hDisj

/-- Construct a single-step `LEAF` cover certificate for root-disjoint BVH trees. -/
@[expose] public def mkRootLeafDisjointItem : DisjointItemModel :=
  { nodeA := 0, nodeB := 0, reason := 1#32, meta32 := 0#32
  , sepNx := 0#64, sepNy := 0#64, sepNz := 0#64 }

@[expose] public def mkRootLeafCoverStep : BvhCoverStepModel :=
  { kind := 0#32, nodeA := 0, nodeB := 0, child0 := 0, child1 := 0
  , pad0 := 0#32, pad1 := 0#64 }

/-- Single-step root `LEAF` cover-step validity for any non-empty BVH trees. -/
public theorem bvhCoverStepsValid_rootLeaf
    {nodesA nodesB : List BvhNodeModel}
    (ha : 0 < nodesA.length) (hb : 0 < nodesB.length) :
    BvhCoverStepsValid nodesA nodesB [mkRootLeafDisjointItem] [mkRootLeafCoverStep] := by
  refine ⟨ha, hb, by decide, ⟨by decide, rfl, rfl⟩, fun k hk => ?_⟩
  simp only [List.length_singleton] at hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact Or.inl ⟨rfl, ⟨by simp [mkRootLeafCoverStep], rfl, rfl⟩⟩

/-- **Multi-Level `BvhTree` Pair Root-Disjointness Theorem:** if the root AABBs of two sound
multi-level `BvhTree`s do not overlap (`IvBox3Keys.overlaps = false`), then `hBvhRootDisj` holds
directly on their flattened node arrays! -/
public theorem bvhTree_rootDisj_of_root_ivBox3
    {tA tB : BvhTree} (hLA : tA.LeafSound) (hLB : tB.LeafSound)
    (hNoOv : IvBox3Keys.overlaps tA.bbox tB.bbox = false) :
    ∃ (ha : 0 < tA.flatten.length) (hb : 0 < tB.flatten.length),
      SetDisjoint3 (tA.flatten[0]'ha).pointSet (tB.flatten[0]'hb).pointSet := by
  have ha := bvhTree_flatten_length_pos tA
  have hb := bvhTree_flatten_length_pos tB
  apply bvhRootDisj_of_coverSteps (bvhTree_flatten_coverWf tA) (bvhTree_flatten_coverWf tB)
    _ (bvhCoverStepsValid_rootLeaf ha hb)
  apply bvhLeafDisjCert_of_ivBox3_no_overlap
    (bvhTree_flatten_boxSound hLA) (bvhTree_flatten_boxSound hLB)
  intro it hit
  simp only [List.mem_singleton] at hit
  rw [hit]
  refine ⟨ha, hb, ?_⟩
  dsimp only [mkRootLeafDisjointItem, BvhTree.flatten]
  rw [(bvhTree_flattenAt_head tA 0 ha).1, (bvhTree_flattenAt_head tB 0 hb).1]
  exact hNoOv

/-- Recursive leaf-wise disjointness predicate on pairs of `BvhTree`s. -/
@[expose] public def BvhTreePairLeafDisj : BvhTree → BvhTree → Prop
  | .node lA rA, tB => BvhTreePairLeafDisj lA tB ∧ BvhTreePairLeafDisj rA tB
  | .leaf bA fiA SA, .node lB rB =>
      BvhTreePairLeafDisj (.leaf bA fiA SA) lB ∧ BvhTreePairLeafDisj (.leaf bA fiA SA) rB
  | .leaf bA _ _, .leaf bB _ _ => IvBox3Keys.overlaps bA bB = false

private theorem bvhTree_pointSet_disj_of_leafDisj :
    ∀ {tA tB : BvhTree}, tA.LeafSound → tB.LeafSound →
      BvhTreePairLeafDisj tA tB → SetDisjoint3 tA.pointSet tB.pointSet
  | .node lA rA, tB, hA, hB, hD => fun p hpA hpB => by
      unfold BvhTreePairLeafDisj at hD
      rcases hpA with hpL | hpR
      · exact bvhTree_pointSet_disj_of_leafDisj hA.1 hB hD.1 p hpL hpB
      · exact bvhTree_pointSet_disj_of_leafDisj hA.2 hB hD.2 p hpR hpB
  | .leaf bA fiA SA, .node lB rB, hA, hB, hD => fun p hpA hpB => by
      unfold BvhTreePairLeafDisj at hD
      rcases hpB with hpL | hpR
      · exact bvhTree_pointSet_disj_of_leafDisj (tA := .leaf bA fiA SA) hA hB.1 hD.1 p hpA hpL
      · exact bvhTree_pointSet_disj_of_leafDisj (tA := .leaf bA fiA SA) hA hB.2 hD.2 p hpA hpR
  | .leaf bA _ _, .leaf bB _ _, hA, hB, hD =>
      fun p hpA hpB => by
        unfold BvhTreePairLeafDisj at hD
        exact ivbox3Keys_overlaps_false_sound bA bB hA.1 hB.1 hD p (hA.2 p hpA) (hB.2 p hpB)

/-- **Multi-Level Leaf-Pair Disjointness Lift (`hBvhRootDisj` even when root AABBs overlap!):**
whenever every leaf pair across `tA` and `tB` has non-overlapping `IvBox3Keys`, `hBvhRootDisj`
holds on `tA.flatten` and `tB.flatten`! -/
public theorem bvhTree_rootDisj_of_leafPairs
    {tA tB : BvhTree} (hLA : tA.LeafSound) (hLB : tB.LeafSound)
    (hPairs : BvhTreePairLeafDisj tA tB) :
    ∃ (ha : 0 < tA.flatten.length) (hb : 0 < tB.flatten.length),
      SetDisjoint3 (tA.flatten[0]'ha).pointSet (tB.flatten[0]'hb).pointSet := by
  have ha := bvhTree_flatten_length_pos tA
  have hb := bvhTree_flatten_length_pos tB
  refine ⟨ha, hb, ?_⟩
  dsimp only [BvhTree.flatten]
  rw [(bvhTree_flattenAt_head tA 0 ha).2, (bvhTree_flattenAt_head tB 0 hb).2]
  exact bvhTree_pointSet_disj_of_leafDisj hLA hLB hPairs

/-! ## 5. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 f64Key_canonical_facts
#assert_std3 ivBox3KeysOfF64Bits_wf
#assert_std3 mkSingletonBvh_coverWf
#assert_std3 mkSingletonBvh_boxSound
#assert_std3 mkSingletonBvh_rootEnc
#assert_std3 bvhTree_size_pos
#assert_std3 bvhTree_flattenAt_length
#assert_std3 bvhTree_flatten_length_pos
#assert_std3 bvhTree_flattenAt_head
#assert_std3 bvhTree_flatten_coverWf
#assert_std3 bvhTree_root_boxSound
#assert_std3 bvhTree_flatten_boxSound
#assert_std3 bvhTreeOfFaceBoxes_leafSound
#assert_std3 bvhTreeOfFaceBoxes_covers_faces
#assert_std3 bvhTree_rootEnc_of_faces
#assert_std3 bvhLeafDisjCert_of_ivBox3_no_overlap
#assert_std3 bvhModels_discharge_of_ivBox3
#assert_std3 bvhNode_disjoint_of_box3Rat_no_overlap
#assert_std3 bvhNode_disjoint_of_dop14
#assert_std3 bvhRootDisj_of_coverSteps
#assert_std3 bvhCoverStepsValid_rootLeaf
#assert_std3 bvhTree_rootDisj_of_root_ivBox3
#assert_std3 bvhTree_rootDisj_of_leafPairs

end LeanQbe.T.Examples.BRep.Proofs
