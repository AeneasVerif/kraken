/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Pure Mathematical Reference Model for Stage 3 Deterministic Algebraic Topological Naming
  (`BRep/Ref/TopoName.lean`)

Models TNP-immune persistent topological names (`BrepTopoName`) for FreeCAD (`ElementMap`),
SolveSpace (`hEntity`), and Dune 3D:
* Each face/edge/vertex carries an immutable 7-tuple algebraic provenance key `TopoKey`
  (`entityKind`, `creatorFeature`, `toolFeature`, `surfKind`, `originFace`, `cellRank`,
  `orientBit`) strictly decoupled from transient shell array indices (`entityIdx`).
* Defines the strict total lexicographic order `topoKeyCmp`, strict sortedness
  `topoMapSorted`, exact key membership, and Boolean provenance lineage preservation.

Strictly `[P-Ref]`-clean (`0` theorems/lemmas, `0` C0/Spec/Proof imports, zero Mathlib).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Ref

@[expose] public section

/-- Algebraic provenance key of a B-Rep entity, decoupled from transient shell indices. -/
structure TopoKey where
  entityKind     : Nat
  creatorFeature : Nat
  toolFeature    : Nat
  surfKind       : Nat
  originFace     : Nat
  cellRank       : Nat
  orientBit      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One 32-byte `BrepTopoName` entry pairing an immutable `TopoKey` with its current index. -/
structure TopoNameModel where
  key       : TopoKey
  entityIdx : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 3-way comparison on `Nat` (`0` = `<`, `1` = `=`, `2` = `>`). -/
def natCmp3 (a b : Nat) : Nat :=
  if a < b then 0 else if a > b then 2 else 1

/-- Lexicographic 3-way comparison on `TopoKey` (`0` = `<`, `1` = `=`, `2` = `>`). -/
def topoKeyCmp (a b : TopoKey) : Nat :=
  let c0 := natCmp3 a.entityKind b.entityKind
  if c0 != 1 then c0 else
  let c1 := natCmp3 a.creatorFeature b.creatorFeature
  if c1 != 1 then c1 else
  let c2 := natCmp3 a.toolFeature b.toolFeature
  if c2 != 1 then c2 else
  let c3 := natCmp3 a.surfKind b.surfKind
  if c3 != 1 then c3 else
  let c4 := natCmp3 a.originFace b.originFace
  if c4 != 1 then c4 else
  let c5 := natCmp3 a.cellRank b.cellRank
  if c5 != 1 then c5 else
  natCmp3 a.orientBit b.orientBit

/-- Strict total order on `TopoKey` induced by `topoKeyCmp`. -/
def topoKeyLt (a b : TopoKey) : Prop :=
  topoKeyCmp a b = 0

/-- Strict sortedness of an `ElementMap` array by algebraic `TopoKey` (guarantees uniqueness). -/
def TopoMapSorted (entries : List TopoNameModel) : Prop :=
  ∀ (i j : Nat) (hi : i < entries.length) (hj : j < entries.length),
    i < j → topoKeyLt (entries[i]'hi).key (entries[j]'hj).key

/-- Exact algebraic lineage relation between a parent `TopoNameModel` and a surviving child face
(`entityKind = 0` (`FACE`) strictly enforced inside face survival maps). -/
def TopoLineagePreserved (parent child : TopoNameModel) (flipOrient : Nat)
    (featId outFace : Nat) : Prop :=
  parent.key.orientBit ≤ 1 ∧
  flipOrient ≤ 1 ∧
  child.key.entityKind = 0 ∧
  child.key.entityKind = parent.key.entityKind ∧
  child.key.creatorFeature = parent.key.creatorFeature ∧
  (child.key.toolFeature = parent.key.toolFeature ∨ child.key.toolFeature = featId) ∧
  child.key.surfKind = parent.key.surfKind ∧
  child.key.originFace = parent.key.originFace ∧
  child.key.orientBit =
    (if flipOrient = 0 then parent.key.orientBit else 1 - parent.key.orientBit) ∧
  child.entityIdx = outFace

end

end LeanQbe.T.Examples.BRep.Ref
