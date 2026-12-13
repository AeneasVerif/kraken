/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.BRep.Ref.TopoName
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2

/-!
# Arch-Free `Spec.XFree` Contracts for Stage 3 Deterministic Algebraic Topological Naming
  (`BRep/Spec/TopoName.lean`)

Exit-insensitive (`Spec.XFree`) separation-logic contracts for all `4` pure-GPR dual-arch
Stage-3 TNP-immunity functions in `BRep/Src/TopoName.lean`:
* `brep_toponame_cmp`: exact 3-way lexicographic comparison on `TopoKey`.
* `brep_toponame_map_check_sorted`: certifies global `TopoMapSorted` (and uniqueness).
* `brep_toponame_bsearch`: exact O(log n) lookup returning the unique matching index or `n`.
* `brep_toponame_check_lineage`: certifies `TopoLineagePreserved` and full sequential output
  coverage over shell-indexed per-face tables `names_{a,b,c}` (`names_c[out_f].entity_idx ==
  out_f`), from which the `TopoKey`-sorted `ElementMap` (certified by
  `brep_toponame_map_check_sorted` + queried by `brep_toponame_bsearch`) is constructed by
  sorting on `TopoKey` (simultaneously enforcing strict `cell_rank` uniqueness across split
  sub-faces!).

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Read-Only Heap Predicates (`TopoNameAt`, `TopoNameArrayAt`, `TopoLineageViewAt`) -/

/-- Exact read-only layout of one 32-byte `BrepTopoName` at `p`. -/
@[expose] public def TopoNameAt (p : BitVec 64) (t : TopoNameModel) (m : Mem 64) : Prop :=
  t.key.creatorFeature < 2 ^ 32 ∧
  t.key.toolFeature < 2 ^ 32 ∧
  t.key.surfKind < 2 ^ 32 ∧
  t.key.originFace < 2 ^ 32 ∧
  t.key.cellRank < 2 ^ 32 ∧
  t.key.orientBit < 2 ^ 32 ∧
  t.key.entityKind < 2 ^ 32 ∧
  t.entityIdx < 2 ^ 32 ∧
  loadVal m i32 p = some (BitVec.ofNat 32 t.key.creatorFeature) ∧
  loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 t.key.toolFeature) ∧
  loadVal m i32 (p + 8#64) = some (BitVec.ofNat 32 t.key.surfKind) ∧
  loadVal m i32 (p + 12#64) = some (BitVec.ofNat 32 t.key.originFace) ∧
  loadVal m i32 (p + 16#64) = some (BitVec.ofNat 32 t.key.cellRank) ∧
  loadVal m i32 (p + 20#64) = some (BitVec.ofNat 32 t.key.orientBit) ∧
  loadVal m i32 (p + 24#64) = some (BitVec.ofNat 32 t.key.entityKind) ∧
  loadVal m i32 (p + 28#64) = some (BitVec.ofNat 32 t.entityIdx)

/-- Contiguous read-only array of `BrepTopoName` records (stride 32). -/
@[expose] public def TopoNameArrayAt (base : BitVec 64) (entries : List TopoNameModel)
    (m : Mem 64) : Prop :=
  entries.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < entries.length),
    TopoNameAt (base + BitVec.ofNat 64 (32 * i)) (entries[i]'hi) m

/-- Read-only 48-byte `BrepTopoLineageView` pointing to shell-indexed parent (`A`, `B`) &
child (`C`) per-face tables (`names_c[out_f].entity_idx = out_f`), from which the sorted
`ElementMap` is built by sorting on `TopoKey`. -/
@[expose] public def TopoLineageViewAt (vp : BitVec 64)
    (namesA namesB namesC : List TopoNameModel) (m : Mem 64) : Prop :=
  ∃ (pa pb pc : BitVec 64),
    loadVal m i64 vp = some pa ∧
    loadVal m i64 (vp + 8#64) = some pb ∧
    loadVal m i64 (vp + 16#64) = some pc ∧
    loadVal m i64 (vp + 24#64) = some (BitVec.ofNat 64 namesA.length) ∧
    loadVal m i64 (vp + 32#64) = some (BitVec.ofNat 64 namesB.length) ∧
    loadVal m i64 (vp + 40#64) = some (BitVec.ofNat 64 namesC.length) ∧
    TopoNameArrayAt pa namesA m ∧
    TopoNameArrayAt pb namesB m ∧
    TopoNameArrayAt pc namesC m

/-! ## 2. Stage-3 TNP-Immunity `Spec.XFree` Contracts -/

/-- 1. `brep_toponame_cmp(a, b) -> {0, 1, 2}` computes exact `topoKeyCmp a.key b.key`. -/
@[expose] public def brepTopoNameCmpSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (a b : TopoNameModel),
      TopoNameAt aPtr a m ∧
      TopoNameAt bPtr b m ∧
      Q (BitVec.ofNat 64 (topoKeyCmp a.key b.key), ()) m

/-- 2. `brep_toponame_map_check_sorted(entries, n) -> {1, 6}` certifies
`TopoMapSorted entries`. -/
@[expose] public def brepTopoNameMapCheckSortedSpec : Spec [i64, i64] [i64] :=
  fun (entriesPtr, nBv, ()) m Q _ =>
    ∃ (entries : List TopoNameModel),
      nBv = BitVec.ofNat 64 entries.length ∧
      TopoNameArrayAt entriesPtr entries m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 → TopoMapSorted entries) →
        Q (rc, ()) m

/-- 3. `brep_toponame_bsearch(entries, n, key) -> idx` locates the unique key match or `n`. -/
@[expose] public def brepTopoNameBsearchSpec : Spec [i64, i64, i64] [i64] :=
  fun (entriesPtr, nBv, keyPtr, ()) m Q _ =>
    ∃ (entries : List TopoNameModel) (key : TopoNameModel),
      nBv = BitVec.ofNat 64 entries.length ∧
      TopoNameArrayAt entriesPtr entries m ∧
      TopoNameAt keyPtr key m ∧
      TopoMapSorted entries ∧
      ∀ (idx : Nat),
        idx ≤ entries.length →
        (∀ (h : idx < entries.length), (entries[idx]'h).key = key.key) →
        (idx = entries.length → ∀ (i : Nat) (hi : i < entries.length),
          (entries[i]'hi).key ≠ key.key) →
        Q (BitVec.ofNat 64 idx, ()) m

/-- 4. `brep_toponame_check_lineage(view, fmap, n_fmap, feat_id) -> {1, 6}` certifies
exact algebraic provenance lineage (`entityKind = 0` (`FACE`) strictly enforced), strict
`(originShell, originFace, cellRank)` uniqueness across all kept sub-faces, and full sequential
output coverage (`0..namesC.length - 1`) for shell-indexed per-face tables `names_{a,b,c}`
(`namesC[out_f].entityIdx = out_f`). -/
@[expose] public def brepTopoNameCheckLineageSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (viewPtr, fmapPtr, nFmapBv, featIdBv, ()) m Q _ =>
    ∃ (namesA namesB namesC : List TopoNameModel) (fmap : List FaceMapEntryModel)
      (R : Mem 64 → Prop),
      fmap.length < 2 ^ 58 ∧
      nFmapBv = BitVec.ofNat 64 fmap.length ∧
      TopoLineageViewAt viewPtr namesA namesB namesC m ∧
      (FaceMapArrayAt fmapPtr fmap ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 →
          0 < fmap.length ∧
          featIdBv.toNat < 2 ^ 32 ∧
          (fmap.filter fun e => e.kept == 1).length = namesC.length ∧
          (∀ (i : Nat) (hi : i < fmap.length),
            let e := fmap[i]'hi
            e.kept ≤ 1 ∧
            e.originShell ≤ 1 ∧
            (e.kept = 1 →
              e.outFace = ((fmap.take i).filter fun x => x.kept == 1).length ∧
              ∃ (hOut : e.outFace < namesC.length),
                let ch := namesC[e.outFace]'hOut
                (e.originShell = 0 ∧
                  ∃ (hA : e.originFace < namesA.length),
                    TopoLineagePreserved (namesA[e.originFace]'hA) ch
                      e.flipOrient featIdBv.toNat e.outFace) ∨
                (e.originShell = 1 ∧
                  ∃ (hB : e.originFace < namesB.length),
                    TopoLineagePreserved (namesB[e.originFace]'hB) ch
                      e.flipOrient featIdBv.toNat e.outFace))) ∧
          (∀ (j i : Nat) (hj : j < fmap.length) (hi : i < fmap.length),
            j ≠ i →
            (fmap[j]'hj).kept = 1 → (fmap[i]'hi).kept = 1 →
            (fmap[j]'hj).originShell = (fmap[i]'hi).originShell →
            (fmap[j]'hj).originFace = (fmap[i]'hi).originFace →
            ∀ (hOutJ : (fmap[j]'hj).outFace < namesC.length)
              (hOutI : (fmap[i]'hi).outFace < namesC.length),
              (namesC[(fmap[j]'hj).outFace]'hOutJ).key.cellRank ≠
                (namesC[(fmap[i]'hi).outFace]'hOutI).key.cellRank)) →
        Q (rc, ()) m

@[expose] public def brepTopoNameSpecs : List SpecEntry :=
  [ { name := "brep_toponame_cmp", as := [i64, i64], rs := [i64],
      spec := brepTopoNameCmpSpec }
  , { name := "brep_toponame_map_check_sorted", as := [i64, i64], rs := [i64],
      spec := brepTopoNameMapCheckSortedSpec }
  , { name := "brep_toponame_bsearch", as := [i64, i64, i64], rs := [i64],
      spec := brepTopoNameBsearchSpec }
  , { name := "brep_toponame_check_lineage", as := [i64, i64, i64, i64], rs := [i64],
      spec := brepTopoNameCheckLineageSpec }
  ]

end LeanQbe.T.Examples.BRep.Spec
