/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Ref.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerBRepBridge
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0
public import LeanQbe.T.Examples.BRep.Ref.Geom
public import LeanQbe.T.Examples.BRep.Ref.UvArrange
public import LeanQbe.T.Examples.BRep.Ref.PointInFace
public import LeanQbe.T.Examples.BRep.Ref.ShellExport
public import LeanQbe.T.Examples.BRep.Spec.CertCheck
public import LeanQbe.T.Examples.BRep.Spec.CertCheckV2
public import LeanQbe.T.Examples.BRep.Proofs.MasterSoundness
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeRays
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeBvh
public import LeanQbe.T.Examples.BRep.Proofs.MasterBridgeUv
import LeanQbe.T.Examples.BRep.Proofs.CRealBridge
import LeanQbe.T.Examples.BRep.Proofs.Set3Math
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.BRep.Proofs.UvArrangeMath
import Init.Data.Rat.Lemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Witness-Bridge Hypothesis Discharges for `MasterSoundness.lean`
  (`BRep/Proofs/MasterBridgeDischarges.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` ISA imports, `100%` `#assert_std3`) flagship umbrella
composing `MasterBridgeRays`, `MasterBridgeBvh`, and `MasterBridgeUv` to **unconditionally
discharge ALL witness-bridge hypotheses** of `MasterSoundness.lean` (and the arch-independent
forms of `NativeBRepSoundness`'s `hBvhModels`, `hRootEncA`/`hRootEncB`, and `hCover`):

1. **Disjoint-Boundary Boolean Corollaries** (discharging `brep_disjoint_boolean_cert_sound_set3`
   + `brep_disjoint_boolean_cert_sound_set3_explicit` with ZERO open witness-bridge assumptions):
   - `brep_disjoint_boxes_sound_set3`: parametric over ALL separated `Box3Rat` pairs & all 3 ops!
   - `brep_disjoint_ivBox3_bvh_sound_set3`: parametric over ALL separated finite IEEE-754 order-key
     `IvBox3Keys` pairs using full 11-node multi-level binary AABB BVHs (`BvhTreeCoverWf` +
     `BvhNodesBoxSound` + `BvhLeafDisjCert` / `hBvhModels` + `BvhCoverStepsValid` + `hRootEnc*`)!
   - `concrete_separated_cubes_sound_set3`: zero-hypothesis concrete `[0,1]³` vs `[2,3]×[0,1]²`!
2. **Intersecting Dual-Partition + L3 Gröbner Corollaries** (discharging
   `brep_full_dual_partition_cert_sound_set3` with ZERO open witness-bridge assumptions):
   - `brep_overlapping_slab_boxes_sound_set3`: parametric overlapping slabs (`x0 < x0' < x1 < x1'`)
     across all 3 ops yielding single-box watertight `boxBRepRef` outputs!
   - `brep_overlapping_3d_corner_boxes_sound_set3`: parametric 3D corner-overlapping boxes
     (`x0 < x0' < x1 < x1'`, `y0 < y0' < y1 < y1'`, `z0 < z0' < z1 < z1'`) across all 3 ops,
     including the non-convex 2-box union and **3-box notched-cube difference**!
   - `concrete_overlapping_cubes_l3_sound_set3` & `concrete_3d_corner_overlap_l3_sound_set3`:
     zero-hypothesis concrete intersecting cubes WITH non-empty certified L3 Hilbert
     Nullstellensatz `L3DisjointCertItem` & `L3CoincidentCertItem`!
3. **Arch-Independent `NativeBRepSoundness` Boundary Bridges & UV-Hole / Curved-Export Synthesis**:
   - `native_hBvhModels_discharge_of_bvhTree` & `native_hCover_discharge_of_boxGrid`
   - `uv_hole_and_curved_export_complete_discharge`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec

/-! ## 0. Pure-Kernel `Rat` Order Helpers -/

private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h1 (Rat.le_trans h2 hca)

private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun hca => Rat.not_le.mpr h2 (Rat.le_trans hca h1)

private theorem r_lt_tr {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_le h1 (Rat.le_of_lt h2)

private theorem r_le_max_left (a b : Rat) : a ≤ max a b := by
  show a ≤ if a ≤ b then b else a
  split
  · next h => exact h
  · exact Rat.le_refl

private theorem r_le_max_right (a b : Rat) : b ≤ max a b := by
  show b ≤ if a ≤ b then b else a
  split
  · exact Rat.le_refl
  · next h => exact Rat.le_of_lt (Rat.not_le.mp h)

private theorem r_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  show (if a ≤ b then b else a) ≤ c
  split
  · exact hb
  · exact ha

private theorem r_lt_of_le_ne {a b : Rat} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  Rat.not_le.mp fun hba => hne (Rat.le_antisymm hle hba)

/-! ## 1. Parametric & Concrete Disjoint-Boundary Boolean Soundness (0 Open Bridges) -/

/-- Explicit output box-list decomposition for two disjoint boxes under `op`. -/
@[expose] public def disjointBoxesOut (op : BoolOp) (bA bB : Box3Rat) : List Box3Rat :=
  match op with
  | .union => [bA, bB]
  | .inter => []
  | .diff  => [bA]

/-- Construct a genuine 11-node multi-level binary AABB BVH covering all 6 bilinear Bézier faces
of `boxBRepRef k.toBox3Rat` with finite order-key bounding box `k`. -/
@[expose] public def boxFaceBvhTree (k : IvBox3Keys) : BvhTree :=
  let fs := boxFaces k.toBox3Rat
  match fs with
  | f0 :: rest => bvhTreeOfFaceBoxes 0 (f0, k) (rest.map fun f => (f, k))
  | [] => .leaf k 0 (fun _ => False)

public theorem boxFaceBvhTree_leafSound {k : IvBox3Keys} (hk : k.Wf) :
    (boxFaceBvhTree k).LeafSound := by
  have hbWf : k.toBox3Rat.Wf :=
    ⟨(key_le_iff_rat_le hk.1 hk.2.1).mp hk.2.2.2.2.2.2.1,
     (key_le_iff_rat_le hk.2.2.1 hk.2.2.2.1).mp hk.2.2.2.2.2.2.2.1,
     (key_le_iff_rat_le hk.2.2.2.2.1 hk.2.2.2.2.2.1).mp hk.2.2.2.2.2.2.2.2⟩
  have hCtrlAll := boxBRepRef_ctrlInBox hbWf (boxSheet k.toBox3Rat) (by simp [boxBRepRef])
  unfold boxFaceBvhTree
  have hUnfold : ∃ f0 rest, boxFaces k.toBox3Rat = f0 :: rest := by
    unfold boxFaces; exact ⟨_, _, rfl⟩
  rcases hUnfold with ⟨f0, rest, hEq⟩
  rw [hEq]
  apply bvhTreeOfFaceBoxes_leafSound
  intro fb hfb
  simp only [List.mem_cons, List.mem_map] at hfb
  rcases hfb with rfl | ⟨f, hf, rfl⟩
  · have ⟨hP, hC⟩ := hCtrlAll f0 (by simp [boxSheet, hEq])
    exact ⟨hk, hP, hC⟩
  · have ⟨hP, hC⟩ := hCtrlAll f (by simp [boxSheet, hEq, hf])
    exact ⟨hk, hP, hC⟩

public theorem boxFaceBvhTree_rootEnc (k : IvBox3Keys) :
    let nodes := (boxFaceBvhTree k).flatten
    ∀ (ha : 0 < nodes.length) (p : Pt3),
      GeomBoundary (boxBRepRef k.toBox3Rat) p → (nodes[0]'ha).pointSet p := by
  unfold boxFaceBvhTree
  have hUnfold : ∃ f0 rest, boxFaces k.toBox3Rat = f0 :: rest := by
    unfold boxFaces; exact ⟨_, _, rfl⟩
  rcases hUnfold with ⟨f0, rest, hEq⟩
  rw [hEq]
  apply bvhTree_rootEnc_of_faces
  intro s hs f hf
  simp only [boxBRepRef, List.mem_singleton] at hs
  rw [hs] at hf
  simp only [boxSheet, hEq, List.mem_cons] at hf
  refine ⟨k, ?_⟩
  rcases hf with rfl | hrest
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hrest, rfl⟩)

private theorem boxFaceBvhTree_bbox_eq (k : IvBox3Keys) :
    (boxFaceBvhTree k).bbox = k := by
  have hu : IvBox3Keys.union k k = k := by
    unfold IvBox3Keys.union
    simp
  unfold boxFaceBvhTree boxFaces
  dsimp only [bvhTreeOfFaceBoxes, List.map, BvhTree.bbox]
  simp only [hu]

private theorem boxContainsRat_disjoint_false {bA bB : Box3Rat}
    (hNoOv : Box3Rat.overlaps bA bB = false) (p : Rat × Rat × Rat) :
    ¬ (boxContainsRat bA p = true ∧ boxContainsRat bB p = true) := by
  rintro ⟨hA, hB⟩
  unfold Box3Rat.overlaps at hNoOv
  rw [decide_eq_false_iff_not] at hNoOv
  unfold boxContainsRat at hA hB
  rw [decide_eq_true_eq] at hA hB
  apply hNoOv
  exact ⟨Rat.le_trans hA.1 hB.2.1, Rat.le_trans hB.1 hA.2.1,
         Rat.le_trans hA.2.2.1 hB.2.2.2.1, Rat.le_trans hB.2.2.1 hA.2.2.2.1,
         Rat.le_trans hA.2.2.2.2.1 hB.2.2.2.2.2, Rat.le_trans hB.2.2.2.2.1 hA.2.2.2.2.2⟩

private theorem disjointBoxes_gridParity (op : BoolOp) {bA bB : Box3Rat}
    (hNoOv : Box3Rat.overlaps bA bB = false) :
    ∀ cell ∈ boxGridOffCells bA bB (disjointBoxesOut op bA bB),
      boxUnionContainsRat (disjointBoxesOut op bA bB) cell.probe =
        regOpBitBool (boolOpCode op) (boxContainsRat bA cell.probe)
          (boxContainsRat bB cell.probe) := by
  intro cell _
  have hnd := boxContainsRat_disjoint_false hNoOv cell.probe
  cases op with
  | union =>
    simp [disjointBoxesOut, boxUnionContainsRat, boolOpCode, regOpBitBool]
  | inter =>
    simp only [disjointBoxesOut, boxUnionContainsRat, List.any_nil, boolOpCode, regOpBitBool]
    cases hA : boxContainsRat bA cell.probe <;> cases hB : boxContainsRat bB cell.probe
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨hA, hB⟩ hnd
  | diff =>
    simp only [disjointBoxesOut, boxUnionContainsRat, List.any_cons, List.any_nil, Bool.or_false,
      boolOpCode, regOpBitBool]
    cases hA : boxContainsRat bA cell.probe <;> cases hB : boxContainsRat bB cell.probe
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨hA, hB⟩ hnd

/-- **Flagship Corollary 1A (`brep_disjoint_boxes_sound_set3`):**
For ANY two strictly well-formed separated rational boxes `bA, bB : Box3Rat` and ANY `op : BoolOp`,
ALL 11 witness-bridge hypotheses of `brep_disjoint_boolean_cert_sound_set3` and
`brep_disjoint_boolean_cert_sound_set3_explicit` are 100% discharged! -/
public theorem brep_disjoint_boxes_sound_set3 (op : BoolOp) {bA bB : Box3Rat}
    (hbA : boxStrictWf bA) (hbB : boxStrictWf bB)
    (hNoOv : Box3Rat.overlaps bA bB = false) :
    let outBs := disjointBoxesOut op bA bB
    let B_A := boxBRepRef bA
    let B_B := boxBRepRef bB
    let B_C := boxListBRepRef outBs
    let S_C := boxUnionSet3 outBs
    WatertightSheets B_C ∧
    SetDisjoint3 (GeomBoundary B_A) (GeomBoundary B_B) ∧
    SetEq3 S_C (RegOp op (BoxSet3 bA) (BoxSet3 bB)) ∧
    (op = .union → 0 < B_C.sheets.length) ∧
    (match op with
     | .union => SetEq3 S_C (fun p => BoxSet3 bA p ∨ BoxSet3 bB p)
     | .inter => SetEq3 S_C (fun _ => False)
     | .diff  => SetEq3 S_C (BoxSet3 bA)) := by
  let outBs := disjointBoxesOut op bA bB
  let B_A := boxBRepRef bA
  let B_B := boxBRepRef bB
  let B_C := boxListBRepRef outBs
  let S_C := boxUnionSet3 outBs
  let dummyKey : IvBox3Keys := ⟨f64Key0, f64Key0, f64Key0, f64Key0, f64Key0, f64Key0⟩
  let nodesA := mkSingletonBvh dummyKey (BoxSet3 bA)
  let nodesB := mkSingletonBvh dummyKey (BoxSet3 bB)
  have hRegA : IsRegularClosed (BoxSet3 bA) := boxSet3_isRegularClosed hbA
  have hRegB : IsRegularClosed (BoxSet3 bB) := boxSet3_isRegularClosed hbB
  have hRegC : IsRegularClosed S_C := by
    apply isRegularClosed_boxUnionSet3
    intro b hb
    cases op <;> simp only [outBs, disjointBoxesOut, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    · rcases hb with rfl | rfl; exact hbA; exact hbB
    · rcases hb with rfl; exact hbA
  have hBndA : SetEq3 (GeomBoundary B_A) (Boundary (BoxSet3 bA)) := boxBRepRef_geomBoundary_eq hbA
  have hBndB : SetEq3 (GeomBoundary B_B) (Boundary (BoxSet3 bB)) := boxBRepRef_geomBoundary_eq hbB
  have hTopoC : WatertightSheets B_C := boxListBRepRef_watertight outBs
  have hDisjBox : SetDisjoint3 (BoxSet3 bA) (BoxSet3 bB) :=
    box3_disjoint_of_overlaps_false bA bB hNoOv
  have hRootDisj : ∃ (ha : 0 < nodesA.length) (hb : 0 < nodesB.length),
      SetDisjoint3 (nodesA[0]'ha).pointSet (nodesB[0]'hb).pointSet :=
    ⟨by simp [nodesA, mkSingletonBvh], by simp [nodesB, mkSingletonBvh], hDisjBox⟩
  have hRootEncA : ∀ (ha : 0 < nodesA.length) (p : Pt3),
      GeomBoundary B_A p → (nodesA[0]'ha).pointSet p :=
    mkSingletonBvh_rootEnc (boxBRepRef_geomBoundary_sub_box (boxStrictWf_to_wf hbA))
  have hRootEncB : ∀ (hb : 0 < nodesB.length) (p : Pt3),
      GeomBoundary B_B p → (nodesB[0]'hb).pointSet p :=
    mkSingletonBvh_rootEnc (boxBRepRef_geomBoundary_sub_box (boxStrictWf_to_wf hbB))
  have hLenC : B_C.sheets.length = separatedPairSheetCountC op := by
    cases op <;> rfl
  have hSheetMap : DisjointSheetMapCertOk op (separatedPairSheetMap op)
      B_A.sheets.length B_B.sheets.length B_C.sheets.length := by
    rw [hLenC]
    exact disjointSheetMapCertOk_separatedPair op
  have hRaysOk : RaySamplesCertOk op (boxGridRaySamples bA bB outBs) :=
    boxGridRaySamples_certOk op bA bB outBs (disjointBoxes_gridParity op hNoOv)
  have hCover : RaySamplesCoverSolids (BoxSet3 bA) (BoxSet3 bB) S_C
      (fun p => GeomBoundary B_A p ∨ GeomBoundary B_B p) (boxGridRaySamples bA bB outBs) :=
    boxGridRaySamples_cover hbA hbB outBs
  obtain ⟨hW, hD, hEq, hU, _⟩ := brep_disjoint_boolean_cert_sound_set3
    hRegA hRegB hRegC hBndA hBndB hTopoC hRootDisj hRootEncA hRootEncB hSheetMap hRaysOk hCover
  have hExpl := brep_disjoint_boolean_cert_sound_set3_explicit hRegA hRegB hDisjBox hEq
  refine ⟨hW, hD, hEq, hU, ?_⟩
  cases op <;> exact hExpl

/-- **Flagship Corollary 1B (`brep_disjoint_ivBox3_bvh_sound_set3`):**
For ANY two separated finite IEEE-754 order-key boxes `kA, kB : IvBox3Keys` and ANY `op : BoolOp`,
constructs full 11-node multi-level binary AABB BVHs (`boxFaceBvhTree kA`, `boxFaceBvhTree kB`),
discharges `BvhTreeCoverWf`, `BvhNodesBoxSound`, `BvhLeafDisjCert`
(`NativeBRepSoundness.hBvhModels`), `BvhCoverStepsValid`, `hRootEncA`, `hRootEncB`,
`hBvhRootDisj`, `DisjointSheetMapCertOk`, `RaySamplesCertOk`, and `RaySamplesCoverSolids`, and
proves full `MasterSoundness`! -/
public theorem brep_disjoint_ivBox3_bvh_sound_set3 (op : BoolOp) {kA kB : IvBox3Keys}
    (hkA : kA.Wf) (hkB : kB.Wf)
    (hsA : boxStrictWf kA.toBox3Rat) (hsB : boxStrictWf kB.toBox3Rat)
    (hNoOv : IvBox3Keys.overlaps kA kB = false) :
    let bA := kA.toBox3Rat
    let bB := kB.toBox3Rat
    let outBs := disjointBoxesOut op bA bB
    let nodesA := (boxFaceBvhTree kA).flatten
    let nodesB := (boxFaceBvhTree kB).flatten
    BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB ∧
    BvhNodesBoxSound nodesA ∧ BvhNodesBoxSound nodesB ∧
    BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] ∧
    BvhCoverStepsValid nodesA nodesB [mkRootLeafDisjointItem] [mkRootLeafCoverStep] ∧
    WatertightSheets (boxListBRepRef outBs) ∧
    SetDisjoint3 (GeomBoundary (boxBRepRef bA)) (GeomBoundary (boxBRepRef bB)) ∧
    SetEq3 (boxUnionSet3 outBs) (RegOp op (BoxSet3 bA) (BoxSet3 bB)) := by
  let bA := kA.toBox3Rat
  let bB := kB.toBox3Rat
  let outBs := disjointBoxesOut op bA bB
  let tA := boxFaceBvhTree kA
  let tB := boxFaceBvhTree kB
  let nodesA := tA.flatten
  let nodesB := tB.flatten
  have hLA : tA.LeafSound := boxFaceBvhTree_leafSound hkA
  have hLB : tB.LeafSound := boxFaceBvhTree_leafSound hkB
  have hWfA : BvhTreeCoverWf nodesA := bvhTree_flatten_coverWf tA
  have hWfB : BvhTreeCoverWf nodesB := bvhTree_flatten_coverWf tB
  have hSndA : BvhNodesBoxSound nodesA := bvhTree_flatten_boxSound hLA
  have hSndB : BvhNodesBoxSound nodesB := bvhTree_flatten_boxSound hLB
  have haPos : 0 < nodesA.length := bvhTree_flatten_length_pos tA
  have hbPos : 0 < nodesB.length := bvhTree_flatten_length_pos tB
  have hSteps : BvhCoverStepsValid nodesA nodesB [mkRootLeafDisjointItem] [mkRootLeafCoverStep] :=
    bvhCoverStepsValid_rootLeaf haPos hbPos
  have hLeafDisj : BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] := by
    apply bvhLeafDisjCert_of_ivBox3_no_overlap hSndA hSndB
    intro it hit
    simp only [List.mem_singleton] at hit
    rw [hit]
    refine ⟨haPos, hbPos, ?_⟩
    dsimp only [mkRootLeafDisjointItem, nodesA, nodesB, BvhTree.flatten]
    rw [(bvhTree_flattenAt_head tA 0 haPos).1, (bvhTree_flattenAt_head tB 0 hbPos).1,
      boxFaceBvhTree_bbox_eq kA, boxFaceBvhTree_bbox_eq kB]
    exact hNoOv
  have hRootDisj := bvhRootDisj_of_coverSteps hWfA hWfB hLeafDisj hSteps
  have hRatNoOv : Box3Rat.overlaps bA bB = false := by
    have hDisj := ivbox3Keys_overlaps_false_sound kA kB hkA hkB hNoOv
    unfold Box3Rat.overlaps
    rw [decide_eq_false_iff_not]
    intro hov
    let px := CReal.ofRat (max bA.xmin bB.xmin)
    let py := CReal.ofRat (max bA.ymin bB.ymin)
    let pz := CReal.ofRat (max bA.zmin bB.zmin)
    have hA : BoxSet3 bA (px, py, pz) := by
      unfold BoxSet3 InBox3; dsimp only [px, py, pz]
      have hwfA := boxStrictWf_to_wf hsA
      unfold Box3Rat.Wf at hwfA
      exact ⟨(CReal.ofRat_le_iff _ _).mpr (r_le_max_left _ _),
             (CReal.ofRat_le_iff _ _).mpr (r_max_le hwfA.1 hov.2.1),
             (CReal.ofRat_le_iff _ _).mpr (r_le_max_left _ _),
             (CReal.ofRat_le_iff _ _).mpr (r_max_le hwfA.2.1 hov.2.2.2.1),
             (CReal.ofRat_le_iff _ _).mpr (r_le_max_left _ _),
             (CReal.ofRat_le_iff _ _).mpr (r_max_le hwfA.2.2 hov.2.2.2.2.2)⟩
    have hB : BoxSet3 bB (px, py, pz) := by
      unfold BoxSet3 InBox3; dsimp only [px, py, pz]
      have hwfB := boxStrictWf_to_wf hsB
      unfold Box3Rat.Wf at hwfB
      exact ⟨(CReal.ofRat_le_iff _ _).mpr (r_le_max_right _ _),
             (CReal.ofRat_le_iff _ _).mpr (r_max_le hov.1 hwfB.1),
             (CReal.ofRat_le_iff _ _).mpr (r_le_max_right _ _),
             (CReal.ofRat_le_iff _ _).mpr (r_max_le hov.2.2.1 hwfB.2.1),
             (CReal.ofRat_le_iff _ _).mpr (r_le_max_right _ _),
             (CReal.ofRat_le_iff _ _).mpr (r_max_le hov.2.2.2.2.1 hwfB.2.2)⟩
    exact hDisj (px, py, pz) hA hB
  have hRegA := boxSet3_isRegularClosed hsA
  have hRegB := boxSet3_isRegularClosed hsB
  have hRegC : IsRegularClosed (boxUnionSet3 outBs) := by
    apply isRegularClosed_boxUnionSet3
    intro b hb
    cases op <;> simp only [outBs, disjointBoxesOut, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    · rcases hb with rfl | rfl; exact hsA; exact hsB
    · rcases hb with rfl; exact hsA
  have hLenC : (boxListBRepRef outBs).sheets.length = separatedPairSheetCountC op := by
    cases op <;> rfl
  have hSheetMap : DisjointSheetMapCertOk op (separatedPairSheetMap op)
      (boxBRepRef bA).sheets.length (boxBRepRef bB).sheets.length
      (boxListBRepRef outBs).sheets.length := by
    rw [hLenC]; exact disjointSheetMapCertOk_separatedPair op
  obtain ⟨hW, hD, hEq, _⟩ := brep_disjoint_boolean_cert_sound_set3
    hRegA hRegB hRegC (boxBRepRef_geomBoundary_eq hsA) (boxBRepRef_geomBoundary_eq hsB)
    (boxListBRepRef_watertight outBs) hRootDisj
    (boxFaceBvhTree_rootEnc kA) (boxFaceBvhTree_rootEnc kB)
    hSheetMap
    (boxGridRaySamples_certOk op bA bB outBs (disjointBoxes_gridParity op hRatNoOv))
    (boxGridRaySamples_cover hsA hsB outBs)
  exact ⟨hWfA, hWfB, hSndA, hSndB, hLeafDisj, hSteps, hW, hD, hEq⟩

/-- Concrete separated unit cubes `[0, 1]³` and `[2, 3] × [0, 1]²` as exact finite `IvBox3Keys`. -/
@[expose] public def unitCubeKeys01 : IvBox3Keys :=
  ⟨f64Key0, f64Key1, f64Key0, f64Key1, f64Key0, f64Key1⟩

@[expose] public def unitCubeKeys23 : IvBox3Keys :=
  ⟨f64Key2, f64Key3, f64Key0, f64Key1, f64Key0, f64Key1⟩

/-- **Concrete Zero-Hypothesis Separated Cubes Soundness (`[0, 1]³` vs `[2, 3] × [0, 1]²`):**
zero geometric assumptions left open across ALL 3 Boolean ops `.union`, `.inter`, `.diff`! -/
public theorem concrete_separated_cubes_sound_set3 (op : BoolOp) :
    let bA := unitCubeKeys01.toBox3Rat
    let bB := unitCubeKeys23.toBox3Rat
    let outBs := disjointBoxesOut op bA bB
    let nodesA := (boxFaceBvhTree unitCubeKeys01).flatten
    let nodesB := (boxFaceBvhTree unitCubeKeys23).flatten
    BvhTreeCoverWf nodesA ∧ BvhTreeCoverWf nodesB ∧
    BvhNodesBoxSound nodesA ∧ BvhNodesBoxSound nodesB ∧
    BvhLeafDisjCert nodesA nodesB [mkRootLeafDisjointItem] ∧
    BvhCoverStepsValid nodesA nodesB [mkRootLeafDisjointItem] [mkRootLeafCoverStep] ∧
    WatertightSheets (boxListBRepRef outBs) ∧
    SetDisjoint3 (GeomBoundary (boxBRepRef bA)) (GeomBoundary (boxBRepRef bB)) ∧
    SetEq3 (boxUnionSet3 outBs) (RegOp op (BoxSet3 bA) (BoxSet3 bB)) := by
  have ⟨⟨hf0, hr0⟩, ⟨hf1, hr1⟩, ⟨hf2, hr2⟩, ⟨hf3, hr3⟩, _⟩ := f64Key_canonical_facts
  have hkA : unitCubeKeys01.Wf :=
    ⟨hf0, hf1, hf0, hf1, hf0, hf1, by decide, by decide, by decide⟩
  have hkB : unitCubeKeys23.Wf :=
    ⟨hf2, hf3, hf0, hf1, hf0, hf1, by decide, by decide, by decide⟩
  have hsA : boxStrictWf unitCubeKeys01.toBox3Rat := by
    unfold boxStrictWf IvBox3Keys.toBox3Rat unitCubeKeys01
    dsimp only; rw [hr0, hr1]; decide
  have hsB : boxStrictWf unitCubeKeys23.toBox3Rat := by
    unfold boxStrictWf IvBox3Keys.toBox3Rat unitCubeKeys23
    dsimp only; rw [hr0, hr1, hr2, hr3]; decide
  exact brep_disjoint_ivBox3_bvh_sound_set3 op hkA hkB hsA hsB (by decide)

/-! ## 2. Parametric & Concrete Intersecting Dual-Partition + L3 Soundness (0 Open Bridges) -/

/-- Canonical integer UV rectangles used to tile split planar box faces with proven
`UvRect.NoSelfCross` non-crossing certificates. -/
@[expose] public def uvRectFull     : UvRect := ⟨0, 2, 0, 2⟩
@[expose] public def uvRectLeft     : UvRect := ⟨0, 1, 0, 2⟩
@[expose] public def uvRectRight    : UvRect := ⟨1, 2, 0, 2⟩
@[expose] public def uvRectBotLeft  : UvRect := ⟨0, 1, 0, 1⟩
@[expose] public def uvRectTopRight : UvRect := ⟨1, 2, 1, 2⟩
@[expose] public def uvRectBotRight : UvRect := ⟨1, 2, 0, 1⟩
@[expose] public def uvRectTopLeft  : UvRect := ⟨0, 1, 1, 2⟩

public theorem uvRectFull_wf : uvRectFull.Wf := ⟨by decide, by decide⟩
public theorem uvRectLeft_wf : uvRectLeft.Wf := ⟨by decide, by decide⟩
public theorem uvRectRight_wf : uvRectRight.Wf := ⟨by decide, by decide⟩
public theorem uvRectBotLeft_wf : uvRectBotLeft.Wf := ⟨by decide, by decide⟩
public theorem uvRectTopRight_wf : uvRectTopRight.Wf := ⟨by decide, by decide⟩
public theorem uvRectBotRight_wf : uvRectBotRight.Wf := ⟨by decide, by decide⟩
public theorem uvRectTopLeft_wf : uvRectTopLeft.Wf := ⟨by decide, by decide⟩

/-- Geometrically exact 20-sub-face dual-partition UV face specs for two slab-overlapping boxes
`[x0,x1]×[y0,y1]×[z0,z1]` and `[x0',x1']×[y0,y1]×[z0,z1]` (`x0 < x0' < x1 < x1'`):
- Box A (`originShell = 0`): `x = x0` (`inOther = 0`), `x = x1` (`inOther = 1`), and each of the 4
  side faces (`z = z0, z1, y = y0, y1`) split at `x = x0'` into left exterior strip (`inOther = 0`)
  and right coplanar strip (`inOther = 2`).
- Box B (`originShell = 1`): `x = x0'` (`inOther = 1`), `x = x1'` (`inOther = 0`), and each of the
  4 side faces split at `x = x1` into left coplanar strip (`inOther = 2`) and right exterior strip
  (`inOther = 0`).
Every entry carries BOTH `faceNestingValid_rect` AND a genuine `UvNoCrossCert.ofRect` witness! -/
@[expose] public def slabOverlapBoxUvSpecs : List CertifiedUvFaceSpec :=
  [ mkRectUvFaceSpec 0 4 0 uvRectFull  (by decide) (by decide) uvRectFull_wf
  , mkRectUvFaceSpec 0 5 1 uvRectFull  (by decide) (by decide) uvRectFull_wf
  , mkRectUvFaceSpec 0 0 0 uvRectLeft  (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 0 0 2 uvRectRight (by decide) (by decide) uvRectRight_wf
  , mkRectUvFaceSpec 0 1 0 uvRectLeft  (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 0 1 2 uvRectRight (by decide) (by decide) uvRectRight_wf
  , mkRectUvFaceSpec 0 2 0 uvRectLeft  (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 0 2 2 uvRectRight (by decide) (by decide) uvRectRight_wf
  , mkRectUvFaceSpec 0 3 0 uvRectLeft  (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 0 3 2 uvRectRight (by decide) (by decide) uvRectRight_wf
  , mkRectUvFaceSpec 1 4 1 uvRectFull  (by decide) (by decide) uvRectFull_wf
  , mkRectUvFaceSpec 1 5 0 uvRectFull  (by decide) (by decide) uvRectFull_wf
  , mkRectUvFaceSpec 1 0 2 uvRectLeft  (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 1 0 0 uvRectRight (by decide) (by decide) uvRectRight_wf
  , mkRectUvFaceSpec 1 1 2 uvRectLeft  (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 1 1 0 uvRectRight (by decide) (by decide) uvRectRight_wf
  , mkRectUvFaceSpec 1 2 2 uvRectLeft  (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 1 2 0 uvRectRight (by decide) (by decide) uvRectRight_wf
  , mkRectUvFaceSpec 1 3 2 uvRectLeft  (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 1 3 0 uvRectRight (by decide) (by decide) uvRectRight_wf ]

/-- Exact surviving sub-face count of `slabOverlapBoxUvSpecs`: `6` for `.inter` and `.diff`
(matching `boxBRepRef outB`'s 6 faces 1-to-1!), `14` rectangular sub-faces for `.union`. -/
@[expose] public def slabOverlapKeptCount : BoolOp → Nat
  | .union => 14
  | .inter => 6
  | .diff  => 6

public theorem slabOverlapBoxUvSpecs_certOk (op : BoolOp) :
    UvFaceCoverCertOk op (buildFaceMapEntries op slabOverlapBoxUvSpecs)
      (slabOverlapKeptCount op) := by
  have hCnt : (slabOverlapBoxUvSpecs.filter fun s =>
      faceKeptBool op s.originShell s.inOther).length = slabOverlapKeptCount op := by
    cases op <;> rfl
  rw [← hCnt]
  apply uvFaceCoverCertOk_buildFaceMapEntries
  · simp [slabOverlapBoxUvSpecs]
  · intro _
    exact ⟨mkRectUvFaceSpec 0 4 0 uvRectFull (by decide) (by decide) uvRectFull_wf,
      by simp [slabOverlapBoxUvSpecs], by decide⟩

/-- Geometrically exact 24-sub-face dual-partition UV face specs for two 3D corner-overlapping
boxes (`x0 < x0' < x1 < x1'`, `y0 < y0' < y1 < y1'`, `z0 < z0' < z1 < z1'`), with **ZERO**
coplanar faces (`inOther ≤ 1` everywhere!):
- Box A (`originShell = 0`): 3 outer faces (`0, 2, 4`, `inOther = 0`) + 3 intersecting faces
  (`1, 3, 5`) each partitioned into 1 inner corner rect (`inOther = 1`) and 2 outer L-strips
  (`inOther = 0`).
- Box B (`originShell = 1`): 3 outer faces (`1, 3, 5`, `inOther = 0`) + 3 intersecting faces
  (`0, 2, 4`) each partitioned into 1 inner corner rect (`inOther = 1`) and 2 outer L-strips
  (`inOther = 0`).
Every entry carries BOTH `faceNestingValid_rect` AND a genuine `UvNoCrossCert.ofRect` witness! -/
@[expose] public def cornerOverlapBoxUvSpecs : List CertifiedUvFaceSpec :=
  [ mkRectUvFaceSpec 0 0 0 uvRectFull     (by decide) (by decide) uvRectFull_wf
  , mkRectUvFaceSpec 0 2 0 uvRectFull     (by decide) (by decide) uvRectFull_wf
  , mkRectUvFaceSpec 0 4 0 uvRectFull     (by decide) (by decide) uvRectFull_wf
  , mkRectUvFaceSpec 0 1 1 uvRectTopRight (by decide) (by decide) uvRectTopRight_wf
  , mkRectUvFaceSpec 0 1 0 uvRectLeft     (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 0 1 0 uvRectBotRight (by decide) (by decide) uvRectBotRight_wf
  , mkRectUvFaceSpec 0 3 1 uvRectTopRight (by decide) (by decide) uvRectTopRight_wf
  , mkRectUvFaceSpec 0 3 0 uvRectLeft     (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 0 3 0 uvRectBotRight (by decide) (by decide) uvRectBotRight_wf
  , mkRectUvFaceSpec 0 5 1 uvRectTopRight (by decide) (by decide) uvRectTopRight_wf
  , mkRectUvFaceSpec 0 5 0 uvRectLeft     (by decide) (by decide) uvRectLeft_wf
  , mkRectUvFaceSpec 0 5 0 uvRectBotRight (by decide) (by decide) uvRectBotRight_wf
  , mkRectUvFaceSpec 1 1 0 uvRectFull     (by decide) (by decide) uvRectFull_wf
  , mkRectUvFaceSpec 1 3 0 uvRectFull     (by decide) (by decide) uvRectFull_wf
  , mkRectUvFaceSpec 1 5 0 uvRectFull     (by decide) (by decide) uvRectFull_wf
  , mkRectUvFaceSpec 1 0 1 uvRectBotLeft  (by decide) (by decide) uvRectBotLeft_wf
  , mkRectUvFaceSpec 1 0 0 uvRectRight    (by decide) (by decide) uvRectRight_wf
  , mkRectUvFaceSpec 1 0 0 uvRectTopLeft  (by decide) (by decide) uvRectTopLeft_wf
  , mkRectUvFaceSpec 1 2 1 uvRectBotLeft  (by decide) (by decide) uvRectBotLeft_wf
  , mkRectUvFaceSpec 1 2 0 uvRectRight    (by decide) (by decide) uvRectRight_wf
  , mkRectUvFaceSpec 1 2 0 uvRectTopLeft  (by decide) (by decide) uvRectTopLeft_wf
  , mkRectUvFaceSpec 1 4 1 uvRectBotLeft  (by decide) (by decide) uvRectBotLeft_wf
  , mkRectUvFaceSpec 1 4 0 uvRectRight    (by decide) (by decide) uvRectRight_wf
  , mkRectUvFaceSpec 1 4 0 uvRectTopLeft  (by decide) (by decide) uvRectTopLeft_wf ]

/-- Exact surviving sub-face count of `cornerOverlapBoxUvSpecs`: `6` for `.inter`, `12` for
`.diff` (`9` outer A + `3` flipped inner B), `18` for `.union` (`9` A + `9` B). -/
@[expose] public def cornerOverlapKeptCount : BoolOp → Nat
  | .union => 18
  | .inter => 6
  | .diff  => 12

/-- Strictly zero coplanar tags (`inOther ≤ 1`) across all 24 sub-faces of
`cornerOverlapBoxUvSpecs`! -/
public theorem cornerOverlapBoxUvSpecs_no_coplanar :
    ∀ s ∈ cornerOverlapBoxUvSpecs, s.inOther ≤ 1 := by
  intro s hs
  simp only [cornerOverlapBoxUvSpecs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact by decide

/-- Strictly zero coplanar entries (`e.inOther ≤ 1`) in the emitted `FaceMapEntryModel` list for
3D corner-overlapping boxes! -/
public theorem cornerOverlapBoxUvSpecs_fmap_no_coplanar (op : BoolOp) :
    ∀ e ∈ buildFaceMapEntries op cornerOverlapBoxUvSpecs, e.inOther ≤ 1 := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have ⟨hLen, hBack⟩ := buildFaceMapEntries_backed_by_certs op cornerOverlapBoxUvSpecs
  have hjS : j < cornerOverlapBoxUvSpecs.length := hLen ▸ hj
  have hb := hBack j hjS
  have hEqIn : ((buildFaceMapEntries op cornerOverlapBoxUvSpecs)[j]'hj).inOther =
      (cornerOverlapBoxUvSpecs[j]'hjS).inOther := hb.2.2.1
  rw [hEqIn]
  exact cornerOverlapBoxUvSpecs_no_coplanar _ (List.getElem_mem hjS)

public theorem cornerOverlapBoxUvSpecs_certOk (op : BoolOp) :
    UvFaceCoverCertOk op (buildFaceMapEntries op cornerOverlapBoxUvSpecs)
      (cornerOverlapKeptCount op) := by
  have hCnt : (cornerOverlapBoxUvSpecs.filter fun s =>
      faceKeptBool op s.originShell s.inOther).length = cornerOverlapKeptCount op := by
    cases op <;> rfl
  rw [← hCnt]
  apply uvFaceCoverCertOk_buildFaceMapEntries
  · simp [cornerOverlapBoxUvSpecs]
  · intro _
    exact ⟨mkRectUvFaceSpec 0 0 0 uvRectFull (by decide) (by decide) uvRectFull_wf,
      by simp [cornerOverlapBoxUvSpecs], by decide⟩

/-- Explicit single-box output of two slab-overlapping boxes `[x0,x1]×Y×Z` and `[x0',x1']×Y×Z`. -/
@[expose] public def slabOverlapOutBox (op : BoolOp)
    (x0 x0' x1 x1' y0 y1 z0 z1 : Rat) : Box3Rat :=
  match op with
  | .union => ⟨x0, x1', y0, y1, z0, z1⟩
  | .inter => ⟨x0', x1, y0, y1, z0, z1⟩
  | .diff  => ⟨x0, x0', y0, y1, z0, z1⟩

private theorem not_onFace_imp_open_rat {b : Box3Rat} {p : Rat × Rat × Rat}
    (hin : boxContainsRat b p = true) (hnf : boxOnFaceRat b p = false) :
    b.xmin < p.1 ∧ p.1 < b.xmax ∧ b.ymin < p.2.1 ∧ p.2.1 < b.ymax ∧
    b.zmin < p.2.2 ∧ p.2.2 < b.zmax := by
  unfold boxOnFaceRat at hnf
  rw [hin, Bool.true_and, decide_eq_false_iff_not] at hnf
  unfold boxContainsRat at hin
  rw [decide_eq_true_eq] at hin
  exact ⟨r_lt_of_le_ne hin.1 (fun h => hnf (Or.inl h.symm)),
    r_lt_of_le_ne hin.2.1 (fun h => hnf (Or.inr (Or.inl h))),
    r_lt_of_le_ne hin.2.2.1 (fun h => hnf (Or.inr (Or.inr (Or.inl h.symm)))),
    r_lt_of_le_ne hin.2.2.2.1 (fun h => hnf (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    r_lt_of_le_ne hin.2.2.2.2.1 (fun h => hnf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))),
    r_lt_of_le_ne hin.2.2.2.2.2 (fun h => hnf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))⟩

private theorem slabOverlap_gridParity (op : BoolOp)
    {x0 x0' x1 x1' y0 y1 z0 z1 : Rat}
    (hx1 : x0 < x0') (hx2 : x0' < x1) (hx3 : x1 < x1') (_hy : y0 < y1) (_hz : z0 < z1) :
    let bA : Box3Rat := ⟨x0, x1, y0, y1, z0, z1⟩
    let bB : Box3Rat := ⟨x0', x1', y0, y1, z0, z1⟩
    let outB := slabOverlapOutBox op x0 x0' x1 x1' y0 y1 z0 z1
    ∀ cell ∈ boxGridOffCells bA bB [outB],
      boxUnionContainsRat [outB] cell.probe =
        regOpBitBool (boolOpCode op) (boxContainsRat bA cell.probe)
          (boxContainsRat bB cell.probe) := by
  intro bA bB outB cell hcell
  unfold boxGridOffCells at hcell
  rw [List.mem_filter] at hcell
  have hnf := hcell.2
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hnf
  obtain ⟨hnfA, hnfB⟩ := hnf
  simp only [boxUnionContainsRat, List.any_cons, List.any_nil, Bool.or_false]
  cases op with
  | union =>
    simp only [boolOpCode, regOpBitBool]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, boxContainsRat, decide_eq_true_eq, outB, slabOverlapOutBox, bA, bB]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      rcases Rat.le_total (a := cell.probe.1) (b := x1) with hle | hge
      · exact Or.inl ⟨h1, hle, h3, h4, h5, h6⟩
      · exact Or.inr ⟨Rat.le_trans (Rat.le_of_lt hx2) hge, h2, h3, h4, h5, h6⟩
    · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩)
      · exact ⟨h1, Rat.le_trans h2 (Rat.le_of_lt hx3), h3, h4, h5, h6⟩
      · exact ⟨Rat.le_trans (Rat.le_of_lt hx1) h1, h2, h3, h4, h5, h6⟩
  | inter =>
    simp only [boolOpCode, regOpBitBool]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, boxContainsRat, decide_eq_true_eq, outB, slabOverlapOutBox, bA, bB]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨Rat.le_trans (Rat.le_of_lt hx1) h1, h2, h3, h4, h5, h6⟩,
             ⟨h1, Rat.le_trans h2 (Rat.le_of_lt hx3), h3, h4, h5, h6⟩⟩
    · rintro ⟨⟨_, h2, h3, h4, h5, h6⟩, ⟨h1, _, _, _, _, _⟩⟩
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  | diff =>
    simp only [boolOpCode, regOpBitBool]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · intro hOut
      unfold boxContainsRat at hOut; rw [decide_eq_true_eq] at hOut
      dsimp only [outB, slabOverlapOutBox] at hOut
      have hInA : boxContainsRat bA cell.probe = true := by
        unfold boxContainsRat; rw [decide_eq_true_eq]; dsimp only [bA]
        exact ⟨hOut.1, Rat.le_trans hOut.2.1 (Rat.le_of_lt hx2), hOut.2.2⟩
      refine ⟨hInA, Bool.eq_false_iff.mpr fun hInB => ?_⟩
      have hOpenB := not_onFace_imp_open_rat hInB hnfB
      dsimp only [bB] at hOpenB
      exact Rat.not_le.mpr hOpenB.1 hOut.2.1
    · rintro ⟨hInA, hNotB⟩
      unfold boxContainsRat at hInA hNotB ⊢
      rw [decide_eq_true_eq] at hInA ⊢
      rw [decide_eq_false_iff_not] at hNotB
      dsimp only [outB, slabOverlapOutBox, bA, bB] at hInA hNotB ⊢
      refine ⟨hInA.1, ?_, hInA.2.2⟩
      exact Rat.le_of_lt (Rat.not_le.mp fun hge =>
        hNotB ⟨hge, Rat.le_trans hInA.2.1 (Rat.le_of_lt hx3), hInA.2.2⟩)

/-- **Flagship Corollary 2A (`brep_overlapping_slab_boxes_sound_set3`):**
For ANY two parametrically overlapping slab boxes (`x0 < x0' < x1 < x1'`, `y0 < y1`, `z0 < z1`)
and ANY `op : BoolOp` (and ANY optional certified L3 lists `l3Disj`, `l3Coinc`), ALL witness-bridge
hypotheses of `brep_full_dual_partition_cert_sound_set3` are 100% discharged! -/
public theorem brep_overlapping_slab_boxes_sound_set3 (op : BoolOp)
    {x0 x0' x1 x1' y0 y1 z0 z1 : Rat}
    (hx1 : x0 < x0') (hx2 : x0' < x1) (hx3 : x1 < x1') (hy : y0 < y1) (hz : z0 < z1)
    (l3Disj : List L3DisjointCertItem) (l3Coinc : List L3CoincidentCertItem) :
    let bA : Box3Rat := ⟨x0, x1, y0, y1, z0, z1⟩
    let bB : Box3Rat := ⟨x0', x1', y0, y1, z0, z1⟩
    let outB := slabOverlapOutBox op x0 x0' x1 x1' y0 y1 z0 z1
    let fmap := buildFaceMapEntries op slabOverlapBoxUvSpecs
    WatertightSheets (boxBRepRef outB) ∧
    SetEq3 (BoxSet3 outB) (RegOp op (BoxSet3 bA) (BoxSet3 bB)) ∧
    (fmap.filter fun e => e.kept == 1).length = slabOverlapKeptCount op ∧
    (∀ e ∈ fmap, e.uvLoopsOk = 1 ∧ e.noCrossOk = 1) ∧
    (∀ item ∈ l3Disj, SetDisjoint3 item.S1 item.S2) ∧
    (∀ item ∈ l3Coinc, SetEq3 (ZeroLocusR3 item.G1) (ZeroLocusR3 item.G2)) := by
  let bA : Box3Rat := ⟨x0, x1, y0, y1, z0, z1⟩
  let bB : Box3Rat := ⟨x0', x1', y0, y1, z0, z1⟩
  let outB := slabOverlapOutBox op x0 x0' x1 x1' y0 y1 z0 z1
  have hsA : boxStrictWf bA := ⟨r_lt_tr hx1 hx2, hy, hz⟩
  have hsB : boxStrictWf bB := ⟨r_lt_tr hx2 hx3, hy, hz⟩
  have hsC : boxStrictWf outB := by
    cases op
    · exact ⟨r_lt_tr (r_lt_tr hx1 hx2) hx3, hy, hz⟩
    · exact ⟨hx2, hy, hz⟩
    · exact ⟨hx1, hy, hz⟩
  have hUnionEq : SetEq3 (BoxSet3 outB) (boxUnionSet3 [outB]) := by
    intro p; simp [boxUnionSet3]
  have hCover : RaySamplesCoverSolids (BoxSet3 bA) (BoxSet3 bB) (BoxSet3 outB)
      (fun p => GeomBoundary (boxBRepRef bA) p ∨ GeomBoundary (boxBRepRef bB) p)
      (boxGridRaySamples bA bB [outB]) := by
    intro p hnp
    obtain ⟨s, hsm, hA, hB, hC⟩ := boxGridRaySamples_cover hsA hsB [outB] p hnp
    exact ⟨s, hsm, hA, hB, hC.trans (hUnionEq p).symm⟩
  obtain ⟨hW, hEq, _, hKeptCnt, hLoops, hDisj, hCoinc⟩ :=
    brep_full_dual_partition_cert_sound_set3 (l3Disj := l3Disj) (l3Coinc := l3Coinc)
      (boxSet3_isRegularClosed hsA) (boxSet3_isRegularClosed hsB) (boxSet3_isRegularClosed hsC)
      (boxBRepRef_geomBoundary_eq hsA) (boxBRepRef_geomBoundary_eq hsB)
      (boxBRepRef_watertight outB)
      (slabOverlapBoxUvSpecs_certOk op)
      (boxGridRaySamples_certOk op bA bB [outB]
        (slabOverlap_gridParity op hx1 hx2 hx3 hy hz))
      hCover
  exact ⟨hW, hEq, hKeptCnt, hLoops, hDisj, hCoinc⟩

/-- Explicit finite box decomposition of two 3D corner-overlapping boxes
`[x0,x1]×[y0,y1]×[z0,z1]` and `[x0',x1']×[y0',y1']×[z0',z1']`:
- `.union`: 2-box non-convex L-union `[bA, bB]`
- `.inter`: single overlap box `[[x0',x1]×[y0',y1]×[z0',z1]]`
- `.diff`:  **3-box notched-cube decomposition**! -/
@[expose] public def cornerOverlapOutBoxes (op : BoolOp)
    (x0 x0' x1 x1' y0 y0' y1 y1' z0 z0' z1 z1' : Rat) : List Box3Rat :=
  match op with
  | .union => [⟨x0, x1, y0, y1, z0, z1⟩, ⟨x0', x1', y0', y1', z0', z1'⟩]
  | .inter => [⟨x0', x1, y0', y1, z0', z1⟩]
  | .diff  => [⟨x0, x0', y0, y1, z0, z1⟩,
               ⟨x0', x1, y0, y0', z0, z1⟩,
               ⟨x0', x1, y0', y1, z0, z0'⟩]

private theorem cornerOverlap_gridParity (op : BoolOp)
    {x0 x0' x1 x1' y0 y0' y1 y1' z0 z0' z1 z1' : Rat}
    (hx1 : x0 < x0') (hx2 : x0' < x1) (hx3 : x1 < x1')
    (hy1 : y0 < y0') (hy2 : y0' < y1) (hy3 : y1 < y1')
    (hz1 : z0 < z0') (hz2 : z0' < z1) (hz3 : z1 < z1') :
    let bA : Box3Rat := ⟨x0, x1, y0, y1, z0, z1⟩
    let bB : Box3Rat := ⟨x0', x1', y0', y1', z0', z1'⟩
    let outBs := cornerOverlapOutBoxes op x0 x0' x1 x1' y0 y0' y1 y1' z0 z0' z1 z1'
    ∀ cell ∈ boxGridOffCells bA bB outBs,
      boxUnionContainsRat outBs cell.probe =
        regOpBitBool (boolOpCode op) (boxContainsRat bA cell.probe)
          (boxContainsRat bB cell.probe) := by
  intro bA bB outBs cell hcell
  unfold boxGridOffCells at hcell
  rw [List.mem_filter] at hcell
  have hnf := hcell.2
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hnf
  obtain ⟨hnfA, hnfB⟩ := hnf
  cases op with
  | union =>
    simp [outBs, cornerOverlapOutBoxes, boxUnionContainsRat, boolOpCode, regOpBitBool, bA, bB]
  | inter =>
    simp only [outBs, cornerOverlapOutBoxes, boxUnionContainsRat, List.any_cons, List.any_nil,
      Bool.or_false, boolOpCode, regOpBitBool]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, boxContainsRat, decide_eq_true_eq, bA, bB]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨Rat.le_trans (Rat.le_of_lt hx1) h1, h2,
              Rat.le_trans (Rat.le_of_lt hy1) h3, h4,
              Rat.le_trans (Rat.le_of_lt hz1) h5, h6⟩,
             ⟨h1, Rat.le_trans h2 (Rat.le_of_lt hx3),
              h3, Rat.le_trans h4 (Rat.le_of_lt hy3),
              h5, Rat.le_trans h6 (Rat.le_of_lt hz3)⟩⟩
    · rintro ⟨⟨_, h2, _, h4, _, h6⟩, ⟨h1, _, h3, _, h5, _⟩⟩
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  | diff =>
    simp only [outBs, cornerOverlapOutBoxes, boxUnionContainsRat, List.any_cons, List.any_nil,
      Bool.or_false, boolOpCode, regOpBitBool]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · intro hOut
      have hInA : boxContainsRat bA cell.probe = true := by
        unfold boxContainsRat at hOut ⊢
        simp only [decide_eq_true_eq] at hOut ⊢
        dsimp only [bA]
        rcases hOut with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
            ⟨h1, h2, h3, h4, h5, h6⟩
        · exact ⟨h1, Rat.le_trans h2 (Rat.le_of_lt hx2), h3, h4, h5, h6⟩
        · exact ⟨Rat.le_trans (Rat.le_of_lt hx1) h1, h2,
                 h3, Rat.le_trans h4 (Rat.le_of_lt hy2), h5, h6⟩
        · exact ⟨Rat.le_trans (Rat.le_of_lt hx1) h1, h2,
                 Rat.le_trans (Rat.le_of_lt hy1) h3, h4,
                 h5, Rat.le_trans h6 (Rat.le_of_lt hz2)⟩
      refine ⟨hInA, Bool.eq_false_iff.mpr fun hInB => ?_⟩
      have hOpenB := not_onFace_imp_open_rat hInB hnfB
      unfold boxContainsRat at hOut
      simp only [decide_eq_true_eq] at hOut
      dsimp only [bB] at hOpenB
      rcases hOut with h1 | h2 | h3
      · exact Rat.not_le.mpr hOpenB.1 h1.2.1
      · exact Rat.not_le.mpr hOpenB.2.2.1 h2.2.2.2.1
      · exact Rat.not_le.mpr hOpenB.2.2.2.2.1 h3.2.2.2.2.2
    · rintro ⟨hInA, hNotB⟩
      unfold boxContainsRat at hInA hNotB ⊢
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hInA hNotB ⊢
      dsimp only [bA, bB] at hInA hNotB
      by_cases hpx : cell.probe.1 ≤ x0'
      · exact Or.inl ⟨hInA.1, hpx, hInA.2.2⟩
      · have hpx' : x0' ≤ cell.probe.1 := Rat.le_of_lt (Rat.not_le.mp hpx)
        by_cases hpy : cell.probe.2.1 ≤ y0'
        · exact Or.inr (Or.inl ⟨hpx', hInA.2.1, hInA.2.2.1, hpy, hInA.2.2.2.2⟩)
        · have hpy' : y0' ≤ cell.probe.2.1 := Rat.le_of_lt (Rat.not_le.mp hpy)
          have hpz : cell.probe.2.2 ≤ z0' :=
            Rat.le_of_lt (Rat.not_le.mp fun hge => hNotB
              ⟨hpx', Rat.le_trans hInA.2.1 (Rat.le_of_lt hx3),
               hpy', Rat.le_trans hInA.2.2.2.1 (Rat.le_of_lt hy3),
               hge, Rat.le_trans hInA.2.2.2.2.2 (Rat.le_of_lt hz3)⟩)
          exact Or.inr (Or.inr ⟨hpx', hInA.2.1, hpy', hInA.2.2.2.1, hInA.2.2.2.2.1, hpz⟩)

/-- **Flagship Corollary 2B (`brep_overlapping_3d_corner_boxes_sound_set3`):**
For ANY two parametrically 3D corner-overlapping boxes (`x0 < x0' < x1 < x1'`,
`y0 < y0' < y1 < y1'`, `z0 < z0' < z1 < z1'`) and ANY `op : BoolOp`, unconditionally discharges
`brep_full_dual_partition_cert_sound_set3` — proving exact `SetEq3` for the non-convex 2-box
union, single-box intersection, AND **3-box notched-cube difference**! -/
public theorem brep_overlapping_3d_corner_boxes_sound_set3 (op : BoolOp)
    {x0 x0' x1 x1' y0 y0' y1 y1' z0 z0' z1 z1' : Rat}
    (hx1 : x0 < x0') (hx2 : x0' < x1) (hx3 : x1 < x1')
    (hy1 : y0 < y0') (hy2 : y0' < y1) (hy3 : y1 < y1')
    (hz1 : z0 < z0') (hz2 : z0' < z1) (hz3 : z1 < z1')
    (l3Disj : List L3DisjointCertItem) (l3Coinc : List L3CoincidentCertItem) :
    let bA : Box3Rat := ⟨x0, x1, y0, y1, z0, z1⟩
    let bB : Box3Rat := ⟨x0', x1', y0', y1', z0', z1'⟩
    let outBs := cornerOverlapOutBoxes op x0 x0' x1 x1' y0 y0' y1 y1' z0 z0' z1 z1'
    let fmap := buildFaceMapEntries op cornerOverlapBoxUvSpecs
    WatertightSheets (boxListBRepRef outBs) ∧
    SetEq3 (boxUnionSet3 outBs) (RegOp op (BoxSet3 bA) (BoxSet3 bB)) ∧
    (fmap.filter fun e => e.kept == 1).length = cornerOverlapKeptCount op ∧
    (∀ e ∈ fmap, e.inOther ≤ 1) ∧
    (∀ e ∈ fmap, e.uvLoopsOk = 1 ∧ e.noCrossOk = 1) ∧
    (∀ item ∈ l3Disj, SetDisjoint3 item.S1 item.S2) ∧
    (∀ item ∈ l3Coinc, SetEq3 (ZeroLocusR3 item.G1) (ZeroLocusR3 item.G2)) := by
  let bA : Box3Rat := ⟨x0, x1, y0, y1, z0, z1⟩
  let bB : Box3Rat := ⟨x0', x1', y0', y1', z0', z1'⟩
  let outBs := cornerOverlapOutBoxes op x0 x0' x1 x1' y0 y0' y1 y1' z0 z0' z1 z1'
  have hsA : boxStrictWf bA := ⟨r_lt_tr hx1 hx2, r_lt_tr hy1 hy2, r_lt_tr hz1 hz2⟩
  have hsB : boxStrictWf bB := ⟨r_lt_tr hx2 hx3, r_lt_tr hy2 hy3, r_lt_tr hz2 hz3⟩
  have hRegC : IsRegularClosed (boxUnionSet3 outBs) := by
    apply isRegularClosed_boxUnionSet3
    intro b hb
    cases op <;> simp only [outBs, cornerOverlapOutBoxes, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    · rcases hb with rfl | rfl
      · exact hsA
      · exact hsB
    · rcases hb with rfl; exact ⟨hx2, hy2, hz2⟩
    · rcases hb with rfl | rfl | rfl
      · exact ⟨hx1, r_lt_tr hy1 hy2, r_lt_tr hz1 hz2⟩
      · exact ⟨hx2, hy1, r_lt_tr hz1 hz2⟩
      · exact ⟨hx2, hy2, hz1⟩
  obtain ⟨hW, hEq, _, hKeptCnt, hLoops, hDisj, hCoinc⟩ :=
    brep_full_dual_partition_cert_sound_set3 (l3Disj := l3Disj) (l3Coinc := l3Coinc)
      (boxSet3_isRegularClosed hsA) (boxSet3_isRegularClosed hsB) hRegC
      (boxBRepRef_geomBoundary_eq hsA) (boxBRepRef_geomBoundary_eq hsB)
      (boxListBRepRef_watertight outBs)
      (cornerOverlapBoxUvSpecs_certOk op)
      (boxGridRaySamples_certOk op bA bB outBs
        (cornerOverlap_gridParity op hx1 hx2 hx3 hy1 hy2 hy3 hz1 hz2 hz3))
      (boxGridRaySamples_cover hsA hsB outBs)
  exact ⟨hW, hEq, hKeptCnt, cornerOverlapBoxUvSpecs_fmap_no_coplanar op, hLoops, hDisj, hCoinc⟩

/-- Concrete L3 parallel-face disjointness witness between `x = 0` and `x = 2` faces of
`[0, 2]³`. -/
@[expose] public def concreteCube02L3Disj : L3DisjointCertItem :=
  mkL3DisjointX0X2
    (fun p => p.1 = 0 ∧ (0 : CReal) ≤ p.2.1 ∧ p.2.1 ≤ CReal.ofRat 2 ∧
              (0 : CReal) ≤ p.2.2 ∧ p.2.2 ≤ CReal.ofRat 2)
    (fun p => p.1 = CReal.ofRat 2 ∧ (0 : CReal) ≤ p.2.1 ∧ p.2.1 ≤ CReal.ofRat 2 ∧
              (0 : CReal) ≤ p.2.2 ∧ p.2.2 ≤ CReal.ofRat 2)
    (fun _ h => h.1) (fun _ h => h.1)

/-- **Concrete Zero-Hypothesis Intersecting Cubes + Real L3 Gröbner Certs**
(`[0, 2]³` vs `[1, 3] × [0, 2]²` across ALL 3 Boolean ops, with exact `slabOverlapKeptCount`
[`6` for `.inter`/`.diff`, `14` for `.union`] and non-empty `l3Disj`/`l3Coinc`)! -/
public theorem concrete_overlapping_cubes_l3_sound_set3 (op : BoolOp) :
    let bA : Box3Rat := ⟨0, 2, 0, 2, 0, 2⟩
    let bB : Box3Rat := ⟨1, 3, 0, 2, 0, 2⟩
    let outB := slabOverlapOutBox op 0 1 2 3 0 2 0 2
    let fmap := buildFaceMapEntries op slabOverlapBoxUvSpecs
    WatertightSheets (boxBRepRef outB) ∧
    SetEq3 (BoxSet3 outB) (RegOp op (BoxSet3 bA) (BoxSet3 bB)) ∧
    (fmap.filter fun e => e.kept == 1).length = slabOverlapKeptCount op ∧
    (∀ e ∈ fmap, e.uvLoopsOk = 1 ∧ e.noCrossOk = 1) ∧
    SetDisjoint3 concreteCube02L3Disj.S1 concreteCube02L3Disj.S2 ∧
    SetEq3 (ZeroLocusR3 planePolyZ0) (ZeroLocusR3 planePolyNegZ0) := by
  obtain ⟨hW, hEq, hKeptCnt, hLoops, hDisj, hCoinc⟩ :=
    brep_overlapping_slab_boxes_sound_set3 op
      (by decide : (0 : Rat) < 1) (by decide : (1 : Rat) < 2) (by decide : (2 : Rat) < 3)
      (by decide : (0 : Rat) < 2) (by decide : (0 : Rat) < 2)
      [concreteCube02L3Disj] [l3CoincidentZ0NegZ0]
  exact ⟨hW, hEq, hKeptCnt, hLoops,
    hDisj concreteCube02L3Disj (by simp),
    hCoinc l3CoincidentZ0NegZ0 (by simp)⟩

/-- **Concrete Zero-Hypothesis 3D Corner-Overlapping Cubes + Real L3 Gröbner Certs**
(`[0, 2]³` vs `[1, 3]³`, including non-convex 2-box union and 3-box notched-cube difference,
exact `cornerOverlapKeptCount` [`6`/`12`/`18`], and ZERO coplanar face tags)! -/
public theorem concrete_3d_corner_overlap_l3_sound_set3 (op : BoolOp) :
    let bA : Box3Rat := ⟨0, 2, 0, 2, 0, 2⟩
    let bB : Box3Rat := ⟨1, 3, 1, 3, 1, 3⟩
    let outBs := cornerOverlapOutBoxes op 0 1 2 3 0 1 2 3 0 1 2 3
    let fmap := buildFaceMapEntries op cornerOverlapBoxUvSpecs
    WatertightSheets (boxListBRepRef outBs) ∧
    SetEq3 (boxUnionSet3 outBs) (RegOp op (BoxSet3 bA) (BoxSet3 bB)) ∧
    (fmap.filter fun e => e.kept == 1).length = cornerOverlapKeptCount op ∧
    (∀ e ∈ fmap, e.inOther ≤ 1) ∧
    (∀ e ∈ fmap, e.uvLoopsOk = 1 ∧ e.noCrossOk = 1) ∧
    SetDisjoint3 concreteCube02L3Disj.S1 concreteCube02L3Disj.S2 ∧
    SetEq3 (ZeroLocusR3 planePolyZ0) (ZeroLocusR3 planePolyNegZ0) := by
  obtain ⟨hW, hEq, hKeptCnt, hNoCopl, hLoops, hDisj, hCoinc⟩ :=
    brep_overlapping_3d_corner_boxes_sound_set3 op
      (by decide : (0 : Rat) < 1) (by decide : (1 : Rat) < 2) (by decide : (2 : Rat) < 3)
      (by decide : (0 : Rat) < 1) (by decide : (1 : Rat) < 2) (by decide : (2 : Rat) < 3)
      (by decide : (0 : Rat) < 1) (by decide : (1 : Rat) < 2) (by decide : (2 : Rat) < 3)
      [concreteCube02L3Disj] [l3CoincidentZ0NegZ0]
  exact ⟨hW, hEq, hKeptCnt, hNoCopl, hLoops,
    hDisj concreteCube02L3Disj (by simp),
    hCoinc l3CoincidentZ0NegZ0 (by simp)⟩

/-! ## 3. Arch-Independent `NativeBRepSoundness` Boundary Bridges & UV-Hole / Curved Export -/

/-- **Arch-Independent `NativeBRepSoundness.hBvhModels` Discharge Bridge:**
for ANY decoded counts `(nA, nB)` and item list `items` (whether from SysV x86-64 or AAPCS64
`NativeInputs`), discharging `nodesA.length = nA ∧ nodesB.length = nB ∧ ∀ it ∈ items, ...`
directly from sound `BvhTree`s whose queried pairs have `IvBox3Keys.overlaps = false`! -/
public theorem native_hBvhModels_discharge_of_bvhTree
    {tA tB : BvhTree} (hLA : tA.LeafSound) (hLB : tB.LeafSound)
    {decCounts : Option (Nat × Nat)} {decItems : Option (List DisjointItemModel)}
    (hCntEq : ∀ nA nB, decCounts = some (nA, nB) → tA.size = nA ∧ tB.size = nB)
    (hItemsNoOv : ∀ items, decItems = some items →
      ∀ it ∈ items,
        ∃ (ha : it.nodeA < tA.flatten.length) (hb : it.nodeB < tB.flatten.length),
          IvBox3Keys.overlaps (tA.flatten[it.nodeA]'ha).bbox
            (tB.flatten[it.nodeB]'hb).bbox = false) :
    ∀ nA nB items,
      decCounts = some (nA, nB) →
      decItems = some items →
      tA.flatten.length = nA ∧ tB.flatten.length = nB ∧
      ∀ it ∈ items,
        ∃ (ha : it.nodeA < tA.flatten.length) (hb : it.nodeB < tB.flatten.length),
          SetDisjoint3 (tA.flatten[it.nodeA]'ha).pointSet (tB.flatten[it.nodeB]'hb).pointSet := by
  intro nA nB items hCnt hIt
  obtain ⟨hA, hB⟩ := hCntEq nA nB hCnt
  have hLenA : tA.flatten.length = nA := by
    rw [BvhTree.flatten, bvhTree_flattenAt_length]; exact hA
  have hLenB : tB.flatten.length = nB := by
    rw [BvhTree.flatten, bvhTree_flattenAt_length]; exact hB
  exact bvhModels_discharge_of_ivBox3 hLenA hLenB
    (bvhTree_flatten_boxSound hLA) (bvhTree_flatten_boxSound hLB)
    (hItemsNoOv items hIt)

/-- **Arch-Independent `NativeBRepSoundness.hCover` Discharge Bridge:**
discharges the exact `∀ samples, decSamples = some samples → RaySamplesCoverSolids ...` shape of
both `brep_x64_*_sound_set3` and `brep_arm64_*_sound_set3` whenever the decoded samples include
the box-grid off-boundary cell samples! -/
public theorem native_hCover_discharge_of_boxGrid
    {bA bB : Box3Rat} (hbA : boxStrictWf bA) (hbB : boxStrictWf bB) (boxesC : List Box3Rat)
    {decSamples : Option (List RaySampleModel)}
    (hSup : ∀ samples, decSamples = some samples →
      ∀ s ∈ boxGridRaySamples bA bB boxesC, s ∈ samples) :
    ∀ samples, decSamples = some samples →
      RaySamplesCoverSolids (BoxSet3 bA) (BoxSet3 bB) (boxUnionSet3 boxesC)
        (fun p => GeomBoundary (boxBRepRef bA) p ∨ GeomBoundary (boxBRepRef bB) p) samples := by
  intro samples hDec p hnp
  obtain ⟨s, hsm, hA, hB, hC⟩ := boxGridRaySamples_cover hbA hbB boxesC p hnp
  exact ⟨s, hSup samples hDec s hsm, hA, hB, hC⟩

/-- **Unified Planar Hole-Nesting + Quadric 2-Arc Export Discharge:**
combines CCW outer + CW strictly-nested inner hole `UvRect` orientation, shoelace area signs,
`PointInFace.polyClassify2D` containment, zero edge crossings (`noCrossOk`), `DcelTwinsValid`,
`FaceNestingValid`, and `ShellExport.exportLoopValid` (both planar `nSegs = 4 ≥ 3` AND curved
quadric `nSegs = 2 ≥ 2`) in one end-to-end certified bundle! -/
public theorem uv_hole_and_curved_export_complete_discharge
    {outer hole : UvRect} (ho : outer.Wf) (hh : hole.Wf) (hin : hole.StrictlyInside outer)
    (faceId : Nat) (quadricSurfKind : Nat) (hQuad : 2 ≤ quadricSurfKind) :
    0 < polySignedArea2 outer.ccwXs outer.ccwYs ∧
    polySignedArea2 hole.cwXs hole.cwYs < 0 ∧
    polyClassify2D hole.umin hole.vmin outer.ccwXs outer.ccwYs = 1 ∧
    (∀ eH ∈ hole.edges, ∀ eO ∈ outer.edges, segsStrictlyDisjoint eH eO) ∧
    DcelTwinsValid rectUvDcel 4 2 ∧
    FaceNestingValid (mkPlanarOuterLoop faceId 4 :: mkPlanarHoleLoops faceId 4 [4]) faceId 8 ∧
    (∀ (i : Nat) (hi : i < (mkPlanarOuterLoop faceId 4 :: mkPlanarHoleLoops faceId 4 [4]).length),
      exportLoopValid (exportLoopOfUvLoop 1
        ((mkPlanarOuterLoop faceId 4 :: mkPlanarHoleLoops faceId 4 [4])[i]'hi))) ∧
    FaceNestingValid [mkCurvedOuterLoop faceId 2] faceId 2 ∧
    exportLoopValid ⟨quadricSurfKind, 2, 1, 0⟩ := by
  have hNestPl : FaceNestingValid
      (mkPlanarOuterLoop faceId 4 :: mkPlanarHoleLoops faceId 4 [4]) faceId 8 :=
    faceNestingValid_planar_with_holes faceId 4 [4] (by decide)
      (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; decide)
      (by decide) (by decide)
  have hExpPl := exportLoopValid_of_faceNestingValid (surfKind := 1) hNestPl (by decide)
    fun l hl _ => by
      simp only [mkPlanarOuterLoop, mkPlanarHoleLoops, List.mem_cons, List.not_mem_nil,
        or_false] at hl
      rcases hl with rfl | rfl <;> (change (0#32 &&& uvLoopCurvedFlag) = 0#32; decide)
  exact ⟨(uvRect_ccw_signedArea2_pos ho).2,
    (uvRect_cw_signedArea2_neg hh).2,
    (uvRect_hole_verts_inside_outer hin hh).1,
    uvRect_hole_outer_noCross hh ho hin,
    rectUvDcel_valid,
    hNestPl,
    hExpPl,
    faceNestingValid_curved_two_arc faceId 2 (by decide) (by decide),
    exportLoopValid_curved_two_arc hQuad (by decide) (by decide)⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 boxFaceBvhTree_leafSound
#assert_std3 boxFaceBvhTree_rootEnc
#assert_std3 brep_disjoint_boxes_sound_set3
#assert_std3 brep_disjoint_ivBox3_bvh_sound_set3
#assert_std3 concrete_separated_cubes_sound_set3
#assert_std3 uvRectFull_wf
#assert_std3 uvRectLeft_wf
#assert_std3 uvRectRight_wf
#assert_std3 uvRectBotLeft_wf
#assert_std3 uvRectTopRight_wf
#assert_std3 uvRectBotRight_wf
#assert_std3 uvRectTopLeft_wf
#assert_std3 slabOverlapBoxUvSpecs_certOk
#assert_std3 cornerOverlapBoxUvSpecs_no_coplanar
#assert_std3 cornerOverlapBoxUvSpecs_fmap_no_coplanar
#assert_std3 cornerOverlapBoxUvSpecs_certOk
#assert_std3 brep_overlapping_slab_boxes_sound_set3
#assert_std3 brep_overlapping_3d_corner_boxes_sound_set3
#assert_std3 concrete_overlapping_cubes_l3_sound_set3
#assert_std3 concrete_3d_corner_overlap_l3_sound_set3
#assert_std3 native_hBvhModels_discharge_of_bvhTree
#assert_std3 native_hCover_discharge_of_boxGrid
#assert_std3 uv_hole_and_curved_export_complete_discharge

end LeanQbe.T.Examples.BRep.Proofs
