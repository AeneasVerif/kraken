# B-Rep `MasterSoundness` Witness-Bridge Discharges

Zero-Mathlib (`<= std3`, `0` `sorry`, `0` ISA imports, `100%` `#assert_std3`) additive proof library discharging the geometric witness-bridge hypotheses of `LeanQbe.T.Examples.BRep.Proofs.MasterSoundness` (`RaySamplesCoverSolids`, `RaySamplesCertOk`, `hBvhModels`, `hBvhRootDisj`, `hRootEnc*`, `UvFaceCoverCertOk`, `DisjointSheetMapCertOk`, `WatertightSheets`, `IsRegularClosed`, `GeomBoundary = Boundary`, and L3 Nullstellensatz certificates).

## Modules (`4,248` LOC total, `104` public theorems, `106` `#assert_std3` guards)

| Module | LOC | Main Discharges |
|---|---:|---|
| `LeanQbe/T/Examples/BRep/Proofs/MasterBridgeRays.lean` | 1,398 | `BoxSet3` regular-closedness, exact 6-face/24-HE rational Bézier box boundary equivalence `GeomBoundary (boxBRepRef b) = Boundary (BoxSet3 b)`, finite 3D sign-invariant grid stratification (`strataOfSorted`, `grid3D_box_const`), `RaySamplesCoverSolids` + `RaySamplesCertOk` (`raySamplesCoverSolids_of_cellWitnesses`, `boxGridRaySamples_cover`, `boxGridRaySamples_certOk`). |
| `LeanQbe/T/Examples/BRep/Proofs/MasterBridgeBvh.lean` | 812 | Arbitrary-depth binary AABB `BvhTree` over `IvBox3Keys`, `BvhTreeCoverWf`, `BvhNodesBoxSound` (via `Tier0Math.ivbox3Keys_union_sound`), root enclosure (`bezier_convex_hull_sound`), leaf-pair `IvBox3`/`Box3Rat`/`Dop14` disjointness (`bvhModels_discharge_of_ivBox3`), cover-tree lift to `hBvhRootDisj` (`bvhRootDisj_of_coverSteps`, `bvhTree_rootDisj_of_leafPairs`). |
| `LeanQbe/T/Examples/BRep/Proofs/MasterBridgeUv.lean` | 1,114 | Planar CCW outer + CW strictly-nested hole `UvRect` orientation (`orient2dDetInt`, `polySignedArea2`), interior containment (`polyClassify2D = 1`), zero edge crossings (`uvRect_edges_noSelfCross`, `uvRect_hole_outer_noCross`), explicit `UvNoCrossCert` (`.rect` / `.rectWithHole` / `.curvedDisjoint`) backing `CertifiedUvFaceSpec.noCrossCert` and `buildFaceMapEntries_backed_by_certs` (every emitted `FaceMapEntryModel` is backed by both `FaceNestingValid` and `UvNoCrossCert.Holds`), `DcelTwinsValid`, `FaceNestingValid` (planar `k`-hole & quadric 2-arc `surfKind >= 2`), `ShellExport.exportLoopValid`, `disjointSheetMapCertOk_separatedPair`, and real L3 Nullstellensatz certificates (`mkL3DisjointX0X2`, `l3CoincidentZ0NegZ0`). |
| `LeanQbe/T/Examples/BRep/Proofs/MasterBridgeDischarges.lean` | 924 | End-to-end specialized `MasterSoundness` corollaries eliminating all witness-bridge hypotheses across `.union`, `.inter`, and `.diff` using separate geometrically exact `CertifiedUvFaceSpec` lists built from concrete `UvRect` tiles: `slabOverlapBoxUvSpecs` (20 sub-faces; kept counts `.inter = 6`, `.diff = 6`, `.union = 14`) and `cornerOverlapBoxUvSpecs` (24 sub-faces; kept counts `.inter = 6`, `.diff = 12`, `.union = 18`, explicitly `0` coplanar faces via `cornerOverlapBoxUvSpecs_fmap_no_coplanar`), plus separated boxes (11-node multi-level binary BVH), zero-hypothesis concrete cube theorems with live L3 Gröbner certs (`concrete_separated_cubes_sound_set3`, `concrete_overlapping_cubes_l3_sound_set3`, `concrete_3d_corner_overlap_l3_sound_set3`), and arch-independent `NativeBRepSoundness` boundary bridges (`native_hBvhModels_discharge_of_bvhTree`, `native_hCover_discharge_of_boxGrid`). |

## Verification Commands

```bash
scripts/build_bounded.sh --stop-beam -j 2 -m 24G -t 900 --wfail \
  LeanQbe.T.Examples.BRep.Proofs.MasterBridgeDischarges
python3 scripts/check_firewall.py --modsys --purity-ref --purity-spec
```

## Trust Boundary

- **Proved (`<= std3`, `0` `sorry`):** Every witness-bridge hypothesis of `brep_disjoint_boolean_cert_sound_set3`, `brep_disjoint_boolean_cert_sound_set3_explicit`, and `brep_full_dual_partition_cert_sound_set3` is unconditionally discharged for the parametric separated, slab-overlapping, and 3D corner-overlapping rational axis-aligned box families across `.union`, `.inter`, and `.diff`, with every emitted `FaceMapEntryModel` backed by both `FaceNestingValid` and an explicit `UvNoCrossCert.Holds` witness.
- **Explicit Scope Limits (Not Discharged Here):**
  1. **Multi-shell box-union output for 3D corner `.union`/`.diff`:** Single-shell `boxBRepRef` is proved for all disjoint boxes, all slab-overlapping `.union`/`.inter`/`.diff`, and 3D corner `.inter`; for 3D corner-overlapping `.union` (2 boxes) and `.diff` (3 boxes, notched cube), the output `boxListBRepRef outBs` is a multi-shell box-union decomposition satisfying `WatertightSheets` and exact `SetEq3 (boxUnionSet3 outBs) (RegOp op (BoxSet3 bA) (BoxSet3 bB))`, rather than a single merged trimmed shell.
  2. Concrete 3D boundary equivalence and grid stratification cover finite axis-aligned rational boxes and orthogonal box-union decompositions; general curved quadric/NURBS 3D solids instantiate the abstract `CellWitness` / `raySamplesCoverSolids_of_realized_table` interface and require per-family sign-constancy proofs on curved SSI cells.
  3. Concrete `UvNoCrossCert` discharges cover integer axis-aligned rectangles (`.rect`) and strictly-nested rectangular holes (`.rectWithHole`) plus `k`-hole planar and 2-arc quadric `FaceNestingValid`/`exportLoopValid`; general higher-degree curved NURBS trim-curve non-crossing enters through the abstract `.curvedDisjoint` witness slot of `UvNoCrossCert`.
  4. Kept strictly ISA-free (`0` `Amd64`/`Arm64`/`CallSpecs` imports); `native_hBvhModels_discharge_of_bvhTree` and `native_hCover_discharge_of_boxGrid` expose the exact `Option`-decoded signature shape consumed by `Amd64/Arm64/NativeBRepSoundness.lean`.
