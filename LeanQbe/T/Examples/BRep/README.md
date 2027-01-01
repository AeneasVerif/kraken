# Verified Exact B-Rep CAD Kernel (`LeanQbe/T/Examples/BRep/`)

An exact, proof-carrying, performance-competitive B-Rep CAD kernel built in LeanQbe Extended C0
(`<= std3`, `0 sorry`, `0 admit`, `0 native_decide`, `0 bv_decide`, `0` Mathlib, `0/19` strict
firewall) with clean-room Apache-2.0 integration adapters for **SolveSpace**, **Dune 3D**, and
**FreeCAD**.

---

## 1. Trust Boundary: Verified LeanQbe Machine Code vs. Unverified C11 Driver

This directory strictly separates the **formally verified kernel** from the **unverified C11
geometric producer/driver**:

### A. Formally Verified LeanQbe Core (Zero `sorry`, `<= std3` `#assert_std3` on Every Public Theorem)
- **605 / 605 verified Extended C0 functions across 35 `BRep/Src` modules** (`Ref/`, `Src/`, `Spec/`, `Proofs/`: `78` core + `10` `NumFieldPrim` + `19` Superpowers certs + `11` `Dcel2DCert` + `23` `QqbarGeom` + `12` `Bsp3D` + `12` `QuadricSsiCert` + `17` `XformProd` + `17` `MinkowskiProd` + `21` `ProfileProd` + `17` `AnalyticTotal` + `24` `QuadricCsgProd` + `48` `VKernelPoly` + `51` `VKernelAlg` + `30` `VKernelCurvedSsi` + `26` `VKernelAnalyticBool` + `29` `VKernelCad3D` + `17` `VKernelHlr` + `24` `VKernelFillet` + `22` `PolyBoolTotal` + `33` `StepExport` + `33` `StepExportV3` + `31` `StepVerify`; **100% Tier-1 full functional `byteSem` across ALL `VKernel*` modules — ZERO Tier-2 specs left anywhere**; plus pure-math `CayleyArcSnapMath`, `SuperpowersSet3`, `CurvedBridge*`, `LiveUvBvhBridge`, `RaySamplesBridge`, `StepRelSpecMath`, and flagship `VKernelTotalSoundness`):
  1. `Tier0` (`18` fns, closed `brepTier0Unit`): IEEE-754 order-key bijection, `BrepIvBox3`, `14-DOP`,
     `BrepFb64` interval arithmetic + centered-form implicit disjointness, exact 128-bit `orient2d_i128`.
  2. `PoolTransfer` (`10` fns, `brepPoolTransferSegCert`): zero-leak cross-`BiPool` deep copy across
     `bi/br/arf/arb/acb/zpoly/qpoly/mpoly/qqbar` + $O(1)$ `brep_scr_reset`.
  3. `NumField` (`8` fns, `brepNumFieldSegCert`): exact $\mathbb{Q}(\alpha)$ arithmetic and sign.
  4. `CertCheck` (`3` fns, `brepCertCheckSegCert`): Cond 1 closed-2-manifold sheet topology
     ($V-E+F = 2-2g$, twin involution, per-edge degree-2 uniqueness) + L0/L1/L2 disjointness items.
  5. `CertCheckV2` (`5` fns, closed `brepCertCheckV2Unit`): regularized Boolean truth table, BVH
     cover-tree lift to `SetDisjoint3`, Cond 3 disjoint sheet bijection (with bounded-$\mathbb{R}^3$
     `any_outside != 0` supporting nested hollow shells), Cond 5 infinity-anchored ray parity,
     Cond 2/3 UV face cover.
  6. `PointInFace` (`3` fns, `brepPointInFaceSegCert`): exact 128-bit Dan Sunday UV winding
     (`|coord| < 2^60` guard), square-free ray-poly simplicity, exact `BigRat` moment-curve ray-plane hit.
  7. `QuadricSurf` (`4` fns, `brepQuadricSurfSegCert`): exact cross-zero 2-ULP Mode B fingerprint guard,
     stereographic `(1,1,2)` rational arc evaluation, rational plane eval, zero-sqrt rational torus pullback.
  8. `BivPoly` (`12` fns, `brepBivPolySegCert`): dynamic $\mathbb{Z}[s][t]$ bivariate polys, vertical
     content, Collins–Brown Subresultant PRS, certified BKS box-walls, exact Sylvester resultant.
  9. `UvArrange` (`8` fns, closed `brepUvArrangeUnit`): 4-ULP outward key clamp, full-`i64` 128-bit
     mul equality, arena-indirect DCEL twin/pole invariants, collinear `LINE` merge, CW hole probe,
     loop nesting, coplanar face merge `Set3` preservation.
  10. `ShellExport` (`3` fns, `brepShellExportSegCert`): SolveSpace `>= 2`-arc loop split rule,
      `triMeshWatertight_zero_naked_edges` (blocking degenerate tris, pancakes, 4-incident non-manifold
      edges, and $T \cup (-T)$ double-shells), exact 128-bit face-level Jacobian winding.
  11. `TopoName` (`4` fns, closed `brepTopoNameUnit`): total provenance order, collision-free
      sortedness, `toponame_bsearch_tnp_immune` (FreeCAD/SolveSpace/Dune 3D TNP immunity), and
      Boolean lineage parity.
  12. `NumFieldPrim` (`10` fns, additive closed `brepNumFieldPrimUnit`, `Src/NumFieldPrim.lean`,
      `Spec/NumFieldPrim.lean`, `Proofs/NumFieldPrim{Math,Wp,Unit}.lean`, `58` `#assert_std3`):
      arbitrary-degree `1 <= deg <= 16` squarefree primitive number fields $\mathbb{Q}[z]/(M(z))$
      with D5 dynamic-splitting exact inverse (`brep_nfp_d5_inv`) and exact sign (`brep_nfp_d5_sgn`)
      over verified FLINT `fmpq_poly`/`qqbar`/`arb`/`acb` (zero uncertified float filters; FrameCalc
      V2.8 `framecalc.check true`).
  13. `MinkowskiCert` (`5` pure-GPR fns, closed `brepMinkowskiCertUnit`): exact offset-plane
      distance, cylindrical edge-blend radial distance & $G^1$ tangency, spherical corner incidence &
      $G^1$ tangent-plane coincidence, whole-shell batch offset checker, and morphological AABB
      monotonicity (`DILATE`/`ERODE`/`OPEN_CLOSE`/`SHELL_CAVITY`), backed by **37** exact
      $\mathbb{Z}^3/\mathbb{Q}$ theorems (`MinkowskiCertMath.lean`).
  14. `ProfilesCert` (`9` pure-GPR fns, closed `brepProfilesCertUnit`): exact `EntityArc2D`
      equal-radius circle closure, `GroupLathe`/`GroupRevolve` half-plane bounds, cleared-denominator
      Householder `det = -1` reflection + 3-way right-handed signed-permutation restoration
      (`householder_det_neg`, `householder_restored_preserves_det`), and Dune 3D `R02` face-pair-swap
      & orientation-flip-invariant edge-level TNP lineage (`edge_lineage_tnp_immune`).
  15. `BezierCert` (`5` pure-GPR fns, closed `brepBezierCertUnit`): rational cubic/bicubic `(3,3)`
      Bézier Bernstein convex-hull AABB enclosure, exact recursive de Casteljau midpoint equivalence,
      rational $C^0/G^1$ cubic join collinearity, `R08` hourglass lathe $r = 0$ pinch-singularity
      classifier (rejecting collapsed 2-point on-axis segments), and `R03` discrete 4-flag fail-closed
      transcendental helix guard.
  16. `Dcel2DCert` (`11` pure-GPR fns, closed `brepDcel2DUnit`, `Ref/Dcel2D.lean`,
      `Src/Dcel2DCert.lean`, `Spec/Dcel2DCert.lean`, `Proofs/Dcel2D{Math,CoreWp,Wp}.lean`, `56`
      `#assert_std3` total including dual-arch `NativeBRepDcel2D`): exact algebraic 2D Line+Conic
      ($ax^2+bxy+cy^2+dx+ey+f=0$) arrangement & coplanar Boolean cap-merge certifier over `CReal`
      (`Qqbar` coordinates), proving line-line, line-conic ($\Delta \ge 0$, count $\le 2$), and
      full geometric conic-conic Bézout ($\le 4$ intersections via Sylvester resultant + vertical
      secant double-factoring), monotone subdivision soundness, CCW half-plane + cross + curvature
      strict total order, canonical-minimum sorted cycle partition (`dcelCycles_exact_partition`,
      including `HE_OUTER_CYCLE` / `CYC_HAS_CONIC` flag consistency and hole `enclosed_face`
      twin-face binding), 1P anti-repeat vertex-star bijection (`dcelCyclicOrder_star_injective`),
      bounded-face <-> CCW outer-cycle 1-to-1 bijection (`dcelFaceCycles_bounded_bijection`,
      closing phantom-face and unbounded-face orientation swaps), planar Euler–Poincaré
      conservation ($V-E+F = 1+C$) under subdivision/chord/bridge/coplanar-seam deletion,
      seam-splice topology preservation, and exact `Set2` coplanar cap-merge preservation
      (`dcelCoplanarMerge_preserves_set2`) with symmetric `MERGED_SEAM` boundary-flux cancellation
      and dropped-face alias rejection (closing `Cond4` coplanar cap naked half-edges).
  17. `QqbarGeom` (`23` fns, additive closed `349`-fn `brepQqbarGeomUnit`, `Src/QqbarGeom.lean`,
      `Spec/QqbarGeom.lean`, `Proofs/QqbarGeom{Math,Wp,OpsWp,PredWp,SectorWp,Unit}.lean`, FrameCalc
      V2.10 `framecalc.check true`, `<= std3`, `0 sorry`, `100%` `#assert_std3`): universal
      arbitrary-degree `Arb`-filtered `Qqbar` coordinate/vertex primitives (`brep_qqbar_vec{2,3}_eq`,
      `brep_qqbar_{dot2d,dot3d,det2,cross3d,vec3_sub}`), exact `orient2d` / `orient3d` / `cross2d_sgn`
      / `det3_sgn` over `CReal` with zero degree-16 cap and fail-closed OOM/budget handling, plus
      exact zero-`atan2` cyclic radial ordering (`brep_qqbar_radial_cmp`) and signed normal-curvature
      knife-edge sector tie-breaking (`brep_qqbar_sector_jet_cmp`, zero `0.01` probe nudges; strict
      total order and positive-scaling invariance proved in `QqbarGeomMath.lean`).
  18. `CayleyArcSnapMath` (`Proofs/CayleyArcSnapMath.lean`, **22** `#assert_std3` pure mathematical
      theorems, `0 sorry`, zero Mathlib): proves the exact pure-$\mathbb{Q}$ (`sf_d = 1`, `deg = 1`)
      circle incidence (`cayleyArcPt_on_circle`), pole-free half-plane equidistance
      (`cayleyArc_equidistant`), anchor-preserving arc-to-arc sewing
      (`cayleyArc_anchored_start_on_circle`), `Arc2DCertOk` compatibility (`mkCayleyArc2DCert_ok`,
      `cayley_arc_cert_exact_sound`), global 2-Lipschitz and combined `(cx, cy, R, t)` snap deviation
      bounds (`cayleyArcPt_snap_component_bound`), and strict CCW sweep-order preservation
      (`cayley_sweep_ccw_pos`) backing Cayley rational arc snapping in `brep_profiles_extrude.inc`.
  19. `SuperpowersSet3` (`Ref/SuperpowersSet3.lean`, `Proofs/SuperpowersSet3.lean`, **86**
      `#assert_std3` pure mathematical theorems, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `0` C0
      edits): pure-Lean $\mathbb{R}^3$ (`CReal³`) `Set3` semantics and mathematical bridges for
      Superpowers transforms, Minkowski rounding/shelling, and 2D HLR:
      - *Transforms, Mirror, & PolarArray:* orthogonal `Mat3Real` isometry algebra (`R^T R = I →
        R R^T = I ∧ det(R) = ±1`), preservation of `Interior`/`Closure`/`Boundary`/`IsRegularClosed`
        and commutation with `RegUnion`/`RegInter`/`RegDiff`, Householder `MirrorSet3` involution &
        `det = -1` orientation flip, cyclic closure & regularity of `PolarArraySet3`. Directly
        bridges `ProfilesCert.MirrorFrameCertOk` (`profiles_mirror_cert_sound_set3`, including
        signed-permutation matrix right-multiplication restoration `mat3NegV`/`mat3NegW`/`mat3SwapUV`);
        `profiles_transform_cert_sound_set3` and `profiles_polar_array_cert_sound_set3` are pure-math
        `Set3` theorems over `IsOrthogonal3`/`IsProperRotation3` + dense agreement (no separate C0
        transform/polar certifier in `ProfilesCert`).
      - *Minkowski Rounding & Shelling:* exact `MinkDilateSet3` / `MinkErodeSet3` / `ShellSet3`
        monotonicity, two-sided opening/closing sandwiches, duality, exact box erosion `SetEq3`
        (`minkBounds_erode_box_setEq3`), outward-offset + $G^1$ seam upper enclosure
        (`minkowski_round_cert_upper_set3`: $C \subseteq A \oplus B_r$, with sandwich corollary
        `minkowski_round_cert_sandwich_set3` when paired with producer lower enclosure $A \subseteq C$),
        and inscribed-box Euclidean shelling wall thickness (`minkowski_shell_cert_wall_thickness_set3`:
        $\forall p \in K,\; \forall q \notin \mathrm{Int}(A),\; \|p - q\|^2 \ge t^2$ when
        $\mathrm{Box}_A \subseteq A$ and $K \subseteq \mathrm{Box}_B$).
      - *Zero-OCCT Analytical 2D HLR:* exact visibility predicate `HlrVisible2D`, division-free
        Kay-Kajiya slab & pure `u64` order-key ray-box exclusion (`ivBox3_ray_disjoint`), `CReal`
        Dedekind-bisection ray-boundary connectivity (`ray_interior_hit_implies_boundary_hit`),
        pure-Lean BVH visibility bridge (`hlr_bvh_ray_disjoint_implies_visible` via `BvhRayPruned`),
        and direct/order-key-box occlusion soundness (`hlr_witness_hit_implies_occluded`,
        `hlr_ivbox_witness_implies_occluded`).
  20. `Bsp3D` (`12` pure-GPR fns = `10` exported public API + `2` internal helpers `graft_part_b`,
      `classify_poly_sided`, closed `brepBsp3DUnit`, `Ref/Bsp3D.lean`, `Src/Bsp3D.lean`,
      `Spec/Bsp3D.lean`, `Proofs/Bsp3D{Math,CoreWp,MergeWp,Wp}.lean`, FrameCalc V2.10
      `framecalc.check true`, `<= std3`, `0 sorry`, `100%` `#assert_std3` across all public decls
      including dual-arch `NativeBRepBsp3D`): provably total, linear-space $O(|A|+|B|)$ 3D
      polyhedral BSP/Nef Boolean producer core (`brep_bsp3d_{eval_plane,check_tree_wf,
      point_in_tree,complement,prune_inplace,boolean_merge,classify_poly,check_poly_wf,
      classify_poly_in_tree,filter_faces}` + internal `graft_part_b`, `classify_poly_sided`),
      proving exact `Set3` regularized Boolean homomorphisms (`bspComplement_toSet3`,
      `bspApplyOp_toSet3`, `bspPrune_toSet3`, `bspDiff_self_empty`), exact flat topological-DAG
      merge soundness (`bsp3dMerge_eval_exact`, `bsp3dMerge_toSet3_exact`), abstract 48-case
      Boolean 2-chain flux conservation & coplanar tie-breaking uniqueness
      (`bsp3d_boundary_flux_exact`, `bsp3d_coplanar_tiebreak_unique`,
      `bsp3d_internal_wall_flux_cancel`), and pure-math `CReal` Sutherland–Hodgman polygon
      splitting half-space & seam cancellation (`shSplitPoly_{neg,pos}_in_halfspace`,
      `shSplitPoly_seam_flux_cancel`).
  21. `CurvedBridge{Stereo,Cyl,CylSphere,Torus}` (`Proofs/CurvedBridge{Stereo,Cyl,CylSphere,Torus}.lean`,
      **131** `#assert_std3` pure-math witness-bridge declarations, `<= std3`, `0 sorry`, `0` C0 edits):
      discharges `RaySamplesCoverSolids`, `hBvhModels`, `uv_loops_ok` (including the 2-loop curved
      annulus `faceNestingValid_curved_annulus`), exact stereographic rational pullback,
      implicit-equation equivalence, and `WatertightSheets` for cylinders, coaxial nested
      cylinder/hollow-pipe (`hollowPipeBRepRef`: 10 faces, genus 1, $\chi = 0$), 8-octant polar
      spheres, and deg-4 genus-1 tori (with exact quartic gradient outward normal
      `torusQuarticOutNormal` and 16 canonical `4×4` torus grid vertices `torusVerts`).
  22. `QuadricSsiCert` (`12` pure-GPR fns, closed `brepQuadricSsiUnit`, `Ref/QuadricSsi.lean`,
      `Src/QuadricSsiCert.lean`, `Spec/QuadricSsiCert.lean`, `Proofs/QuadricSsi{Math,CoreWp,Wp}.lean`,
      FrameCalc V2.10 `framecalc.check true`, `<= std3`, `0 sorry`, **40** `#assert_std3` total
      including dual-arch `NativeBRepQuadricSsi`): verified pure-GPR 3D quadric/torus SSI
      curve-graph & 3-cell boundary extraction certifier (`brep_qssi_{sector_jet_lt,check_surfaces,
      check_verts,check_vert_deg,check_one_branch_sectors,check_branches,check_edge_sectors,
      check_branch_parity,check_cells,check_sector_face_parity,check_cells_boundary,check_all}`),
      proving exact `int64` curvature-jet cyclic sector strict total order
      (`qssiSectorJetLt_{irrefl,asymm,trans,total_or_same_jet}`, `qssiOneBranchSectors_pairwise_lt`),
      exact surface-parameter positivity across cylinder/sphere/cone/non-spindle torus
      (`qssi_surf_params_valid_real`), even boundary-branch & cyclic-cell transition parity
      (`qssi_branch_boundary_parity_even`, `qssi_cyclic_cell_parity_even`), internal-wall 2-chain
      flux cancellation & total flux conservation (`qssi_internal_wall_flux_cancel`,
      `qssi_total_2chain_flux_conservation`), and `Set3` 3-cell regularized Boolean extraction
      (`qssi_3cell_boolean_set3_exact`, `qssi_all_sound`).
  23. `XformProd` (`17` pure-GPR fns = `11` exported public API + `6` internal helpers, closed
      `brepXformProdUnit`, `Src/XformProd.lean`, `Spec/XformProd.lean`,
      `Proofs/XformProd{Math,CoreWp,Wp}.lean`, FrameCalc V2.10 `framecalc.check true`, `<= std3`,
      `0 sorry`, `100%` `#assert_std3` across all public decls including dual-arch
      `NativeBRepXformProd`): provably total, memory-safe exact rigid transform, `det = -1`
      Householder mirror (with automatic half-edge cycle reversal restoring outward winding),
      linear array, and Cayley/rational polar array B-Rep producer (`brep_xform_{check_ortho_mat,
      make_cayley_rot_z,make_cayley_quat,make_mirror_plane,compose_mat,apply_points,apply_planes,
      check_shell_watertight,produce_shell,produce_linear_array,produce_polar_array}`), proving
      exact `CReal³` orthogonality & distance preservation (`xform_check_ortho_sound`), Cayley
      `SO(3)` & Householder `O(3) \ SO(3)` involutivity (`xform_cayley_rot_z_ortho`,
      `xform_cayley_quat_ortho`, `xform_mirror_plane_ortho`), exact `CReal³` half-space
      homomorphism & `Set3` rigid/mirror/array soundness (`xform_apply_plane_halfspace_exact`,
      `xform_rigid_set3_exact`, `xform_mirror_set3_exact`, `xform_linear_array_set3_union`,
      `xform_polar_array_set3_union`), and by-construction closed 2-manifold half-edge
      watertightness preservation across rigid, mirrored (`det = -1`), linear-array, and
      polar-array outputs (`xform_produce_shell_preserves_watertight`,
      `xform_linear_array_preserves_watertight`, `xform_polar_array_preserves_watertight`), wired
      live into `runtime/brep_profiles_{xform,polar}.inc` via `runtime/brep_xform_prod_{proto.h,live.inc}`.
  24. `MinkowskiProd` (`17` pure-GPR fns / `14` exported public API + `3` internal helpers, closed
      `brepMinkowskiProdUnit`, `Ref/MinkowskiProd.lean`, `Src/MinkowskiProd.lean`,
      `Spec/MinkowskiProd.lean`, `Proofs/MinkowskiProd{Math,CoreWp,Wp}.lean`, FrameCalc V2.10
      `framecalc.check true` & `framecalc.foldPk true`, `<= std3`, `0 sorry`, **118** `#assert_std3`
      total including dual-arch `NativeBRepMinkowskiProd`): verified pure-GPR exact polyhedral
      `L∞`/`L1` Minkowski offset, edge/corner chamfer, and linear-space $O(k)$ hollow-shelling
      `Bsp3D` producer (`brep_minkp_{support_norm,offset_plane_linf,check_offset_planes,
      check_hspace_bounds,build_hspace_bsp,produce_erode_bsp,produce_dilate_box_bsp,
      produce_dilate_conv_bsp,make_edge_chamfer_plane,make_corner_chamfer_plane,
      produce_chamfer_bsp,produce_shell_bsp,check_pt_in_eroded,check_shell_cavity_sep}`), proving
      exact $\mathbb{R}^3$ (`CReal³`) `Set3` equalities for half-space chains
      (`minkp_hspace_bsp_toSet3`), exact convex `L∞`/`L1` Minkowski erosion
      (`minkp_erode_linf_set3_exact`, `minkp_erode_l1_set3_exact`) and Euclidean containment
      (`minkp_erode_linf_sub_euclidean`), exact rectilinear box dilation & convex outer dilation
      (`minkp_dilate_box_set3_exact`, `minkp_dilate_conv_outer_set3`), exact edge/corner chamfer
      clipping (`minkp_edge_chamfer_removes_edge`, `minkp_corner_chamfer_removes_corner`,
      `minkp_chamfer_set3_exact`), and exact polyhedral shelling `RegOp .diff` with `L∞`/Euclidean
      wall-thickness clearance (`minkp_shell_set3_exact`, `minkp_shell_wall_thickness_linf`,
      `minkp_shell_cavity_sep_sound`).
  25. `ProfileProd` (`21` pure-GPR fns = `14` exported public API + `7` internal helpers, closed
      `brepProfileProdUnit`, `Src/ProfileProd.lean`, `Proofs/ProfileProd{Math,CoreWp,ExtrudeWp,Wp}.lean`,
      FrameCalc V2.10 `framecalc.check true` & `framecalc.foldPk true`, `<= std3`, `0 sorry`,
      `100%` `#assert_std3` across all public decls including dual-arch `NativeBRepProfileProd`,
      `22/22` registered headlines verified `audit_axioms --strict-std3 bad=0`): provably total,
      memory-safe pure-GPR exact line+arc multi-loop 2D-to-3D extrude (with holes) and
      `360°`/partial Cayley-angle lathe/revolve producer (`brep_prof_{check_seg_2d,check_loop_2d,
      check_profile_2d,extrude_emit_loop,produce_extrude,check_revolve_params,revolve_station_xy,
      revolve_classify_seg,revolve_measure,revolve_emit_verts,revolve_emit_caps,revolve_emit_bands,
      produce_revolve,check_shell_watertight}`), proving exact half-edge watertightness
      (`prof_extrude_watertight`, `prof_revolve_watertight`, `prof_revolve_360_watertight`,
      `prof_revolve_partial_watertight`), genus-`g` Euler–Poincaré identities
      (`prof_extrude_euler_poincare`, `prof_revolve_euler_offaxis_360`,
      `prof_revolve_euler_offaxis_partial`), exact Cayley station circle identities
      (`profRevStationVert_radius_exact`), and `CReal³` `Set3` surface/solid denotations
      (`prof_extrude_set3_exact`, `prof_extrude_{line,arc}_side_exact`, `prof_revolve_caps_exact`,
      `prof_revolve_surfaces_exact`, `prof_revolve_set3_membership_iff`), wired live into
      `runtime/brep_profiles_{extrude,revolve}.inc` via `runtime/brep_profile_prod_{proto.h,live.inc}`
      and tested by `test/verified_profile_prod_e2e_test.c`.
  26. `AnalyticTotal` (`17` pure-GPR fns = `16` exported public API + `1` internal helper
      `check_cell_signs`, closed `brepAnalyticTotalUnit`, `Ref/AnalyticTotal.lean`,
      `Src/AnalyticTotal.lean`, `Spec/AnalyticTotal.lean`,
      `Proofs/AnalyticTotal{Math,CoreWp,Wp}.lean`, FrameCalc V2.10 `framecalc.check true` &
      `framecalc.foldPk true`, `<= std3`, `0 sorry`, `120/120` `#assert_std3` including dual-arch
      `NativeBRepAnalyticTotal`, `36/36` registered headlines verified `audit_axioms --strict-std3
      bad=0`): dual-arch verified higher-order (`jet_ord <= 8`) contact-jet ordering, exact 3D
      Collins CAD cylindrical cell-stack verification, Requicha `cl(int(RawOp op A B))`
      regularization eliminating zero-measure tangency/osculating artifacts, 2-chain flux-cancelling
      boundary extraction, `2k`-sheet non-manifold cellular pinch twin decomposition, triple/high-
      valence vertex-star link-sphere balance (`∂(∂C) = 0`), and 1-arg end-to-end Boolean pipeline
      orchestrator (`brep_atotal_{jet_valid,jet_lt,swap_sectors,sort_jet_sectors,check_one_stack,
      check_cad3d_wf,classify_open_cells_3d,propagate_closure_3d,regularize_bool_3d,
      extract_reg_boundary,sort_all_branches,decompose_branch_pinch,decompose_cellular_pinches,
      check_one_vertex_star,check_triple_vertex_star,run_boolean_pipeline}`), closing conditional
      geometric totality (`analyticTotal_conditional_totality_set3`) for analytic CAD solids bounded
      by planes, cylinders, cones, spheres, and tori (degree `<= 4`).
  27. `QuadricCsgProd` (`24` pure-GPR fns = `13` exported public C API symbols + `11` internal
      helpers, closed `brepQuadricCsgProdUnit`, `Ref/QuadricCsgProd.lean`, `Src/QuadricCsgProd.lean`,
      `Spec/QuadricCsgProd.lean`, `Proofs/QuadricCsgProd{Math,CoreWp,SsiWp,CellsWp,Wp}.lean`,
      FrameCalc V2.10 `framecalc.check true` & `framecalc.foldPk true`, `<= std3`, `0 sorry`,
      `100%` `#assert_std3` across all public decls including dual-arch `NativeBRepQuadricCsgProd`,
      `46/46` registered headlines verified `audit_axioms --strict-std3 bad=0`): verified exact
      zero-`sqrt` plane/cylinder/cone/sphere/non-spindle-torus implicit evaluation & outward
      polynomial gradients (`qcsg_eval_surf_sign_exact`, `qcsg_eval_surf_grad_exact`,
      `qcsg_point_in_analytic_solid_exact`), exact 15-pair analytic SSI classification
      (`qcsg_classify_ssi_empty_disjoint`, `qcsg_classify_ssi_conic_exact`), strict cyclic
      curvature-jet sector comparator & in-place sorter (`qcsgSectorJetCmp_iff`,
      `qcsg_sort_branch_sectors_sorted_perm`), 3-cell regularized Boolean truth-table producer &
      boundary face extractor with internal-wall cancellation (`qcsg_produce_bool_3cells_set3_exact`,
      `qcsg_produced_internal_walls_cancel`), `2k`-sheet non-manifold cellular pinch twin-pairing
      decomposer (`qcsg_produced_branch_parity_even`, `qcsg_cellular_pairing_watertight`), and
      by-construction `QssiAllOk` self-certification (`qcsg_produced_satisfies_qssiAllOk`,
      `qcsg_produce_total_of_wf`).
  28. `VKernelPoly` (`48` pure-GPR fns = `20` exports + `28` helpers, closed `brepVKernelPolyUnit`,
      FrameCalc V2.10, `<= std3`, `0 sorry`, `31/31` `audit_axioms --strict-std3 bad=0`): arena
      `VkPolyShell` validator, `ProfileProd`/`XformProd`/`StepExport` v2/`PolyBoolTotal` converters,
      exact Eberly multi-hole bridging & ear-clipping, Green-Gauss volume & non-convex BSP builder,
      and exact Cramer half-space materializer (zero-`brep_exact_core.c` / zero-OCCT polyhedral E2E).
  29. `VKernelAlg` (`51` pure-GPR fns = `24` exports + `27` internal, closed `brepVKernelAlgUnit`,
      `<= std3`, `0 sorry`, `100%` `#assert_std3`, `65/65` `audit_axioms --strict-std3 bad=0`):
      caller-arena-backed (`0` `malloc`/floats/externs/exits) exact algebraic runtime engine across
      4 layers: (1) base-`2^32` `VkBigInt` + certified `Arb`-style dyadic ball polynomial sign
      filter (`vkAlg_ball_eval_poly1_sound`), (2) `ℤ[x]` (`deg <= 32`) PRS GCD, square-free, Sturm
      counting, & `VkAlgReal` refine/cmp, (3) `ℤ[u][v]` (`deg_u, deg_v <= 12`) Bareiss+Newton
      `Res_v`/`Disc_v` & exact curve half-space / disjointness certification, and (4) exact
      cyclotomic `Q(cos 2π/n)` minimal polynomial & `(cos, sin)` brackets (`3 <= n <= 32`).
  30. `VKernelHlr` (`17` pure-GPR fns = `17` exports, closed `brepVKernelHlrUnit`,
      `Ref/VKernelHlr.lean`, `Src/VKernelHlr.lean`, `Spec/VKernelHlr.lean`,
      `Proofs/VKernelHlr{Math,CoreWp,VisWp,ProdWp,Wp}.lean`, FrameCalc V2.10 `<= std3`, `0 sorry`,
      `100%` `#assert_std3`, `37/37` `audit_axioms --strict-std3 bad=0`): exact 2D analytical HLR,
      silhouette, & occlusion producer (`vkHlr_camera_ortho_sound`, `vkHlr_{cyl,sphere}_silh_exact_grazing`,
      `vkHlr_cone_silh_disc_sound`, `vkHlr_ray_hits_tri_{front_sound,occludes_set3,front_complete}`,
      `vkHlr_visible_{no_front_occluder,implies_hlrVisible2D}`, `vkHlr_split_order_monotone`).
  31. `VKernelFillet` (`24` pure-GPR fns = `12` exports + `12` helpers, closed
      `brepVKernelFilletUnit`, `Ref/VKernelFillet.lean`, `Src/VKernelFillet.lean`,
      `Spec/VKernelFillet.lean`, `Proofs/VKernelFillet{Math,CoreWp,ShellWp,Wp}.lean`, FrameCalc
      V2.10 `<= std3`, `0 sorry`, `100%` `#assert_std3`, `43/43` `audit_axioms --strict-std3 bad=0`):
      exact analytic constant-radius rolling-ball fillet & spherical-corner producer (`deg <= 4`),
      proving plane-plane cylinder $G^1$ tangency, coaxial non-spindle plane-cylinder torus $G^1$
      tangency, trihedral 3-plane Cramer corner sphere + 3-pair sphere-to-cylinder $G^1$ seam
      continuity (`vkFillet_3plane_sphere_g1_tangent`), exact `CReal³` Minkowski dilation `SetEq3`
      (`vkFillet_rounded_box_set3_minkowski_exact`), capacity-guarded single-cycle no-slit
      watertightness & Euler $\chi = 2$ certification, and 3 canonical shells (`26F/96HE`, `7F/30HE`,
      `18F/72HE`).
  32. `VKernelCurvedSsi` (`30` pure-GPR fns = `8` exports + `22` internal, `brepVKernelCurvedSsiUnit`,
      `<= std3`, `0 sorry`, `44/44` `audit_axioms --strict-std3 bad=0`): exact rational `(1,1,2)`/`(1,1,2)^2`
      SSI UV projection across all `15` `{Plane,Cylinder,Cone,Sphere,Torus}` pairs, 2nd-order
      curve jets, monotone slab decomposition, & 2D algebraic DCEL producer with hole binding.
  33. `StepExportV3` (`33` pure-GPR fns = `15` exports + `18` internal, closed `brepStepExportV3Unit`,
      `Ref/StepExportV3.lean`, `Src/StepExportV3.lean`, `Spec/StepExportV3.lean`,
      `Proofs/StepExportV3{Math,CoreWp,Validate1Wp,Validate2Wp,Validate3Wp,Emit1Wp,Emit2Wp,Emit3Wp,Wp,Unit}.lean`,
      `<= std3`, `0 sorry`, `100%` `#assert_std3`, `33/33` `audit_axioms --strict-std3 bad=0`): dual-arch verified canonical AP214 Ed.3 / AP242
      STEP Exporter v3 supporting all 5 analytic surfaces (`PLANE`, `CYLINDER`, `SPHERE`, `CONE`,
      non-spindle `TORUS`), all 5 edge curves (`LINE`, `CIRCLE`, `ELLIPSE`, degree-1..3 `B_SPLINE_CURVE_WITH_KNOTS`,
      ASCII-sorted `RATIONAL_B_SPLINE_CURVE`), 2D `PCURVE` + `SURFACE_CURVE`, hollow cavities via
      `BREP_WITH_VOIDS` + AIC 514 `WR5` (`ORIENTED_CLOSED_SHELL('',*,#c,.F.)`), multi-solid `ABSR`,
      and upfront watertightness/geometry validation (`stepV3_complex_entities_sorted`,
      `stepV3_ids_unique_and_disjoint`, `stepV3_wr5_void_shells_valid`,
      `stepV3_validate_shell_watertight_sound`, `brep_stepv3_export_soundness`).
  34. `VKernelAnalyticBool` (`26` pure-GPR fns = `18` exports + `8` internal, **26 / 26 100% Tier-1
      full functional `byteSem`**, closed `brepVKernelAnalyticBoolUnit`,
      `Ref/VKernelAnalyticBool.lean`, `Src/VKernelAnalyticBool{Header,}.lean`,
      `Spec/VKernelAnalyticBool.lean`,
      `Proofs/VKernelAnalyticBool{Math,CoreWp,GradWp,ClassWp,JetWp,FastWp,PinchWp,CadAux,CadWp,StarWp,ShellWp,PackGeomWp,PackWp,Wp,Unit}.lean`,
      plus `Proofs/VKernelTotalSoundness.lean` & `Proofs/VKernelCallSpecs.lean`, `<= std3`,
      `0 sorry`, `100%` `#assert_std3`): dual-arch verified total 3D curved analytic
      Boolean engine over `{Plane, Cylinder, Cone, Sphere, Torus}` & `{UNION, INTER, DIFF}` with
      exact 128-bit zero-`sqrt` sign/gradient/CSG-DAG/ray-parity classification, Fast-Path vs Total
      Collins CAD Escalation (`jet_ord <= 8`, cusps, coincidents, triple-surface vertices),
      Requicha regularization, `2k`-sheet non-manifold pinch decomposition, vertex-star balance
      (`d(dC) = 0`), TNP-immune `TopoName` emission (with `DIFF`/`WR5` flip parity), watertight
      shell validation, exact heap-bridged `StepExportV3` packing (`vkab_packed_desc_implies_stepV3SceneLiveAt`),
      and compositional V2+V3+T2a+T2b+V4a+V4b end-to-end soundness (`vkernel_total_analytic_boolean_soundness`).
- **Whole-Module Composed `QbeUnit`s (`Proofs/{PureGprFullUnit,ExactRatUnit,FullUnit,NumFieldPrimUnit,QqbarGeomUnit,GroebnerSet3Bridge,MasterSoundness}.lean`):**
  - `brepPureGprFullUnit`: **43** pure-GPR functions (`0` externs, `0` exits, `0` malloc).
  - `brepExactRatUnit`: **47** arbitrary-precision functions (`40` `Std.BigNum` `BigInt`/`BigRat`/`QDelta`
    + `7` `BigRat` B-Rep geometry & pool-transfer functions; zero symbol overlap with `brepPureGprFullUnit`).
  - `brepNumFieldPrimUnit`: **336** functions (`326` `flintQqbarRootsMod` + `10` `brepNumFieldPrim_fns`,
    `0` externs, `0` exits, `Module.checkAcyclicTrie = true`, closed `brepNumFieldPrimMod_ok : ModuleOk`).
  - `brepQqbarGeomUnit`: **349** functions (`326` `flintQqbarRootsMod` + `23` `brepQqbarGeom_fns`,
    `0` externs, `0` exits, `Module.checkAcyclicTrie = true`, closed `brepQqbarGeomMod_ok : ModuleOk`).
  - `brepRurNfpUnit` (`Proofs/RurNfpUnit.lean`): **349** functions combining `326` `flintQqbarRootsMod`
    (`289` `flintQqbarMod` + `37` `fmpq_poly`/`qqbar_roots`) + `13` `brepRurCheck_fns` + `10`
    `brepNumFieldPrim_fns` (`0` externs, `0` exits, `Module.checkAcyclicTrie = true`, closed
    `brepRurNfpMod_ok : ModuleOk`, bridged via `brepRurNfpUnit_root_sound_rurCert` to `Flint.Proofs.RurCert`).
  - `brepSubsetAUnit`: **404** functions (`326` `flintQqbarRootsMod` + `78` B-Rep).
  - `brepFullUnit`: **580** functions (`491` `flintCalciumModule` + `11` `flintGroebner_fns` + `78` B-Rep).
  - `GroebnerSet3Bridge`: lifts `Flint.Proofs.GroebnerBRepBridge` L3 Nullstellensatz disjointness and
    surface coincidence directly into `BRep.Ref.Set3`.
  - `MasterSoundness`: composes Cond 1–5 + `Set3` `dense_agreement_uniqueness` + L3 Nullstellensatz +
    `triMeshWatertight_zero_naked_edges` + `toponame_bsearch_tnp_immune`.
- **Kernel-Verified Dual-Arch Machine Code (`Amd64` + `Arm64`, `Realization byteSem`, `<= std3`, `0 sorry`):**
  All **10** core/Query/Superpowers closed host-free images (`151` exported verified SysV x86-64 symbols,
  `204,228 B` total, `0` relocations) are emitted directly in one Lean session by
  `scripts/EmitBRepAsm.lean --target all` (plus `NativeBRepDcel2D`, `NativeCad2DCert`, and `NativeBRepBsp3D`
  via `scripts/EmitBRepCertsAsm.lean`, `NativeBRepQuadricSsi` via `scripts/EmitQuadricSsiAsm.lean`,
  `NativeBRepStepVerify` via `scripts/EmitStepVerifyAsm.lean`, and `NativeBRepMinkowskiProd` via
  `scripts/EmitMinkowskiProdAsm.lean`):
  - `NativeBRepPureGprFull` (**43** exported functions, `14,317 B` x64, SysV x86-64 + AAPCS64).
  - `NativeBRepExactRat` (**47** functions, **21** exported `BigInt`/`BigRat` + B-Rep symbols, `15,502 B` x64, SysV x86-64 + AAPCS64).
  - `NativeBRepStepExport` (**33** pure-GPR fns, **13** exported ISO 10303-21 AP214 Ed.3 / AP242 canonical STEP v2 emitter functions with `#1..#17` root context + `ABSR`/`SDR` + `CONICAL_SURFACE` `(radius, semi_angle)`, `12,992 B` x64 + `14,688 B` AAPCS64, `0` relocations, SysV x86-64 + AAPCS64).
  - `NativeBRepStepExportV3` (**33** pure-GPR fns / **15** exported AP214 Ed.3 / AP242 STEP v3 symbols supporting all 5 analytic surfaces, all 5 curve kinds + `PCURVE`/`SURFACE_CURVE`, `BREP_WITH_VOIDS` + AIC 514 `WR5` `.F.`, and multi-solid `ABSR`, `21,992 B` x64 + `22,836 B` AAPCS64, `0` relocations, emitted by `scripts/EmitStepExportV3Asm.lean`, `runtime/brep_step_export_v3_proto.h`, `test/verified_step_export_v3_e2e_test.c`: `39/39` PASS + `16/16` `NativeBRepStepVerify --strict` `err=0` + `16/16` FreeCAD 1.1.3 `BRepCheck=OK + BOPCheck=OK` at `MaxTol=1e-7`, `4/4` weak-link NULL).
  - `NativeBRepStepVerify` (**31** pure-GPR fns, **8** exported `.step`-on-disk AP214 Ed.3 / AP242 validator functions checking Part 21 envelope, entity IDs, ASCII alphabetical complex entities, zero dangling `#ref`s in `raw[body_st..body_en)`, AIC 514 `WR1–WR6` including `WR5` `.F.` void shells, AIC 511 `WR1–WR10`, `VERTEX_POINT :=:` loop closure, shared-`CLOSED_SHELL` memoization, and 2-manifold degree-2 pairing, backed by 5-layer relational spec `Ref/StepRelSpec.lean` + `Proofs/StepRelSpecMath.lean`, `20,230 B` x64 + `19,028 B` AAPCS64, `0` relocations, SysV x86-64 + AAPCS64, emitted by `scripts/EmitStepVerifyAsm.lean`).
  - `NativeConstraintsSolve` (`Query/{Amd64,Arm64}/`, **26** exported exact 2D solver & Sturm/bisection functions, `17,632 B` x64, SysV x86-64 + AAPCS64).
  - `NativeValidMap2DCert` (**3** exported pure-GPR `#validMap2D` cover-certificate checkers `bq_check_vm2d_{cell_bounds,fiber_partition,cover_all}`, `568 B` x64, SysV x86-64 + AAPCS64).
  - `NativeCad2DCert` (`Query/{Amd64,Arm64}/`, **22** exported pure-GPR 2D algebraic CAD & IA box-exclusion certifiers, `6,207 B` x64 + `4,784 B` AAPCS64, `0` relocations).
  - `NativeBRepMinkowskiCert` (**5** exported pure-GPR functions, `2,212 B` x64, SysV x86-64 + AAPCS64).
  - `NativeBRepMinkowskiProd` (**17** pure-GPR fns / **14** exported public API functions, `6,966 B` x64 + `4,728 B` AAPCS64, `0` relocations, emitted standalone by `scripts/EmitMinkowskiProdAsm.lean`).
  - `NativeBRepProfilesCert` (**9** exported pure-GPR functions, `1,929 B` x64, SysV x86-64 + AAPCS64).
  - `NativeBRepBezierCert` (**5** exported pure-GPR functions, `2,560 B` x64, SysV x86-64 + AAPCS64).
  - `NativeBRepDcel2D` (**11** exported pure-GPR functions, `3,605 B` x64 + `2,776 B` AAPCS64, SysV x86-64 + AAPCS64).
  - `NativeBRepBsp3D` (**10** exported pure-GPR public API symbols / **12** verified functions total, `4,936 B` x64 + `3,672 B` AAPCS64, `0` relocations).
  - `NativeBRepQuadricSsi` (**12** exported pure-GPR functions, `3,862 B` x64 + `2,768 B` AAPCS64, `0` relocations, emitted standalone by `scripts/EmitQuadricSsiAsm.lean`).
  - `NativeBRepXformProd` (**11** exported pure-GPR public API symbols / **17** verified functions total, `9,981 B` x64 + `6,296 B` AAPCS64, `0` relocations, emitted standalone by `scripts/EmitXformProdAsm.lean`, wired live into `brep_profiles_{xform,polar}.inc`).
  - `NativeBRepProfileProd` (**14** exported pure-GPR public API symbols / **21** verified functions total, `9,472 B` x64 + `6,084 B` AAPCS64, `0` relocations, `22/22` `audit_axioms --strict-std3 bad=0`, emitted standalone by `scripts/EmitProfileProdAsm.lean`, wired live into `brep_profiles_{extrude,revolve}.inc` via `brep_profile_prod_{proto.h,live.inc}`).
  - `NativeBRepAnalyticTotal` (**16** exported pure-GPR public API symbols / **17** verified functions total, `5,661 B` x64 + `4,288 B` AAPCS64, `0` relocations, `36/36` `audit_axioms --strict-std3 bad=0`, emitted standalone by `scripts/EmitAnalyticTotalAsm.lean`, wired live into `brep_exact_core.{h,c}` via `brep_analytic_total_{proto.h,live.inc}`).
  - `NativeBRepQuadricCsgProd` (**13** exported pure-GPR public API symbols / **24** verified functions total, `12,943 B` x64 + `8,776 B` AAPCS64, `0` relocations, `46/46` `audit_axioms --strict-std3 bad=0`, emitted standalone by `scripts/EmitQuadricCsgProdAsm.lean`, wired live into `brep_exact_core.{h,c}` via `brep_quadric_csg_prod_{proto.h,live.inc}`).
  - `NativeBRepVKernelPoly` (**20** exports / **48** fns, `30,567 B` x64 + `24,404 B` AAPCS64, `0` relocations, `31/31` `audit_axioms --strict-std3 bad=0`, `scripts/EmitVKernelPolyAsm.lean`, `runtime/brep_vkernel_poly_proto.h`).
  - `NativeBRepVKernelAlg` (**24** exported pure-GPR public API symbols / **51** verified functions total, `34,985 B` x64 + `27,400 B` AAPCS64, `0` relocations, `65/65` `audit_axioms --strict-std3 bad=0`, emitted standalone by `scripts/EmitVKernelAlgAsm.lean`, standalone zero-unverified-C11 E2E test `test/verified_vkernel_alg_e2e_test.c` linking `0` `brep_exact_core.c`, `870/870` PASS `-O3` & `ASan+UBSan+LSan`).
  - `NativeBRepVKernelHlr` (**17** exported pure-GPR symbols / **17** verified functions, `12,355 B` x64 + `8,368 B` AAPCS64, `0` relocations, `37/37` `audit_axioms --strict-std3 bad=0`, emitted standalone by `scripts/EmitVKernelHlrAsm.lean`, standalone zero-unverified-C11 E2E test `test/verified_vkernel_hlr_e2e_test.c` linking only `verified_brep_vkernel_hlr_x64.o`, `271/271` PASS `-O3` & `ASan+UBSan+LSan` + `17/17` weak-link NULL).
  - `NativeBRepVKernelFillet` (**12** exported pure-GPR symbols / **24** verified functions, `27,037 B` x64 + `17,976 B` AAPCS64, `0` relocations, `43/43` `audit_axioms --strict-std3 bad=0`, emitted standalone by `scripts/EmitVKernelFilletAsm.lean`, standalone zero-`brep_minkowski.c` E2E test `test/verified_vkernel_fillet_e2e_test.c`, `127/127` PASS `-O3` & `ASan+UBSan+LSan` + `3/3` FreeCAD STEP `RelErr <= 4.09e-16`).
  - `NativeBRepVKernelCurvedSsi` (**8** exports / **30** fns, `21,837 B` x64 + `16,924 B` AAPCS64, `0` relocations, `44/44` `audit_axioms --strict-std3 bad=0`, `scripts/EmitVKernelCurvedSsiAsm.lean`, `test/verified_vkernel_curved_ssi_e2e_test.c` zero-`brep_exact_core.c` + `NativeBRepDcel2D` cross-check, `650/650` PASS `-O3` & `ASan+UBSan+LSan`).
  - `NativeBRepVKernelAnalyticBool` (**18** exports / **26** fns, `17,403 B` x64 + `13,016 B` AAPCS64, `0` relocations, `60/60` `audit_axioms --strict-std3 bad=0` + `13/13` `VKernelCallSpecs` = `73/73`, `scripts/EmitVKernelAnalyticBoolAsm.lean`, `runtime/brep_vkernel_analytic_bool_proto.h`, `test/verified_vkernel_analytic_bool_e2e_test.c` zero-`brep_exact_core.c` linking only 7 verified x64 `.o` images: `48/48` PASS `-O3` & `ASan+UBSan+LSan` + `7/7` `NativeBRepStepVerify --strict` `err=0` + `7/7` FreeCAD 1.1.3 `BRepCheck=OK + BOPCheck=OK` + `9/9` weak-link NULL).
  - `NativeBRepVKernelCad3D` (**16** exports / **29** pure-GPR fns, `21,938 B` x64 + dual-arch AAPCS64, `0` relocations, **100% Tier-1 `29/29`** full functional `byteSem`, `<= std3`, `0 sorry`, `scripts/EmitVKernelCad3DAsm.lean`, `runtime/brep_vkernel_cad3d_proto.h`, `test/verified_vkernel_cad3d_e2e_test.c`: `65/65` PASS `-O3` incl. live `mprotect(PROT_NONE)` guard-page OOB probes + `16/16` weak-link NULL): constructive 3D Collins CAD pipeline (`build_and_regularize`: Stage 1 z-projection/128-bit exact sort-dedup -> Stage 2 2D base complex -> Stage 3 cylindrical stack lifting -> Stage 4 Requicha `cl(int(RawOp))` regularization, `2k`-sheet pinch twins, & `d >= 3` vertex stars) + Gap-4a verified host-glue replacements (`check_convex_containment`, `promote_poly_to_pbt`, `check_2d_loop_simple`).
  - `NativeBRepRurNfp` (**349** functions, **23** exported symbols: `13` `brep_rur_*`/`brep_nf_prim_sgn` + `10` `brep_nfp_*`, `124,822 B` x64, SysV x86-64 + AAPCS64 via Prefix-Reuse Strategy-A+ reusing `NativeFlintQqbar`'s `82` verified prefix shards + `22` tail shards per arch).
  - `NativeSlvs1Krawczyk` (`NumOpt/{Amd64,Arm64}/`, **3** exported verified algebraic Krawczyk root-uniqueness certifiers, `11,694 B` x64, SysV x86-64 + AAPCS64).
  - `NativeSlvs2Krawczyk` (`NumOpt/{Amd64,Arm64}/`, **56** pure-GPR fns, **6** exported verified transcendental `SLVS2` Krawczyk certifiers covering all 13 opcodes `CONST..SQUARE + SIN/COS/ASIN/ACOS`, `16,343 B` x64 + `13,724 B` AAPCS64, `0` relocations, emitted by `scripts/EmitSlvs2Asm.lean`, hooked live into `System::Solve()` of both **SolveSpace** and **Zero-OCCT Dune 3D** via clean-room `adapters/solvespace/slvs2_solve_cert.{hpp,cpp}`).
  - `NativeBRepSoundness` (**28** SysV x86-64 + **28** AAPCS64 = **56** lifted `CodeImage.Spec byteSem`,
    closed host-free `stepB`/`ByteSteps` pointer-graph lifts, end-to-end `Set3` / watertightness / TNP-immunity
    theorems, and concrete `rc = 1#64` non-vacuity machine-code execution witnesses).
  - `NativeBRepVKernelSoundness` (**10** SysV x86-64 + **10** AAPCS64 = **20** closed host-free
    `CodeImage.Spec byteSem` & `ByteSteps` machine-code soundness theorems over `NativeBRepVKernelPoly`,
    `NativeBRepVKernelAnalyticBool`, and `NativeBRepStepExportV3`, including `vkStepV3_{x64,arm64}_export_sound_and_complete`,
    `vkAb_{x64,arm64}_classify_csg_sound_set3`, shared-witness two-binary `vkAb_{x64,arm64}_pack_then_stepv3_sound`,
    `vkPoly_{x64,arm64}_shell_wf_and_vol6_sound`, and concrete `rc = 1#64` `ByteSteps` execution witnesses).
    *Scope & Trust-Boundary note:* Detailed per-module scope, numeric bounds, and producer
    trust-boundary notes for Phases 1–6 modules (`NativeBRepSoundness`, `NativeBRepBezierCert`,
    `NativeBRepDcel2D`, `NativeBRepRurNfp`, `SuperpowersSet3`, `NativeBRepBsp3D`,
    `CurvedBridge*`, `NativeBRepQuadricSsi`, `StepRelSpec`/`NativeBRepStep{Export,Verify}`,
    `NativeBRepXformProd`, and `NativeBRepProfileProd`) live in [`HISTORY.md`](HISTORY.md#1-phases-16-module-scope--trust-boundary-notes).

### B. Unverified C11 Geometric Producer & Driver (`runtime/brep_exact_core.{h,c}`, `runtime/brep_profiles.{h,c}`, `runtime/brep_minkowski.{h,c}`, `runtime/brep_hlr.{h,c}`, `runtime/brep_freeform.{h,c}`)
- Legacy unverified clean-room C11 producers (`runtime/brep_exact_core.{h,c}`,
  `runtime/brep_profiles.{h,c}`, `runtime/brep_minkowski.{h,c}`, `runtime/brep_hlr.{h,c}`,
  `runtime/brep_freeform.{h,c}`) and Phases 1–6 / Tracks G2, G6, P6-3, P6-4, T1, T2a, T2b
  live x86-64 bridge summaries are archived verbatim in
  [`HISTORY.md`](HISTORY.md#2-unverified-c11-legacy-producers--phases-16--tracks-g2-g6-t1-t2a-t2b-bridges);
  all outputs pass live verified x86-64 certification when linked with `-DBREP_LINK_VERIFIED_X64`.
- **Stage V1a — Canonical Arena-Backed Polyhedral VKernel & Glue (`NativeBRepVKernelPoly`)**:
  `48` pure-GPR fns (`20` exports, `30,567 B` x64 + `24,404 B` AAPCS64, `0` relocations, `31/31` `audit_axioms --strict-std3 bad=0`, `scripts/EmitVKernelPolyAsm.lean`, `runtime/brep_vkernel_poly_proto.h`). Tested in `test/verified_vkernel_poly_e2e_test.c` linked exclusively against `8` verified x64 `.o` images (**ZERO `brep_exact_core.c`, ZERO unverified `.inc`, ZERO OCCT**): `323/323` `-O3 -Werror`, `300/300` `ASan+UBSan+LSan`, and **`11/11`** AP214/AP242 FreeCAD 1.1.3 STEP solids (`BRepCheck=OK + BOPCheck=OK`, `MaxTol=1e-7`, `RelErr <= 2.50e-13`).
  - *Scope & Trust-Boundary note:* Formally verifies all `48` pure-GPR C0 kernels within exact bounded integer ranges (`|coord|<=2^18`, `|hom|<=2^30`, `|hspace_n|<=2^16`, `|hspace_d|<=2^32`, `<=64` half-spaces/ear-loops, `<=4096` ear pts, `<=2`-limb `PolyBoolTotal` decode; `brep_vk_check_shell_wf` enforces closed 2-manifold topology, exact count sums, and single-cycle loops; direct callers of the `5` low-level primitives in `runtime/brep_vkernel_poly_proto.h` uphold documented preconditions). Proves exact `CReal³` `SetEq3` (`HspaceClosedSet3`) for convex shells with Slater interior and `6*Vol>0`, `Bsp3DFlatWf`, `evalInf=0`, `FacesPlanar`, and `sn=1, sp=0` face-side agreement for general non-convex shells. In `test/verified_vkernel_poly_e2e_test.c`, only the small C11 test helper `promote_shell_and_bsp_to_pbt` marshals `VkPolyShell`+`Bsp3D` buffers into `BrepPbtArena` between verified calls.
- **Stage V1b — Strict Verified-Only Dune 3D (`-DBREP_STRICT_VERIFIED_ONLY`)**:
  First desktop CAD binary (`adapters/dune3d/build_dune3d.sh --strict-verified-only`, `dune3d` + `dune3d_strict_verified_doc_test`) linked exclusively against `10` verified SysV x64 `.o` images (`NativeBRep{ProfileProd,XformProd,MinkowskiProd,Bsp3D,PolyBoolTotal,Dcel2D,VKernelPoly,StepExport,StepVerify}` + `NativeSlvs2Krawczyk`) through a thin host adapter (`vkernel_strict_host.hpp`, `solid_model_vkernel_strict.{hpp,cpp}`): **ZERO OpenCASCADE** (`OCCT_LIBS=0`) and **ZERO unverified C11 B-Rep producer files compiled/linked** (`UNVERIFIED_BREP_SYMS=0`, `122` verified symbols = `116` `leanqbe_brep_*` + `6` `leanqbe_slvs2_*`, enforced by `scripts/check_strict_verified_only.sh` with blanket `^brep_`/`^c11_`/`SolidModelVerified`/static-OCCT bans). Verified `37/37` standalone (`make strict_test`, `-O3` & `ASan+UBSan+LSan`, `6/6` FreeCAD STEP), `42/42` real `.d3ddoc` E2E (`LC_ALL=C` + `8/8` OSS corpus `.d3ddoc`, `41/41` `de_DE.utf8`, `8,470` live x64 calls), and `14/14` Dune 3D FreeCAD 1.1.3 strict STEP (`BRepCheck=OK + BOPCheck=OK`, `MaxTol=1e-7`, `RelErr <= 5.55e-16`); unsupported curved/freeform features (`GroupFillet`/`Pipe`/`Loft`/curved extrude/HLR/STEP import) fail closed cleanly with explicit Stage V1b diagnostics.
  - *Scope & Trust-Boundary note:* Only the `10` linked Lean-verified SysV x86-64 `.o` images (`122` exported symbols) are inside the formal soundness claim. The unverified C++20 host adapter (`vkernel_strict_host.hpp`, `solid_model_vkernel_strict.{hpp,cpp}`) performs: (a) `double`-to-integer grid quantization (`choose_scale_den` / `checked_round_i64`), 2D sketch loop Even-Odd nesting (`pt_in_poly2d`) and canonical-cycle `validate_loop_dcel2d` packaging, flat revolve-band/cap plane synthesis & signed-area outward orientation (`compute_exact_face_plane`), `VkPolyShell`/`Bsp3D -> BrepPbtArena` marshaling, multi-shell Boolean component orchestration (exact rational AABB disjointness, `merge_disjoint_shells`, and `extract_shell_component`), and multi-body STEP `#ID` renumbering (whose merged output is re-verified fail-closed by `NativeBRepStepVerify --strict`); (b) `GroupLathe`/`GroupRevolve` outputs 4-quadrant planar-faceted polyhedra in Stage V1b (smooth curved quadric revolve/Booleans are Stages V3–V4); (c) `GroupChamfer` covers single convex polyhedra whose chamfered incident faces have exact integer/Pythagorean Euclidean norms (non-convex solids and irrational face normals fail closed; non-convex local ops are Stage V5b).
- **Stage V2 — Unified Arena-Backed Verified Exact Algebraic Runtime Engine (`NativeBRepVKernelAlg`)**:
  - *Verified Dual-Arch Kernel (`{Ref,Src,Spec,Proofs}/VKernelAlg*`, `{Amd64,Arm64}/NativeBRepVKernelAlg`, `scripts/EmitVKernelAlgAsm.lean`):*
    `51` pure-GPR C0 fns (`24` exports + `27` internal, `0` floats/externs/malloc/exits/rodata, `<= std3`, `0 sorry`, `0` relocations; `65/65` `audit_axioms --strict-std3 bad=0` + `100%` `#assert_std3` incl. both `*Real`). Covers base-`2^32` `VkBigInt`, dyadic ball filter (`ball_eval_poly1`), `ℤ[x]` Sturm/`VkAlgReal`, `ℤ[u][v]` Bareiss+Newton `Res_v`/`Disc_v`, curve half-space & disjointness certs (with original `lc_v`/`u`-content and `Disc_v(fsf)` checks), and exact cyclotomic `Q(cos 2π/n)` frames (`3 <= n <= 32`).
  - *Standalone Verified Silicon E2E (`runtime/brep_vkernel_alg_proto.h`, `test/verified_vkernel_alg_e2e_test.c`, `test/run_tests.sh` `2m`):*
    LP64 `_Static_assert`-locked ABI (`12` structs, `24` exports), linking **zero** `brep_exact_core.c`, `870/870` PASS live on x86-64 silicon under `-O3 -Wall -Wextra -Werror` and `ASan+UBSan+LSan` (`detect_leaks=1`), covering `> 2^128` multi-limb ops, dyadic ball filtering, Wilkinson/Mignotte Sturm counts, reducible `VkAlgReal` comparisons, all `4` Track `G6`/Audit `R182` exploit curves, vertical `u`-content & forbidden oval/cubic-fold/spanning+oval regressions, endpoint poles, interior tangency, shared curves, and exact cyclotomic `Q(cos 2π/n)` frames with conjugate exclusion (`n = 3..32`).
  - *Scope & Trust-Boundary note (**100% Tier-1 `51 / 51`** after Wave G1–G2 upgrade, ZERO Tier-2 specs):*
    All `51` functions (`24` exported + `27` internal) prove **full Tier-1 functional `byteSem` contracts** (`ModuleOk -> Realization byteSem`) matching `Ref/VKernelAlg.lean` word-for-word — including PRS/Sturm/`VkAlgReal` root isolation & refinement, `ℤ[u][v]` Bareiss+Newton `Res_v`/`Disc_v`, curve half-space & disjointness certificates, and exact cyclotomic `Q(cos 2π/n)` frames (`3 <= n <= 32`) — with `CReal` mathematical soundness proved in `VKernelAlgMath{Base,}.lean`.
    Caller preconditions: Layer 1 `bi_*` entrypoints require valid non-NULL caller pointers (enforced by separation-logic ownership; higher-layer entrypoints check NULL fail-closed returning `BREP_ERR_DEGENERATE = 3`); output buffers must not alias inputs and scratch capacities must satisfy `BREP_VKALG_SCR_*_MIN`.
- **Stage V5a — Verified Exact 2D Analytical HLR, Silhouette, & Occlusion Producer (`NativeBRepVKernelHlr`)**:
  `17` pure-GPR fns (`17` exports, `12,355 B` x64 + `8,368 B` AAPCS64, `0` relocations, `37/37` `audit_axioms --strict-std3 bad=0`, `scripts/EmitVKernelHlrAsm.lean`, `runtime/brep_vkernel_hlr_proto.h`, `test/run_tests.sh` `2n`). Tested in `test/verified_vkernel_hlr_e2e_test.c` linked exclusively against `verified_brep_vkernel_hlr_x64.o` (**ZERO `brep_hlr.c`, ZERO `brep_exact_core.c`, ZERO OCCT, ZERO floats**): `271/271` PASS under `-O3 -Werror` and `ASan+UBSan+LSan` + `17/17` weak-link NULL (isometric `s=7`/`s=3` cubes, `+Z` ortho cube with 6 coplanar diagonals emitting `0` diagonals, exact `t=1/2` and `t=1/4,9/16,3/4` stacked splits, 100%-occluded cube, cyl/sphere/cone silhouettes, and `2^40` overflow/capacity fail-closed probes).
  - *Scope & Trust-Boundary note:*
    (a) **Exact integer bounds**: all verified kernels enforce `|coord, normal, cam| <= 2^18`, `1 <= s <= 2^18`, cone `<= 2^13`, split `q <= 2^61`, ray `q <= 2^62`, and counts `<= 0x03FFFFFF` fail-closed (`BREP_VKHLR_ERR_CERT_FAIL = 6` / `BREP_VKHLR_ERR_CAPACITY = 5`).
    (b) **Polyhedral pipeline vs standalone quadrics**: `brep_vkhlr_run_hlr` runs the end-to-end polyhedral projection/split/occlusion pipeline, while analytic quadric silhouette generators (`emit_{cyl,sphere,cone}_silh`) are verified standalone entrypoints (cylinder & sphere prove carrier-surface + exact grazing `grad F(p) . d = 0`; cone proves exact Lagrange discriminant classification `{0, 1, 2}`).
    (c) **Topological & occlusion hypotheses**: `vkHlr_ray_hits_tri_occludes_set3` and `vkHlr_visible_implies_hlrVisible2D` bridge exact closed-triangle ray hits into `SuperpowersSet3` assuming non-penetrating B-Rep topology (so sub-segment interiors between projected edge crossings have constant visibility) and the caller's solid-containment hypothesis `hSolidBehind` relating the front-facing triangle union to the underlying `Set3` solid.
    (d) **Per-segment soundness vs split completeness**: `brepVkHlrRunHlrSpec` certifies per-emitted-segment visibility/occluder soundness (discharging `HlrVisible2D` / `hHit` at every sub-segment's exact interior witness), paired with `brepVkHlrSplitEdgeByOccludersSpec`'s unit-interval `[0, 1]` and all-crossing completeness (`VkHlrSplitsCoverUnit`, `VkHlrSplitsCoverCrossings`).
    (e) **Direct C caller preconditions**: all struct/array pointers must be valid non-NULL non-aliasing pointers sized to their count/capacity arguments, and `leanqbe_brep_vkhlr_sign_lin2` requires `x > INT64_MIN && y > INT64_MIN` (documented in `runtime/brep_vkernel_hlr_proto.h`).
- **Stage V5b — Verified Exact Analytic Rolling-Ball Fillet & Spherical-Corner Producer (`NativeBRepVKernelFillet`)**:
  `24` pure-GPR fns (`12` exports, `27,037 B` x64 + `17,976 B` AAPCS64, `0` relocations, `43/43` `audit_axioms --strict-std3 bad=0`, `scripts/EmitVKernelFilletAsm.lean`, `runtime/brep_vkernel_fillet_proto.h`, `test/run_tests.sh` `2p`). Standalone zero-`brep_minkowski.c` replacement tested in `test/verified_vkernel_fillet_e2e_test.c` linked exclusively against `verified_brep_vkernel_fillet_x64.o` + `verified_brep_step_verify_x64.o` (**ZERO `brep_minkowski.c`, ZERO `brep_exact_core.c`, ZERO OCCT, ZERO floats**): `127/127` PASS under `-O3 -Werror` and `ASan+UBSan+LSan` (`detect_leaks=1`), plus **`3 / 3`** FreeCAD 1.1.3 AP214 STEP solids (`26`-face rounded box, `7`-face single-edge fillet, `18`-face 4-top-edge + 4-corner-sphere fillet; `BRepCheck=OK + BOPCheck=OK`, `MaxTol=1e-7`, `RelErr <= 4.09e-16`).
  - *Scope & Trust-Boundary note:*
    (a) **Exact bounded integer domains**: planes (`|n| <= 128`, `1 <= norm_s <= 128`, `||n||² = norm_s²`, `|d| <= 2^24`), boxes (`|coord| <= 2^16`, `1 <= r <= 2^16`, `2r < min_dim` when `mode != 0`), and SDF probes (`|px,py,pz| <= 2^17`) are enforced fail-closed with zero `i64` UB (`vkFillet_*_in_i64`).
    (b) **Analytic scope & standalone status**: certifies exact plane-plane cylinder, coaxial non-spindle plane-cylinder torus, trihedral 3-plane Cramer corner sphere (with 3-pair sphere-to-cylinder $G^1$ seam continuity), exact `CReal³` rounded-box Minkowski dilation `SetEq3`, and the 3 canonical box fillet/rounding shells; general non-box/variable-radius blends remain out of scope and legacy `runtime/brep_minkowski_round.inc` stays untouched for legacy C11 callers.
    (c) **Capacity-guarded topology & caller preconditions**: `brep_vkfillet_check_shell_watertight` guards all 4 buffer capacities (`BREP_ERR_CAPACITY = 5`) before reading arrays and enforces closed genus-0 Euler $\chi = 2$, no slit edges (`hes[tw].face != fc`), single primitive cycles (`n_hes >= 3`), and `sum_f n_hes = n_hes`; direct C callers must supply valid non-NULL non-aliasing buffers meeting documented minimum capacities (`24/26/26/96`, `10/7/7/30`, `20/18/18/72`) and `mode` rules in `runtime/brep_vkernel_fillet_proto.h`.
- **Stage V5c — Strict Verified-Only Dune 3D HLR, Analytic Fillet, Cyclotomic Polar, & Certified Freeform Plugin**:
  Upgrades `-DBREP_STRICT_VERIFIED_ONLY` Dune 3D (`build_dune3d.sh --strict-verified-only`, `vkernel_strict_v5c_host.hpp`, `solid_model_vkernel_strict.{hpp,cpp}`) to `13` verified SysV x64 `.o` images (**`175` syms** = `169` `leanqbe_brep_*` + `6` `leanqbe_slvs2_*`, `OCCT_LIBS=0`, `UNVERIFIED_BREP_SYMS=0`, `check_strict_verified_only.sh --expect-v5c`): live `NativeBRepVKernelHlr` (`export_projections` SVG/DXF incl. true CAD isometric, zero `brep_hlr.c`), `NativeBRepVKernelFillet` (`GroupFillet` 1-edge, 8-edge face-ring+4-sides, & 12-edge inward all-edge box fillet with `2r < min_dim` core inset + AP214/AP242 STEP, zero `brep_minkowski.c`), and `NativeBRepVKernelAlg` (`GroupPolarArray` `Q(cos 2π/n)`, `3 <= n <= 32`, XY/YZ/ZX); isolates optional NURBS into `libbrep_freeform_certified.a` (`runtime/Makefile`, `runtime/brep_freeform_certified_plugin.h`, compile-time & binary-audit firewall). Verified `55/55` standalone (`strict_test` `-O3` & `ASan+UBSan+LSan`, `64/64` `--step-dir`, `10/10` FreeCAD STEP), `64/64` strict Dune 3D E2E (`LC_ALL=C` & `de_DE.utf8`, `9,014` x64 calls), `21/21` FreeCAD 1.1.3 STEP (`BRepCheck=OK + BOPCheck=OK`, enforced `max_geom_tol`, `4/4` fillet at `MaxTol=1e-7`, `RelErr <= 3.08e-10`).
  - *Scope & Trust-Boundary note:* Only the `13` Lean-verified `.o` images (`175` syms) are in the formal soundness claim. The unverified C++20 host handles camera/Cayley snapping (checked fail-closed by `vkhlr_check_camera` / `xform_check_ortho_mat`), fillet tessellation, SVG/DXF export, and fillet STEP serialization (gated fail-closed by `NativeBRepStepVerify --strict`); 4-edge-only/non-box/variable-radius fillets, `GroupPipe`/`Loft`, and curved Booleans/replicates fail closed cleanly.
- **Stage V3 — Curved Analytic SSI & 2D DCEL Producer (`NativeBRepVKernelCurvedSsi`)**:
  `30` pure-GPR fns (`8` exports, `21,837 B` x64 + `16,924 B` AAPCS64, `0` relocations, `44/44` `audit_axioms --strict-std3 bad=0` + `100%` `#assert_std3` incl. both `*Real`, `runtime/brep_vkernel_curved_ssi_proto.h`). Tested live in `test/verified_vkernel_curved_ssi_e2e_test.c` (`run_tests.sh` `2r`, **ZERO `brep_exact_core.c`**): `650/650` PASS `-O3` & `ASan+UBSan+LSan` (`632/632` standalone) across all `25` ordered pairs (Viviani, Steinmetz, Plane×Torus), exact GCD-reduced 2nd-order jets (`Plane×Torus` `(24,-7)` + fail-closed overflow), monotone arcs, adversarial DCEL rejections (reversed arcs, zero-length digons, equal-`v_mid` overlaps), and digon / square+diamond hole / tangent-conic DCELs cross-checked live by `NativeBRepDcel2D.leanqbe_brep_dcel2d_check_all`.
  - *Scope & Trust-Boundary (**100% Tier-1 `30 / 30`** after Wave G3 upgrade, ZERO Tier-2 specs):* All `30` functions (`8` exported + `22` internal) in `Spec/VKernelCurvedSsi.lean` prove **100% Tier-1 full functional `byteSem` contracts** matching `Ref/VKernelCurvedSsi.lean` (including `bi_{add_sub,mul}`, `poly2_*`, `build_*`, `eval_*`, `project_pair_to_chart`, `uf_find`, `emit_one_arc`, `decompose_monotone_arcs`, `dcel_*`, `arrange_uv_dcel`) paired with `CReal³`/combinatorial theorems in `VKernelCurvedSsiMath.lean` (`curv_sgn` in `eval_poly2_jet` is sign-only `{-1, 0, +1}`).
- **Stage V4a — Verified Total 3D Curved Analytic Boolean Engine (`NativeBRepVKernelAnalyticBool` + `VKernelTotalSoundness.lean`)**:
  `26` pure-GPR fns (`18` exports + `8` internal, `17,403 B` x64 + `13,016 B` AAPCS64, `0` relocations, `60/60` `audit_axioms --strict-std3 bad=0` + `13/13` `VKernelCallSpecs` = `73/73` + `100%` `#assert_std3` incl. both `*Real`, `VKernelTotalSoundness.lean`, & `{Amd64,Arm64}/NativeBRepVKernelSoundness.lean`, `scripts/EmitVKernelAnalyticBoolAsm.lean`, `runtime/brep_vkernel_analytic_bool_proto.h`). Tested live in `test/verified_vkernel_analytic_bool_e2e_test.c` (`run_tests.sh` `2t`, linking **ONLY** 7 verified x64 `.o` objects: `VKernelAlg` + `VKernelCurvedSsi` + `QuadricCsgProd` + `AnalyticTotal` + `VKernelAnalyticBool` + `StepExportV3` + `StepVerify`, **ZERO `brep_exact_core.c`**, **ZERO OCCT** verified by `nm`): `48/48` PASS under `-O3 -Wall -Wextra -Werror` and `ASan+UBSan+LSan` (`detect_leaks=1`), `9/9` weak-link NULL, live `mprotect(..., PROT_NONE)` tail guard-page OOB probes across 4 kernels, fail-closed negative suite, **`7/7`** `NativeBRepStepVerify --strict` (`err=0`), and **`7/7`** FreeCAD 1.1.3 strict OCCT `BRepCheck=OK + BOPCheck=OK` (Steinmetz `R=16` `RelErr=8.41e-11`, Viviani 120 cubic B-splines + 240 PCURVEs `RelErr=9.83e-09`, Sphere−Torus `RelErr=2.03e-15`, Cone∩Cylinder `RelErr=6.87e-08`, Oblique `(7,24,25)` Ellipse `RelErr=3.14e-16`, Sphere-in-Box `BREP_WITH_VOIDS` `RelErr=0.00`, Hollow Sphere `RelErr=2.73e-15`).
  - *Scope & Trust-Boundary (100% Tier-1 `26 / 26`, matching `Spec/VKernelAnalyticBool.lean`, `VKernelTotalSoundness.lean`, & `{Amd64,Arm64}/NativeBRepVKernelSoundness.lean`):*
    1. **Tier-1 full functional `byteSem` specs (`26 / 26` fns = `18` exported + `8` internal, `0` Tier-2)**: all `26` functions — including `fast_build_cells_and_walls` (full `iff` + exact `VkabQcsg{Cell,Patch,OutFace}ArrayAt`), `decompose_branch_pinches` (full `iff` + exact `VkabAtotalPinchTwinArrayAt` + `AtotalPinchTwinsValid`), `cad_escalate_regularize` (full `iff` + exact `atotalRegularizeBool3D`, `atotalExtractRegBoundary`, and `vkabCadKilledLowCount`), `check_vertex_stars` (full `iff` `VkabVertStarsOk`), `pack_step_v3_geom` & `pack_step_v3_desc` (full `iff` incl. `VkabShellConesOk` + exact `VkabStepV3PackedSceneAt` bridging directly to Stage V4b `StepV3SceneLiveAt`), and `run_analytic_bool` (full functional CPS orchestration + non-vacuous caller frame `R` preservation across both paths) — prove exact mathematical input/output functional semantics directly through `ModuleOk -> Realization byteSem -> NativeBRepVKernelSoundness` (`ByteSteps`).
    2. **Shared-witness composition**: `VKernelTotalSoundness.lean` and `{Amd64,Arm64}/NativeBRepVKernelSoundness.lean` thread ONE concrete `VkabShellModel sh` end-to-end through `brep_vkab_pack_step_v3_desc` → `vkab_packed_desc_implies_stepV3SceneLiveAt` → `brep_stepv3_export` → `stepV3ExportBytes (vkabShellToStepV3Scene sh stepFlags)` (and thread ONE `cells3'` witness across CAD → pinch → vertex-star); Wave G4 `NativeBRepVKernelCad3D` adds the constructive 3D Collins CAD builder & verified host-glue replacements.
    3. **Exact integer bounds & caller preconditions**: `|coord, r1, r2| <= 16384`, `1 <= frame_scale <= 1024`, `|ray_dir| <= 1024`, `counts <= 16384`, `nodes, hits <= 256`, `step_flags <= 3`; callers must uphold the LP64 alignment & non-aliasing contracts in `runtime/brep_vkernel_analytic_bool_proto.h`.
- **Stage V5d / Waves G1–G5 — Gap 1–4 Closure, 100% Tier-1 `VKernel*`, Unified `libvbrep.a`, & Host-Glue Shrink Cutover**:
  - **Gap 1–4 Closure Summary (Waves G1–G5)**:
    - *Waves G1–G3 (100% Tier-1 Elimination of ALL Tier-2 Specs):* Upgraded `VKernelAlg` (`51/51`) and `VKernelCurvedSsi` (`30/30`) to **100% Tier-1 full functional `byteSem`** — **ZERO Tier-2 specs remain across all `VKernel*` modules** (`VKernelPoly`, `VKernelAlg`, `VKernelCurvedSsi`, `VKernelAnalyticBool`, `VKernelCad3D`, `VKernelHlr`, `VKernelFillet`, `StepExportV3`).
    - *Wave G4 (`NativeBRepVKernelCad3D`):* Added constructive 3D Collins CAD pipeline (`build_and_regularize`, `29/29` Tier-1 fns, `16` exports, `21,938 B` x64, `0` relocations, `65/65` E2E + `mprotect` guard-page PASS + `16/16` weak-link NULL in `test/run_tests.sh` `2t2`) plus verified Gap-4a host-glue replacements (`promote_poly_to_pbt`, `check_convex_containment`, `check_2d_loop_simple`).
    - *Wave G5 Cutover & Host-Glue Shrink:* Unifies all `18` verified pure-GPR SysV x86-64 B-Rep `.o` images into **`libvbrep.a`** (`runtime/Makefile`, **`255`** exported `leanqbe_brep_*` syms; **`261`** with `NativeSlvs2Krawczyk`; **`0` relocations**, **`0` OCCT**, **`0` unverified C11**, **`0` `bezier_cert`/`brep_freeform`**), gated end-to-end by **`scripts/check_strict_verified_only.sh --expect-v5d`** (`--forbid-solvespace-srf`, `--allow-shared-lib`), and delegates unverified C++/C host orchestration glue (`promote_shell_to_pbt` deleting `pbt_push_i64`, closed-form convex containment `strictly_contained_in_convex_analytic` / `analytic_strictly_contains`, 2D loop simplicity validation, and tangent-sphere CAD regularization) LIVE to kernel-verified `leanqbe_brep_vkcad3d_*` across Dune 3D, SolveSpace, `pybrep_query`, and the 600-seed fuzzer:
  1. **Strict Zero-OCCT Dune 3D V4/G5 Cutover (`adapters/dune3d/`)**: Links all `19` verified `.o`s (`261` syms = `255` B-Rep + `6` SLVS2, `OCCT_LIBS=0`, `UNVERIFIED_BREP_SYMS=0`), replacing unverified `pbt_push_i64` / `promote_shell_to_pbt`, floating-point convex containment, and 2D exact-grid loop simplicity with live `leanqbe_brep_vkcad3d_*` + tangent-sphere `build_and_regularize`. Verified **`104/104`** `LC_ALL=C` (`10,233` x64 calls) & **`104/104`** `de_DE.utf8` (`10,237` x64 calls) + **`38/38`** FreeCAD 1.1.3 strict STEP (`BRepCheck=OK + BOPCheck=OK`), and **`92/92`** standalone `-O3` & `ASan+UBSan+LSan` (`125/125` `--step-dir`, `34/34` FreeCAD).
  2. **Strict SolveSpace Cutover Unlinking All 9 Upstream `src/srf/*.cpp` Files (`adapters/solvespace/`)**: `-DSOLVESPACE_STRICT_VERIFIED_ONLY=ON` (`build_solvespace.sh --strict-verified-only`, `cag_vkernel_strict.{hpp,cpp}`, `srf_strict_stub.cpp`, `check_solvespace_strict_audit.sh`) unlinks all 9 unverified upstream `src/srf/*.cpp` files + `brep_exact_core.c` and wires live `leanqbe_brep_vkcad3d_*` into `promote_shell_to_pbt`, `analytic_strictly_contains` (deleting duplicate unverified C++ containment in `cag_vkernel_strict.cpp`), and `validate_analytic_cap_loops`. Verified **`51/51`** standalone (`C`/`de_DE`/ASan+UBSan+LSan, `477,569` live x64 calls, `261` verified syms, `OCCT_LIBS=0`, `UNVERIFIED_BREP_SYMS=0`, `SOLVESPACE_SRF_SYMS=0`) + **`19/19`** FreeCAD 1.1.3 strict STEP.
  3. **Strict `pybrep_query` (`libpybrep_strict.so`) & CAD Studio (`Query/{python,studio}/`)**: `_build.py --strict-verified-only` builds `libpybrep_strict.so` (**`261`** verified syms = `255` B-Rep + `6` SLVS2 across all `19` families, `0` unverified, `0` OCCT), delegating `s_promote_shell_pbt`, holed-poly 2D loop checks, and `BREP_WITH_VOIDS` containment LIVE to `leanqbe_brep_vkcad3d_*`; **`5/5`** `test_pybrep_strict.py` (`C` & `de_DE.utf8`, `22/22` FreeCAD), **`17/17`** `test_oss_corpus.py` (`25/25` strict corpus + FreeCAD), & **`2/2`** `TestStrictVerifiedStudio` (`7/7` Studio FreeCAD).
  4. **600-Seed Stateful Verified CSG Fuzzer & 25-Model OSS Corpus (`test/verified_vkernel_csg_fuzzer.c`, `test/oss_corpus/`)**: Fuzzer linked solely against `libvbrep.a` (**`255`** verified syms, `0` unverified/OCCT) fuzzes live `leanqbe_brep_vkcad3d_*` (`promote_poly_to_pbt`, `check_convex_containment`, `check_2d_loop_simple`, `build_and_regularize`, `cad3d_ops=600`), passing **`600/600` `-O3`** (`22,907` checks, **`32/32`** stratified FreeCAD 1.1.3 `BRepCheck=OK + BOPCheck=OK`), **`600/600` `ASan+UBSan+LSan`** (`22,883` checks, `0` findings), and **`600/600` 4-thread `TSan`** (`22,883` checks, **`0` data races**).
- **Stage P1b / P2 / P3 / P4 / P5 / Wave G6 — Autonomous `NativeBRepVKernelCad3D` v2, Unified `libvbrep.a` (`20` `.o` / `281` syms), General Curved Booleans, & `2,070/2,070` Full STEP Round-Trip (`test/cad_conformance/`)**:
  - **Stage P1b (`NativeBRepPolyBoolTotal` arbitrary-depth nesting)**: Adds verified `leanqbe_brep_pbt_{bi_divexact,bi_gcd,reduce_hom_pt,build_nesting_tree,eval_nested_bool_mask}` wired into `vkernel_strict_pbt_nesting.hpp` (supporting arbitrary-depth `d >= 3` cavity-in-island-in-cavity Booleans and multi-shell UNION enclosing new cavities) plus exact verified `earclip_face_2d` pre-triangulation of non-convex single-loop faces in `promote_shell_to_pbt`.
  - **Stage P2 (`NativeBRepVKernelAnalyticXform`)**: Dual-arch pure-GPR verified rigid/mirror analytic transform & planar-to-analytic promotion kernel (`6` exported `leanqbe_brep_vkax_*` symbols, `0` relocations, `scripts/EmitVKernelAnalyticXformAsm.lean`, `runtime/brep_vkernel_analytic_xform_proto.h`, `test/verified_vkernel_analytic_xform_e2e_test.c` `35/35` in `test/run_tests.sh` `2t3`, host `vkernel_strict_v5d_xform_host.hpp`).
  - **Stage P3 (`NativeBRepVKernelCurvedBool`)**: Dual-arch pure-GPR verified general face-level curved analytic Boolean kernel (`9` exported `leanqbe_brep_vkcb_*` symbols, `0` relocations, `scripts/EmitVKernelCurvedBoolAsm.lean`, `runtime/brep_vkernel_curved_bool_proto.h`, `test/verified_vkernel_curved_bool_e2e_test.c` `74/74` in `test/run_tests.sh` `2t4`), driving the general UV-chart curved Boolean engine (`vkernel_strict_v5d_{gc_geom,gc_ssi,gc_arrange,general_curved}.hpp`) across all 15 unordered surface pairs (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`) and arbitrarily chained CSG trees — with live fail-closed `leanqbe_brep_vkcb_classify_csg_q` and batched Weierstrass `leanqbe_brep_vkcb_lift_uv_and_classify_cells` witness cross-verification.
  - **Stage P4 (`VKernelFlintBridge` arbitrary-degree escalation & autonomous `NativeBRepVKernelCad3D` v2)**: Dual-arch pure-GPR autonomous 3D Collins CAD kernel (`37` fns / `22` exported `leanqbe_brep_vkcad3d_*` symbols, `28,411 B` x64, `0` relocations, `scripts/EmitVKernelCad3DAsm.lean`, `test/verified_vkernel_cad3d_autonomous_e2e_test.c` `36/36` in `test/run_tests.sh` `2t2`) adding self-contained fiber/z-stack construction (`isqrt64`, `floor_div`, `sort_dedup_i64`, `build_autonomous_fibers`, `solve_z_stack_autonomous`, `build_autonomous`) alongside `VKernelFlintBridge.lean` arbitrary-degree algebraic escalation.
  - **Unified `libvbrep.a` Cutover & Strict Binary Audit**: `runtime/Makefile` bundles all **`20`** kernel-verified pure-GPR B-Rep `.o` images (**`281`** exported `leanqbe_brep_*` symbols; **`287`** with `NativeSlvs2Krawczyk`; **`0`** relocations), enforced fail-closed by `scripts/check_strict_verified_only.sh --expect-v5d` across `strict_brep_suite_runner` (`281` syms), Dune 3D (`111/111` `-O3` & `ASan+UBSan+LSan`, `54/54` FreeCAD `BRepCheck=OK + BOPCheck=OK`), SolveSpace (`51/51` `-O3` & `ASan+UBSan+LSan`, `287` syms, `0` `src/srf/`), `libpybrep_strict.so` (`287` syms, `5/5` `test_pybrep_strict.py`), and the 600-seed CSG fuzzer (`281` syms, `-O3`/ASan/4-thread TSan `600/600`).
  - **2,178-Test Multi-CAD Conformance Suite & `2,070/2,070` Full STEP Round-Trip (`test/cad_conformance/`)**: Zero-blob reproducible harness against 8 pinned upstream CAD suites (`OCCT`, `build123d`, `CadQuery`, `OpenSCAD`, `JSCAD`, `Manifold`, `Truck`, `FreeCAD 1.1.3`): **`2,178 / 2,178 PASS (100.00%)`**, **`0 MISMATCH`**, **`0 FAIL-CLOSED`** (`1,098/1,098` polyhedral + `1,080/1,080` curved analytic in `3.25s` no-STEP, `680,208` live verified x86-64 calls, `0` ASan/UBSan/LSan findings), **`2,070 / 2,070 (100.00%)`** STEP export + `StepVerify --strict` (polyhedral cavities & depth-2+ nested islands routed through Stage P1b `leanqbe_brep_pbt_build_nesting_tree` + `NativeBRepStepExportV3` `BREP_WITH_VOIDS` + `ORIENTED_CLOSED_SHELL`), and **`2,070 / 2,070 (100.00%)`** FreeCAD 1.1.3 (`freecadcmd`) round-trip passing BOTH `isValid() == True` AND exact `optimalBoundingBox()` + volume + area match (`1,040/1,040` polyhedral + `1,030/1,030` curved analytic!).
  - *Scope & Trust-Boundary note:* Only the `21` Lean-verified SysV x86-64 `.o` images (`287` exported symbols in `libvbrep.a` + `NativeSlvs2Krawczyk`) are inside the formal `Realization byteSem` soundness claim; the thin C11/C++20 host adapters marshal CAD document sketches/parameters obeying documented caller preconditions in `runtime/brep_vkernel_*_proto.h`, perform UV arrangement/Newton continuation/display tessellation, and fail closed on freeform NURBS (`libbrep_freeform_certified.a` stays excluded from strict builds).
- Only the Lean-verified certificate checkers and lifted `byteSem` entrypoints are in the formal soundness claim:
  any structural, combinatorial, topology, parity, watertightness, loop-split, UV trim-loop DCEL, curved `[0,1]^2`
  UV domain, BVH AABB enclosure, face-side `±εn` parity/orientation, or provenance violation in a candidate witness
  is rejected fail-closed (`BREP_ERR_CERT_FAIL`). Remaining trust-boundary assumptions on the unverified C11
  producer/bridge: global connected-component reachability (`ComponentsReachFaceSideWitnesses` — proving no
  undetected disconnected phantom solid component exists disjoint from all checked face-side witnesses), honest
  C11 struct marshaling into the verified x86-64 checkers (`brep_cert_live_{alg,alg_cross,uv,bvh,rays}.inc`,
  `brep_bsp3d_fastpath.inc` unverified C11 polygon splitting / BSP tree construction & shell reassembly), and
  `nfe_cmp`/resultant/Sturm C11 arithmetic for coordinates outside the verified x86-64 integer kernels' ranges.

---

## 2. Directory Layout & Per-Subdirectory Licensing Model

- `Ref/`, `Src/`, `Spec/`, `Proofs/`: Formally verified LeanQbe Extended C0 kernel & proofs (`78` core + `10` `NumFieldPrim` + `19` Phase-2 Superpowers + `11` Phase-3b `Dcel2DCert` + `23` Phase-3a `QqbarGeom` + `12` Phase-5a `Bsp3D` + `12` Phase-5b `QuadricSsiCert` + `17` `XformProd` + `17` `MinkowskiProd` + `21` `ProfileProd` + `22` `PolyBoolTotal` + `17` `AnalyticTotal` + `24` `QuadricCsgProd` + `48` `VKernelPoly` + `51` `VKernelAlg` + `30` `VKernelCurvedSsi` + `26` `VKernelAnalyticBool` + `29` `VKernelCad3D` + `17` `VKernelHlr` + `24` `VKernelFillet` + `33` `StepExport` + `33` `StepExportV3` + `31` `StepVerify` = **`605` verified Extended C0 fns across `35` `BRep/Src` modules**, `100%` Tier-1 across all `VKernel*` modules, plus combined `349`-fn `RurNfpMod`/`RurNfpUnit` and pure-math `CayleyArcSnapMath`, `SuperpowersSet3`, `LiveUvBvhBridge`, `RaySamplesBridge`, `StepRelSpecMath`, `CurvedBridge{Stereo,Cyl,CylSphere,Torus}`, & `VKernelTotalSoundness`).
- `Build/`, `Amd64/`, `Arm64/`: Strategy-A / Prefix-Reuse Strategy-A+ co-located dual-arch `Realization byteSem` targets & lifted soundness (`NativeBRep{PureGprFull,ExactRat,StepExport,StepExportV3,StepVerify,MinkowskiCert,MinkowskiProd,ProfilesCert,ProfileProd,XformProd,BezierCert,Dcel2D,Bsp3D,PolyBoolTotal,QuadricSsi,QuadricCsgProd,AnalyticTotal,VKernelPoly,VKernelAlg,VKernelCurvedSsi,VKernelAnalyticBool,VKernelCad3D,VKernelHlr,VKernelFillet,RurNfp}`, `NativeValidMap2DCert`).
- `Hub.lean`: Subsystem hub (auto-synced by `scripts/sync_hubs.py`).
- `runtime/`: Unified verified static archive **`libvbrep.a`** (`27` pure-GPR B-Rep `.o`s, `329` syms; `335` w/ `SLVS2`, `0` relocations; plus linkable `NativeFlintQqbar` `18` exports) + optional certified freeform plugin **`libbrep_freeform_certified.a`** (`brep_freeform_certified_plugin.h`), clean-room C11 legacy engine (`brep_exact_core.{h,c}`, `brep_*_proto.h`, `brep_*_live.inc`, `brep_profiles.{h,c}`, `brep_minkowski.{h,c}`, `brep_hlr.{h,c}`, `brep_freeform.{h,c}`), and `Makefile`.
- `scripts/check_strict_verified_only.sh`: CI ELF/symbol gate (`--expect-v5d`, `--forbid-solvespace-srf`, `--allow-shared-lib`) enforcing `OCCT_LIBS=0`, `UNVERIFIED_BREP_SYMS=0`, and all `27` B-Rep (`329` syms) + `SLVS2` (`335` syms) verified `leanqbe_*` families across Dune 3D, SolveSpace, `libpybrep_strict.so`, the 2,178-test conformance runner, and the fuzzer.
- `adapters/solvespace/`: SolveSpace GTK3 GUI + `solvespace-cli` + strict `-DSOLVESPACE_STRICT_VERIFIED_ONLY=ON` build unlinking all 9 upstream `src/srf/*.cpp` files (`cag_vkernel_strict.{hpp,cpp}`, `srf_strict_stub.cpp`, `vkernel_strict_*.hpp`, `check_solvespace_strict_audit.sh`, `strict_solvespace_{vkernel,e2e}_test.cpp`, `335` verified syms, `0` OCCT/`src/srf/` Booleans) + legacy `cag_bridge.{h,cpp}` / `slvs2_solve_cert.{hpp,cpp}` / `studio/` / `solvespace_verified_brep.patch` / `build_solvespace.sh` / `Makefile`.
- `adapters/dune3d/`: **100% OpenCASCADE-free** Dune 3D GTK4 strict verified-only (`build_dune3d.sh --strict-verified-only`, `solid_model_vkernel_strict{,_v5d}.{hpp,cpp}`, `vkernel_strict_*.hpp`, `335` verified x86-64 symbols, `0` OCCT, `0` unverified C11) + legacy `SolidModelVerified` (`solid_model_verified.{hpp,cpp}`, `dune3d_verified_brep.patch`, `Makefile`).
- `adapters/freecad/`: FreeCAD 1.1.3 Workbench + OCCT 7.9.2 head-to-head A/B suite (`freecad_verified_brep.{hpp,cpp}`, `fc_c_api.{hpp,cpp}`, `Mod/VerifiedBRep/`, `occt_ab_visual_bench.cpp`, `render_occt_visual_report.py`, `build_freecad.sh`, `Makefile`).
- `test/`: Live silicon unit tests (`verified_pure_gpr_full_test.c`, `verified_exact_rat_test.c`, `verified_superpowers_certs_test.c`, `verified_dcel2d_test.c`, `verified_bsp3d_test.c`, `verified_poly_bool_total_test.c`, `verified_quadric_ssi_test.c`, `verified_quadric_csg_prod_e2e_test.c`, `verified_analytic_total_e2e_test.c`, `verified_vkernel_poly_e2e_test.c`, `verified_vkernel_alg_e2e_test.c`, `verified_vkernel_curved_ssi_e2e_test.c`, `verified_vkernel_analytic_bool_e2e_test.c`, `verified_vkernel_cad3d_e2e_test.c`, `verified_step_export_v3_e2e_test.c`, `verified_vkernel_hlr_e2e_test.c`, `verified_vkernel_fillet_e2e_test.c`, `verified_vkernel_csg_fuzzer.c` [600-seed stateful ASan+UBSan+LSan + 4-thread TSan fuzzer], `verified_minkowski_prod_test.c`, `verified_live_uv_bvh_test.c`, `verified_g6_bsp3d_rays_test.c`), `oss_corpus/` (25-model real-world OSS CAD corpus, strict Dune 3D runner, & onboarding CLI), `t25_mt_stress.c`, `brep_profiles_test.c`, `brep_minkowski_test.c`, `brep_hlr_test.c`, `brep_freeform_test.c`, `brep_4part_assembly_test.c` (40-feature 4-part 3D-printed assembly benchmark), `verify_minkowski_freecad.py`, `solvespace_r05_r08_test.cpp`, `srf_ab_benchmark.cpp`, `dune3d_verified_bench.cpp`, `freecad_adapter_test.cpp`, `brep_visual_dump.h`, `render_visual_report.py`, and standalone `run_tests.sh`.

### Licensing Boundaries (Zero GPLv3 Upstream Source Vendored)

| Scope | License | Notes |
| :--- | :--- | :--- |
| Verified LeanQbe kernel, `runtime/`, `test/`, & clean-room bridges | **Apache-2.0** | Zero SolveSpace, Dune 3D, FreeCAD, or OCCT source vendored. |
| `adapters/solvespace/solvespace_verified_brep.patch` | **GPL-3.0-or-later** | Minimal diff against pinned upstream SolveSpace commit `01c8e8832613d4ab7574dd0628e64bd4512e4d55`; fetched or pointed at locally via `SOLVESPACE_DIR` at build time. |
| `adapters/dune3d/dune3d_verified_brep.patch` | **GPL-3.0-or-later** | Minimal 10-file zero-OCCT + strict verified-only + `SLVS2` solver hook diff against pinned upstream Dune 3D commit `8f740a5e87e36f5bf8fe68d38216506c0feec7f1`; fetched or pointed at locally via `DUNE3D_DIR` at build time. |
| `adapters/freecad/` (entire directory) | **Apache-2.0** | Compatible with LGPL-2.1+ used by FreeCAD and OpenCASCADE (`libTKBO` linked dynamically at build/run time). |

No `.S`, `.o`, `.so`, `.FCStd`, PNGs, binaries, or GPLv3 upstream CAD source files are checked into git.

---

## 3. Prerequisites on Linux (Debian / Ubuntu / `rodete`)

All three interactive desktop CAD integrations and the `pybrep_query` / CAD Studio stack target Linux `x86_64`
and link live against kernel-verified SysV x86-64 objects emitted on demand by `scripts/EmitBRepAsm.lean`
(**10** closed `Realization byteSem` images: `pure_gpr_full`, `exact_rat`, `step_export`, `constraints_solve`,
`validmap2d_cert`, `minkowski_cert`, `profiles_cert`, `bezier_cert`, `rur_nfp`, and `slvs1_krawczyk`; **150**
exported verified `leanqbe_*` symbols, `200,266 B`, `0` relocations), plus **11** `dcel2d_cert` (`3,605 B`),
**22** `cad2d_cert` (`6,207 B`), and **10** `bsp3d` public API symbols (`4,936 B`) emitted on demand by
`scripts/EmitBRepCertsAsm.lean`, **12** `quadric_ssi` symbols (`3,862 B`, `0` relocations) emitted on
demand by `scripts/EmitQuadricSsiAsm.lean`, and **6** transcendental `SLVS2` Krawczyk symbols (`16,343 B`,
`0` relocations) emitted on demand by `scripts/EmitSlvs2Asm.lean`.

### System Packages (`apt`)
```bash
sudo apt-get install -y \
  gcc g++ make cmake ninja-build pkg-config git python3 \
  libgtkmm-3.0-dev libgtkmm-4.0-dev libepoxy-dev libcairo2-dev \
  libfreetype-dev libfontconfig-dev libharfbuzz-dev libpng-dev zlib1g-dev \
  libgl-dev libglu1-mesa-dev libspnav-dev \
  libeigen3-dev libglm-dev uuid-dev \
  freecad libocct-foundation-dev libocct-modeling-data-dev \
  libocct-modeling-algorithms-dev libocct-data-exchange-dev \
  libocct-visualization-dev libocct-ocaf-dev \
  python3-numpy python3-cairo xvfb
```

- `python3-numpy` + `python3-cairo` are needed only for headless visual-inspection rendering (`--render`).
- `xvfb` is needed only for headless GUI smoke tests (`xvfb-run -a`).

### Meson (`>= 1.3.0`) for Dune 3D (`rodete` / Older Distros)
```bash
python3 -m venv ~/.local/share/meson-venv && ~/.local/share/meson-venv/bin/pip install 'meson>=1.3.0'
# Or pure-Python clone (pass MESON_CMD="python3 /tmp/meson_tool/meson.py"):
git clone --depth 1 --branch 1.7.2 https://github.com/mesonbuild/meson.git /tmp/meson_tool
```

---

## 4. Interactive CAD Build & Usage Guide (All 3 Desktop CAD Apps)

Build scripts emit verified x86-64 `.o` objects via `scripts/EmitBRepAsm.lean` (or reuse `X64_OBJ_DIR`) and build under `/tmp/`.

### 4.1 SolveSpace (GTK3 GUI + CLI + WebGL Studio — see `adapters/solvespace/README.md`)
```bash
bash LeanQbe/T/Examples/BRep/adapters/solvespace/build_solvespace.sh
SOLVESPACE_VERIFIED_BREP=1 /tmp/leanqbe_solvespace_build/solvespace_src/build/bin/solvespace
SOLVESPACE_VERIFIED_BREP=1 /tmp/leanqbe_solvespace_build/solvespace_src/build/bin/solvespace-cli \
  export-mesh --output /tmp/out.stl /path/to/model.slvs
python3 LeanQbe/T/Examples/BRep/adapters/solvespace/studio/slvs_web_studio.py \
  --port 8765 --build-dir /tmp/leanqbe_solvespace_build
```

### 4.2 Dune 3D (100% Zero-OCCT GTK4 Binary — see `adapters/dune3d/README.md`)
```bash
bash LeanQbe/T/Examples/BRep/adapters/dune3d/build_dune3d.sh
/tmp/leanqbe_dune3d_build/dune3d_src/build/dune3d
/tmp/leanqbe_dune3d_build/dune3d_src/build/dune3d_verified_doc_test /tmp/leanqbe_dune3d_build/test_out
```

### 4.3 FreeCAD 1.1.3 Workbench & OCCT 7.9.2 (`libTKBO`) A/B (see `adapters/freecad/README.md`)
```bash
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh --test
VERIFIED_BREP_FC_LIB=/tmp/leanqbe_brep_freecad_build/libverified_brep_fc.so \
  /usr/bin/freecad -M LeanQbe/T/Examples/BRep/adapters/freecad/Mod
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh --install-user
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh \
  --render /tmp/leanqbe_brep_freecad_build/visual_report
```

---

## 5. Verified Standalone Benchmarks & Visual Suite

### Emit Verified x86-64 Assembly on Demand (from Repo Root)
```bash
X64_OBJ_DIR=/tmp/leanqbe_brep_x64
lake env lean --run scripts/EmitBRepAsm.lean --target all --out-dir "$X64_OBJ_DIR" --stats
lake env lean --run scripts/EmitBRepAsm.lean --target pure_gpr_full --out "$X64_OBJ_DIR/verified_brep_pure_gpr_full_x64.S"
lake env lean --run scripts/EmitBRepAsm.lean --target rur_nfp --out "$X64_OBJ_DIR/verified_brep_rur_nfp_x64.S"
lake env lean --run scripts/EmitBRepCertsAsm.lean --target dcel2d_cert --out "$X64_OBJ_DIR/verified_brep_dcel2d_x64.S"
lake env lean --run scripts/EmitBRepCertsAsm.lean --target cad2d_cert --out "$X64_OBJ_DIR/verified_cad2d_x64.S"
lake env lean --run scripts/EmitBRepCertsAsm.lean --target bsp3d --out "$X64_OBJ_DIR/verified_brep_bsp3d_x64.S"
lake env lean --run scripts/EmitQuadricSsiAsm.lean --out "$X64_OBJ_DIR/verified_brep_quadric_ssi_x64.S" --stats
lake env lean --run scripts/EmitSlvs2Asm.lean --out "$X64_OBJ_DIR/verified_slvs2_krawczyk_x64.S"
lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_verify --out "$X64_OBJ_DIR/verified_brep_step_verify_x64.S"
lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_export --out "$X64_OBJ_DIR/verified_brep_step_export_x64.S"
lake env lean --run scripts/EmitXformProdAsm.lean --out "$X64_OBJ_DIR/verified_brep_xform_prod_x64.S" --stats
lake env lean --run scripts/EmitMinkowskiProdAsm.lean --out "$X64_OBJ_DIR/verified_brep_minkowski_prod_x64.S" --stats
lake env lean --run scripts/EmitVKernelPolyAsm.lean --out "$X64_OBJ_DIR/verified_brep_vkernel_poly_x64.S" --stats
lake env lean --run scripts/EmitVKernelAlgAsm.lean --out "$X64_OBJ_DIR/verified_brep_vkernel_alg_x64.S" --stats
lake env lean --run scripts/EmitVKernelCurvedSsiAsm.lean --out "$X64_OBJ_DIR/verified_brep_vkssi_x64.S" --stats
lake env lean --run scripts/EmitVKernelHlrAsm.lean --out "$X64_OBJ_DIR/verified_brep_vkernel_hlr_x64.S" --stats
lake env lean --run scripts/EmitVKernelFilletAsm.lean --out "$X64_OBJ_DIR/verified_brep_vkernel_fillet_x64.S" --stats
lake env lean --run scripts/EmitStepExportV3Asm.lean --out "$X64_OBJ_DIR/verified_brep_step_export_v3_x64.S" --stats
lake env lean --run scripts/EmitVKernelAnalyticBoolAsm.lean --out "$X64_OBJ_DIR/verified_brep_vkab_x64.S" --stats
```

### Run Standalone & Full Multi-CAD Suites (`73` Cases)
```bash
bash LeanQbe/T/Examples/BRep/test/run_tests.sh
SOLVESPACE_DIR=/path/to/solvespace DUNE3D_DIR=/path/to/dune3d \
  bash LeanQbe/T/Examples/BRep/test/run_tests.sh --render /tmp/brep_visual_report
```
Passing `--render [out_dir]` emits headless Phong PNGs, contact sheets, and `index.html` across all 73 CAD tests (`0` overhead when omitted).

### Headline Benchmark & Live Integration Summary

| CAD System / Suite | Pass Rate | Speed & Highlights (Live Verified x86-64) |
| :--- | :--- | :--- |
| **SolveSpace** (Torture A/B, `R05–R08`/`R03`, Live `SLVS2` Solver Hook, & GUI/CLI/Studio) | **`51 / 51`** vs upstream `33 / 51`; **`27 / 27`** unified `R05–R08` (`59/59` `R06–R08`); **`9 / 9`** FreeCAD STEP `BRepCheck=OK`; **`12 / 12`** upstream + **`5 / 5`** regression `.slvs` PASS; **`33 / 33`** `test_slvs2_solve_hook` PASS (`C`, `de_DE.utf8`, & Valgrind) | `7/12` upstream + `4/4` algebraic regression `.slvs` execute `VERIFIED (CERT OK)` (`3.3x–45.8x` faster); `R03` transcendental helix fails closed (`[X]` badge); live `SLVS2` `System::Solve()` hook certifies algebraic, `ANGLE`/`EQUAL_LINE_ARC_LEN`, crank-slider (`~135 us/check`), four-bar, and real `.slvs` (`17/17`, `~62 us/check`) while catching wrong-root, sub-eps substitution desync, trivial/cyclic redundant `EQ_SUBSTITUTED`, dead-center fold (`SLVS1_ERR_RANK`), `asin(1)` (`SLVS1_ERR_DOMAIN`), oversized `m > n`, and unsupported ops fail-closed (`LEANQBE_SLVS2_STRICT=1`); live drag median `20.67 ms`. |
| **Dune 3D** (100% Zero-OCCT `SolidModelVerified` + Live `SLVS2` Solver Hook + `.d3ddoc`) | **`20 / 20`** standalone (`D01–D20`) + **`97 / 97`** real `.d3ddoc` E2E PASS (`C`, `de_DE.utf8`, & `LEANQBE_SLVS2_STRICT=1`) + **`27 / 27`** FreeCAD 1.1.3 strict STEP (`BRepCheck=OK` + `BOPCheck=OK`) | **ZERO OpenCASCADE** (`ldd` & `readelf -d`: `0` `libTK*`/`libocct*` on both `dune3d` and `dune3d_verified_doc_test`; **`61`** live verified SysV x86-64 symbols = `55` `leanqbe_brep_*` + `6` `leanqbe_slvs2_*`); live `SLVS2` `System::solve()` certification on Tests `1–19` (`74` `OK_KRAWCZYK`, `0` rejections) + Test `20` algebraic (`~40 us`), angular `ConstraintLinesAngle` crank-slider (`~170 us`, `trig=1`, `STRICT=1`), and cyclic-coincident P0-1 rejection; sole native zero-OCCT backend across all 12 `SolidModel::create` features + native `brep_hlr` SVG/DXF + AP214 STEP (`48,905+` live verified x86-64 calls). |
| **FreeCAD 1.1.3 & OCCT 7.9.2** (`libTKBO` A/B) | **`10 / 10`** adapter + live `freecadcmd`/GUI/TNP/`.FCStd` PASS; **`16 / 16`** vs OCCT `7.9.2` **`13 / 16`** | **`2.00x` faster overall** (`858 ms` vs `1,718 ms`; up to `57.9x` on `T33a`, `17.3x` on `T43`); catches real OCCT 7.9.2 topological failures on `T12+`, `T13`, and `T40b`; live x86-64 `toponame_bsearch` survives upstream Boss edit (`1312 -> 1328` raw faces). |
| **Verified Silicon & Geometry** (`T25`, `SuperpowersCerts`, `Dcel2D`, `Cad2D`, `Bsp3D`, `QuadricSsi`, `XformProd`, `MinkowskiProd`, `StepV2 E2E`, `VKernelFillet`, `brep_profiles`, `brep_minkowski`, `brep_hlr`, `brep_freeform`, `4-Part Assembly`) | **`12 / 12`** `PureGprFull` + **`6 / 6`** `ExactRat` + **`45 / 45`** `SuperpowersCerts` (`19/19` symbols) + **`33 / 33`** `Dcel2D` (`11/11` symbols) + **`78 / 78`** `Cad2D` (`22/22` symbols) + **`175 / 175`** `Bsp3D` (`10/10` public API symbols, `1,331/1,331` chained CSG oracle) + **`42 / 42`** `QuadricSsi` (`12/12` symbols: Steinmetz, Viviani figure-8, Cylinder–Cone, Sphere–Torus genus-1, + 20 adversarial) + **`17 / 17`** `XformProd` (`11/11` symbols + **`12 / 12`** FreeCAD STEP `BRepCheck=OK` + `BOPCheck=OK` at `MaxTol=1e-7`) + **`8 / 8`** `MinkowskiProd` (`14/14` symbols cross-checked with `Bsp3D`) + **`75 / 75`** `StepV2 E2E` (**`18 / 18`** AP214 Ed.3 & AP242 FreeCAD STEP `BRepCheck=OK + BOPCheck=OK` at `MaxTol=1e-7`, `7/7` tamper rejections, `de_DE.utf8` locale + corrupt/OOB regressions, `64/64` weak-link fallback) + **`127 / 127`** `VKernelFillet` (`12/12` symbols, `0` unverified C11 linked, **`3 / 3`** FreeCAD STEP `BRepCheck=OK + BOPCheck=OK` at `MaxTol=1e-7`, `rel_err <= 4.09e-16`) + **`8`-thread `T25`** + **`49 / 49`** `brep_profiles` + **`42 / 42`** `brep_minkowski` (**`29 / 29`** FreeCAD STEP) + **`31 / 31`** `brep_hlr` (`14/14` `T60–T62` max `rel_err = 3.50e-09`) + **`34 / 34`** `brep_freeform` (**`25 / 25`** FreeCAD STEP `BRepCheck=OK` + `BOPCheck=OK` at `MaxTol=1e-7`) + **`40 / 40`** `brep_4part_assembly_test` (**`4 / 4`** FreeCAD STEP `BRepCheck=OK` + `BOPCheck=OK` at `MaxTol=1e-7`) | `41/43` `NativeBRepPureGprFull` + `NativeBRepExactRat` + **`19/19`** `NativeBRep{Minkowski,Profiles,Bezier}Cert` + **`11/11`** `NativeBRepDcel2D` + **`22/22`** `NativeCad2DCert` + **`10/10`** `NativeBRepBsp3D` + **`12/12`** `NativeBRepQuadricSsi` + **`11/11`** `NativeBRepXformProd` + **`14/14`** `NativeBRepMinkowskiProd` + **`13/13`** `NativeBRepStepExport` v2 + **`8/8`** `NativeBRepStepVerify` + **`12/12`** `NativeBRepVKernelFillet` (`27,037 B` x64 + `17,976 B` Arm64, `0` relocs) symbols exercised live (`0` ASan/UBSan/TSan/LSan findings). |
| **Tracks A–G & Extensions 1–3 Unified Strict `libvbrep.a` (`27` B-Rep `.o`s / `329` syms; `335` w/ `SLVS2`), Full Dune 3D OCCT Replacement, `pybrep_query` Strict, X4 Pro Round-Trip, & 114-Model Gallery** | **`2,178 / 2,178`** multi-CAD conformance (`-O3` & `ASan+UBSan+LSan`, `0` findings) + **`2,070 / 2,070` (100.00%)** FreeCAD 1.1.3 STEP round-trip `isValid()` + full vol/area/bbox; **`123 / 123`** Dune 3D standalone strict (`-O3` & `ASan`, live `vkst` + `vkce`); **`105 / 105`** full zero-OCCT Dune 3D `.d3ddoc` (incl. upstream `case.d3ddoc` + `brd.step` + 8 OSS `.d3ddoc` models); **`51 / 51`** SolveSpace strict (`-O3` & `ASan`, `335` syms); **`51 / 51`** `NativeBRepHelixSweep` & **`51 / 51`** `NativeBRepShellOffset` + **`49 / 49`** Ext 1 host (`6` mechanical demos); **`63 / 63`** Ext 2 Analytic-to-NURBS & NURBS-to-NURBS Boolean host (`4` flagship demos); **`35 / 35`** `NativeBRepVKernelSsiTrace` E2E (`-O3` & `ASan`); **`600`-seed CSG fuzzer** (`22,883/22,883`, `-O3` & `ASan`); **`28 / 28`** live verified `.o`s in `libpybrep_strict.so` (`5/5` `test_pybrep_strict.py`, live `ext1`/`ext2`/`vkst`) + **`15 / 15`** ported demos (`FreeCAD 15/15`); **`114`-model verified CAD gallery**; **`53 / 53`-solid `1,757`-face X4 Pro STEP round-trip** (`relV = 2.81e-10`, `BBox err = 0.00 mm`) | Adds `NativeBRepStepImport` (`7` syms, live on 19.8 MB `brd.step` & X4 Pro `53/53`-solid `1,757`-face round-trip `relV = 2.81e-10`), `NativeBRepVKernelFillet` v2 (`17` syms), `NativeBRepNurbsSsi` (`7` syms), `NativeBRepVKernelCurvedEval` (`6` syms), `NativeBRepFreeformProd` (`4` syms), `NativeBRepVKernelHlr` v2 (`19` syms), **Extension 1** (`NativeBRepHelixSweep` `16` fns / `5` exports, `6,056 B` x64, `0` relocs + `NativeBRepShellOffset` `19` fns / `6` exports, `9,555 B` x64, `0` relocs + `vkernel_strict_v5d_shell_helix_host.hpp` + `6` mechanical demos), **Extension 2** (Analytic-to-NURBS & NURBS-to-NURBS Booleans in `vkernel_strict_v5d_nurbs_bool_{ssi,host}.hpp` + `4` flagship mixed demos), **Extension 3** (`NativeBRepVKernelSsiTrace` `19` fns / `6` exports, `11,826 B` x64, `0` relocs: exact 128-bit 5-surface implicit value/gradient, SSI tangent/singularity classification, normal-plane Newton projector, bounded predictor-corrector SSI marcher, plane/tangency branch splitter, & cubic Hermite-to-Bezier fitter, wired live into curved SSI tracing), and linkable `NativeFlintQqbar` (`18` exports, `98,142 B`, `0` relocs). Every strict binary passes `check_strict_verified_only.sh --expect-v5d` (`OCCT_LIBS=0`, `UNVERIFIED_BREP_SYMS=0`, `VERIFIED_LEANQBE_BREP_SYMS=329` / `335` w/ `SLVS2`). |
