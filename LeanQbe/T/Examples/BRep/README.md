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
- **398 / 398 verified Extended C0 functions across 28 `BRep/Src` modules** (`Ref/`, `Src/`, `Spec/`, `Proofs/`: **78** core B-Rep functions across modules 1–11 + **10** `NumFieldPrim` functions in module 12 + **19** Phase-2 Superpowers certificate checkers across modules 13–15 + **11** Phase-3b 2D Line+Conic DCEL arrangement & coplanar cap-merge certifiers in module 16 + **23** Phase-3a `QqbarGeom` universal algebraic geometry predicates in module 17 + **12** Phase-5a 3D Polyhedral BSP/Nef Boolean producer functions in module 20 + **12** Phase-5b 3D Quadric/Torus SSI curve-graph & 3-cell boundary extraction certifier functions in module 22 + **17** Phase-6 Wave P6-1 `XformProd` functions in module 23 + **17** Phase-6 Wave P6-4 `MinkowskiProd` functions in module 24 + **21** Phase-6 Wave P6-2 `ProfileProd` functions in module 25 + **17** Track `T2b` `AnalyticTotal` functions in module 26 + **24** Track `T2a` (`P6-5`) `QuadricCsgProd` functions in module 27 + **51** Stage `V2` `VKernelAlg` exact algebraic runtime engine functions in module 28 + **22** Track `T1` `PolyBoolTotal` functions + **33** `StepExport` + **31** `StepVerify` STEP v2 emitter/verifier functions; plus pure-math modules 18 `CayleyArcSnapMath`, 19 `SuperpowersSet3`, 21 `CurvedBridge{Stereo,Cyl,CylSphere,Torus}`, `LiveUvBvhBridge`, `RaySamplesBridge`, and `StepRelSpecMath`):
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
  28. `VKernelAlg` (`51` pure-GPR fns = `24` exported public C API symbols + `27` internal helpers,
      closed `brepVKernelAlgUnit`, `Ref/VKernelAlg.lean`, `Src/VKernelAlg{Header,}.lean`,
      `Spec/VKernelAlg.lean`, `Proofs/VKernelAlg{MathBase,Math,WpBase,BufHelpers,CoreWp,DivWp,
      GcdBallWp,RatPolyWp,Poly1CoreWp,Poly1RemWp,Poly1SturmWp,Poly1SturmCountWp,RealWp,BivBaseWp,
      BivResCoreWp,BivResWp,BivVsfSampleWp,BivVsfCoreWp,BivVsfWp,CertCoreWp,CertWp,CycloWp,
      CycloTopWp,CycloMinpolyWp,Wp}.lean`, FrameCalc V2.10 `framecalc.check true` &
      `framecalc.foldPk true`, `<= std3`, `0 sorry`, `100%` `#assert_std3` across all `Proofs/`
      and dual-arch `NativeBRepVKernelAlg` realizations, `65/65` registered headlines verified
      `audit_axioms --strict-std3 bad=0`): self-contained, caller-arena-backed (`0` `malloc`, `0`
      floats, `0` externs, `0` exits) exact algebraic number & polynomial runtime engine spanning
      4 layers: (1) base-`2^32` multi-limb `VkBigInt` arithmetic (`bi_{cmp_mag,cmp,add_sub,mul,
      gcd_u64,div_exact,gcd}`) + certified `Arb`-style dyadic ball polynomial sign filter
      (`ball_eval_poly1`, `vkAlg_ball_eval_poly1_sound`), (2) exact `ℤ[x]` univariate polynomials
      (`deg <= 32`), primitive PRS GCD, square-free stripping, Sturm real-root counting, &
      isolating-interval `VkAlgReal` refinement/comparison (`vkAlg_poly1_eval_rat_sgn_exact`,
      `vkAlg_pseudo_rem_identity`, `vkAlg_gcd_divides`, `vkAlg_squarefree_same_roots`,
      `vkAlg_sturm_sign_variation_sound`, `vkAlg_algreal_refine_preserves_unique_root`,
      `vkAlg_algreal_cmp_exact`), (3) bivariate `ℤ[u][v]` (`deg_u, deg_v <= 12`) `lc_v`, partial
      derivatives, rational fiber evaluation, Bareiss + Newton-interpolation Sylvester resultant
      `Res_v`, `v`-squarefree discriminant `Disc_v`, and exact algebraic curve half-space &
      disjointness certification (`vkAlg_resultant_vanishes_on_common_root`,
      `vkAlg_cert_curve_in_halfspace_sound`, `vkAlg_alg_curves_disjoint_sound`), and (4) exact
      cyclotomic `Q(cos 2π/n)` minimal polynomial & isolating `(cos, sin)` frame generation for
      `3 <= n <= 32` (`vkAlg_cyclotomic_chebyshev_exact`).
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
  - `NativeBRepVKernelAlg` (**24** exported pure-GPR public API symbols / **51** verified functions total, `33,796 B` x64 + `26,532 B` AAPCS64, `0` relocations, `65/65` `audit_axioms --strict-std3 bad=0`, emitted standalone by `scripts/EmitVKernelAlgAsm.lean`, standalone zero-unverified-C11 E2E test `test/verified_vkernel_alg_e2e_test.c` linking `0` `brep_exact_core.c`).
  - `NativeBRepRurNfp` (**349** functions, **23** exported symbols: `13` `brep_rur_*`/`brep_nf_prim_sgn` + `10` `brep_nfp_*`, `124,822 B` x64, SysV x86-64 + AAPCS64 via Prefix-Reuse Strategy-A+ reusing `NativeFlintQqbar`'s `82` verified prefix shards + `22` tail shards per arch).
  - `NativeSlvs1Krawczyk` (`NumOpt/{Amd64,Arm64}/`, **3** exported verified algebraic Krawczyk root-uniqueness certifiers, `11,694 B` x64, SysV x86-64 + AAPCS64).
  - `NativeSlvs2Krawczyk` (`NumOpt/{Amd64,Arm64}/`, **56** pure-GPR fns, **6** exported verified transcendental `SLVS2` Krawczyk certifiers covering all 13 opcodes `CONST..SQUARE + SIN/COS/ASIN/ACOS`, `16,343 B` x64 + `13,724 B` AAPCS64, `0` relocations, emitted by `scripts/EmitSlvs2Asm.lean`, hooked live into `System::Solve()` of both **SolveSpace** and **Zero-OCCT Dune 3D** via clean-room `adapters/solvespace/slvs2_solve_cert.{hpp,cpp}`).
  - `NativeBRepSoundness` (**28** SysV x86-64 + **28** AAPCS64 = **56** lifted `CodeImage.Spec byteSem`,
    closed host-free `stepB`/`ByteSteps` pointer-graph lifts, end-to-end `Set3` / watertightness / TNP-immunity
    theorems, and concrete `rc = 1#64` non-vacuity machine-code execution witnesses).
    *Scope & Trust-Boundary note:* Flat-buffer `NativeAbi` `CodeImage.Spec byteSem` wrappers (`CallSpecs.lean`)
    pass raw address-independent byte slices and therefore specialize `#2` (`brepCheckBvhCoverTreeDom`) and
    `#11` (`brepTopoNameCheckLineageDom`) to leaf-only BVH / `n_c = 0` lineage, because `BrepBvhPairView` and
    `BrepTopoLineageView` carry embedded 64-bit pointers. Both specializations are eliminated directly at the
    closed host-free machine-code layer in `Proofs/CallSpecsFull.lean` + `{Amd64,Arm64}/NativeBRepSoundness.lean`
    (`brepCheckBvhCoverTree_{x64,arm64}_byteSteps_sound`, `brep_x64_disjoint_boolean_full_bvh_sound_set3`,
    `brepTopoNameCheckLineage_{x64,arm64}_byteSteps_sound`, `brep_x64_export_watertight_and_full_tnp_sound`,
    plus Arm64 counterparts and concrete `rc = 1#64` `ByteSteps` execution witnesses for depth-2 `3+3`-node
    `SPLIT_A`+`SPLIT_B` BVH cover trees and `n_c = 3` split-face + orientation-flip Boolean lineage over the exact
    same `brepPureGprFullImg` binary under Intel XED / Arm-XML `stepB`). L3 Nullstellensatz algebraic
    disjointness/coincidence is proved in `GroebnerSet3Bridge` / `brepFullUnit`. For `NativeBRepBezierCert`,
    `brep_helix_check_rational_guard` is a discrete 4-flag fail-closed NAND gate (`sweep_nz`,
    `pitch_nz`, `radius_pos`, `const_pitch`) that trusts the unverified C11/C++ producer to classify
    those geometric predicates honestly (not a formal transcendence proof over $\mathbb{R}$), and
    multi-segment `R08` lathe callers must either concatenate segments or independently verify `r > 0`
    at inter-segment join vertices. For `NativeBRepDcel2D` / `Dcel2DMath`: (a) `conic_conic_bezout_le_four`
    assumes `Q1.c ≠ 0 ∨ Q2.c ≠ 0` (non-degenerate in $y^2$; pairs with $c_1 = c_2 = 0$ reduce by
    swapping $(x, y)$ or $45^\circ$ rotation); (b) `dcelSeamSplice_preserves_twins_and_next` proves
    single-seam combinatorial DCEL rewiring, while `dcelCoplanarMerge_preserves_set2` proves
    multi-seam `Set2` preservation and symmetric 1-chain boundary-flux cancellation across all
    `MERGED_SEAM` edges simultaneously; (c) direct callers of `brep_dcel2d_angle_lt` must uphold
    `|tx|, |ty|, |kappa| ≤ 2^20` and `(tx, ty) ≠ (0, 0)` (enforced automatically inside
    `brep_dcel2d_check_vertex_star`, `brep_dcel2d_check_cyclic_order`, and `brep_dcel2d_check_all`);
    and (d) `n_components` (topological planarity $g = 0$ follows from the orientable surface Euler
    identity $2g = k - C$ under the producer witness assumption $k \le n_{\text{components}}$),
    outgoing tangent/curvature witnesses `(tx, ty, kappa)`, `in_a`/`in_b` face classification flags,
    and geometric `faceRegion` pairwise disjointness are trusted producer witnesses. For
    `NativeBRepRurNfp`, the LeanQbe machine-code realization proves soundness of all `23` exported
    RUR root-checking and D5 number-field kernels under `brepRurNfpUnit` preconditions
    (`RurFieldAlgebraWf`, `QqbarIsoAt`, `RurFieldIsolates`); the surrounding C11 `flint_solve*.c`
    Buchberger/RUR computation, `fs_nf_parse_field` Sturm/squarefree checks, struct marshaling, and
    budget-exhaustion fallbacks remain unverified C11. For `SuperpowersSet3`, all `86` theorems are
    pure-Lean mathematical lifts (`0` C0 edits): (a) `profiles_mirror_cert_sound_set3` directly
    bridges `ProfilesCert.MirrorFrameCertOk` (`ProfilesCertMath`), whereas
    `profiles_transform_cert_sound_set3` and `profiles_polar_array_cert_sound_set3` are pure-math
    `Set3` theorems over `IsOrthogonal3`/`IsProperRotation3` (no separate transform/polar C0
    certifier in `ProfilesCert`); (b) `minkowski_round_cert_upper_set3` proves $C \subseteq A \oplus B_r$
    from `MinkOffsetArrayOk` under producer hypotheses `hRad` and `hCover` (`MinkCertCoversPoint`),
    while `minkowski_round_cert_sandwich_set3` additionally takes a producer lower enclosure
    `hBase : A ⊆ C`; (c) `minkowski_shell_cert_wall_thickness_set3` requires `minkBoundsBoxA b` to be
    an **inscribed** box inside `A` (`hBoxInA : BoxSet3 (minkBoundsBoxA b) ⊆ A`, e.g. an axis-aligned
    box or rounded box) with cavity `K ⊆ BoxSet3 (minkBoundsBoxB b)` (`hKInBox`) and does not certify
    wall thickness from an outer AABB of an arbitrary non-box/concave solid; and (d) `BvhRayPruned`
    and `hlr_bvh_ray_disjoint_implies_visible` form a pure-Lean mathematical bridge reusing
    `CertCheckV2`'s `BvhNodeModel`/`BvhTreeCoverWf` (no C0/x86-64 `BvhRayPruned` checker yet), with
    `hAgree`, `hBase`, `hCover`, `hRad`, `hBoxInA`, `hKInBox`, `hBound`, `hRootCov`, `BvhRayPruned`,
    and interior occlusion witnesses (`hHit`/`hBoxInt`) remaining explicit producer hypotheses. For
    `NativeBRepBsp3D` / `Bsp3DMath`: (a) integer plane and vertex coordinates are overflow-guarded
    to `|a, b, c, x, y, z| ≤ 2^18` and `|d| ≤ 2^38` (guaranteeing exact `int64` arithmetic with zero
    UB), and `brep_bsp3d_classify_poly_in_tree` / `brep_bsp3d_filter_faces` validate `Bsp3DPolyWf`
    upfront via `brep_bsp3d_check_poly_wf` even on 1-node leaf trees; (b) `brep_bsp3d_boolean_merge`
    produces exact topological-DAG BSP Boolean trees in linear $O(|A|+|B|)$ space (failing closed
    with `BREP_ERR_CAPACITY = 5` if caller `out->cap` is exceeded), while direct callers of
    `brep_bsp3d_prune_inplace` must pass either `n_nodes = 0` (which returns `0` without reading
    memory) or a `Bsp3DFlatWf` tree validated by `brep_bsp3d_check_tree_wf` (internal helpers
    `graft_part_b` and `classify_poly_sided` are not exported); (c) Sutherland–Hodgman polygon
    splitting (`SPLIT_NEEDED = 2`) is currently an unverified caller-side step backed by the
    pure-math `CReal` reference model `shSplitPoly` in `Ref/Bsp3D.lean` / `Proofs/Bsp3DMath.lean`
    (with integer-grid vertex bounds `|x, y, z| ≤ 2^18` on `BrepBsp3DVert`); (d) boundary-flux
    conservation and coplanar tie-breaking uniqueness (`bsp3d_boundary_flux_exact`,
    `bsp3d_coplanar_tiebreak_unique`, `bsp3d_internal_wall_flux_cancel`) are proved on the abstract
    48-case Boolean 2-chain model (not yet formally bridged to `classifyPolyInTree` over `Set3`);
    and (e) polygon planarity, convexity, outward-normal orientation, and opposite-solid tree
    pairing (`B` for `src_solid = 0`, `A` for `src_solid = 1`) are caller preconditions. For
    `CurvedBridge*` (`CurvedBridge{Stereo,Cyl,CylSphere,Torus}`): (a) the bridge theorems discharge
    **separated** curved solids (`cyl_disjoint_master_sound_set3`, `sphere_disjoint_master_sound_set3`,
    `torus_separated_bvh_master_sound_set3`), **coaxial nested** cylinders
    (`cyl_coaxial_nested_dual_partition_sound_set3`), and a **cylinder passing through a torus
    central hole** (`torus_hole_cylinder_disjoint_master_sound_set3`), rather than general transverse
    intersecting curved Booleans; (b) `torus_hole_cylinder_disjoint_master_sound_set3` discharges
    boundary disjointness via the exact quartic central-hole inequality
    (`x² + y² ≥ (R - r)² > R_cyl²`) and a single-leaf `mkSingletonBvh` (not AABB `BvhNodesBoxSound`,
    since the enclosing AABBs overlap); and (c) `cyl_coaxial_nested_dual_partition_sound_set3`
    certifies all `14` dual-partition curved UV subfaces (including the 2-loop outer+hole curved
    annulus `faceNestingValid_curved_annulus` yielding exact kept face counts `8` / `6` / `10`) and
    proves `WatertightSheets` on the exact per-op output `BRepRef` (`BA` for `.union`, `BB` for
    `.inter`, and the concrete 10-face genus-1 `hollowPipeBRepRef` with $\chi = 0$ for `.diff`;
    exact `GeomBoundary = Boundary` is proved for `BA`/`BB`, while `SetEq3 SC (RegOp op SA SB)` is
    proved for all three ops including the hollow pipe via `RaySamplesCoverSolids`). For
    `NativeBRepQuadricSsi` / `QuadricSsiMath`: (a) all `12` pure-GPR C0 checkers validate exact
    integer/combinatorial topology, surface-parameter positivity, `|tx|, |ty|, |kappa| ≤ 2^20` and
    `(tx, ty) ≠ (0, 0)` bounds, cyclic curvature-jet sector ordering, 2-chain boundary-branch &
    cyclic-cell flux parity, and 3-cell Boolean truth-table extraction fail-closed (direct callers of
    `brep_qssi_sector_jet_lt` must uphold `|tx|, |ty|, |kappa| ≤ 2^20` and `(tx, ty) ≠ (0, 0)`,
    enforced automatically inside `brep_qssi_check_one_branch_sectors` / `brep_qssi_check_edge_sectors` /
    `brep_qssi_check_all`), and direct callers of `brep_qssi_check_one_branch_sectors` must uphold
    the sector-buffer slice precondition `sectors.length ≤ qssiMaxSectors ∧ sf + sd ≤ sectors.length`
    (enforced automatically inside `brep_qssi_check_edge_sectors` / `brep_qssi_check_all`); and (b) `ALG_VANISH`/`MONOTONE` curve flags, per-sector `(tx, ty, kappa)`
    tangent/curvature-jet values, `in_a`/`in_b` 3-cell membership bits,
    `uv_curve_a`/`uv_curve_b`/`uv_loop_id` UV links, and geometric `QssiCellsDisjoint` remain
    trusted producer witnesses (no unverified C11 SSI solver sits inside the formal proof). For
    `StepRelSpec` / `NativeBRepStepVerify` / `NativeBRepStepExport`: (a) in `NativeBRepStepVerify`,
    `StepVHeaderOk` (Part 21 envelope + strict AP214 Ed.3 / AP242 schema OIDs in `flags = 1` mode,
    with legacy AP214 Ed.1 & bare-integer compat in `flags = 0` mode for `brep_profiles` legacy
    outputs), `StepVComplexSortedRange` (strict ASCII keyword ordering), `StepVAllRefsOk`
    (inductive `StepVBodyRefsOk` zero-dangling-`#ref` scan over every populated slot's
    `raw[body_st..body_en)`), and `StepVShellOk` (both Pass-0 AIC 511 face checks and Pass-1
    opposite-sense `0x00010001` edge pairing verified over the *same* deterministic
    `stepVReadRefList raw ms (slotA2 ws csId + 1)` face list, with `StepVShellMemoOk` soundness for
    shared `CLOSED_SHELL` memoization) are proved directly on `raw`; per-entity field-extraction
    invariants (`a0`/`a1`/`a2` bounds, strict closing `)` / arity checks, `CONICAL_SURFACE`
    `semi_angle < 1.57079632 < π/2`, `10^8` exponent clamp, `APD -> APPCTX`, `SDR -> PDS`,
    `ABSR -> CTX3D`, `SURF_* -> AX2 -> CP(3)`, `LINE -> CP(3) + VEC -> DIR(3)`, `StepVEdgeLoopOk`,
    `StepVFaceOk`, `StepVBwvVoidsOk` `WR5` `.F.`, `StepVRootsOk`) are verified on the Pass-1 slot
    table `ws`; (b) `StepRelSpec` (`Ref/StepRelSpec.lean`) defines the 5-layer relational
    specification `StoresBRep` with exact `CReal` analytic geometry for the 5 elementary surfaces
    (`PLANE`, `CYLINDRICAL_SURFACE`, `CONICAL_SURFACE`, `SPHERICAL_SURFACE`, `TOROIDAL_SURFACE`)
    and 3 elementary curves (`LINE`, `CIRCLE`, `ELLIPSE`), including ISO 10303-42 `first_proj_axis`
    fallback `(0, 1, 0)` when `axis ∥ (1, 0, 0)`, explicit `FACE_BOUND` / `ORIENTED_EDGE` witness
    wiring (`w.phiFb`), and cavity `ORIENTED_CLOSED_SHELL` `.F.` witness wiring (`w.phiVoid`),
    while `DEGENERATE_TOROIDAL_SURFACE`, `POLYLINE`, and B-spline/NURBS/PCURVE entities carry
    structural placeholders (positive rational weights, knot/pole arities, ASCII complex order)
    rather than full Cox–de Boor evaluation; and (c) `stepVerify_sound_watertight` states the validator's
    exact machine-checked Part-21 / AIC-511 / AIC-514 postconditions without claiming a full
    byte-to-`StoresBRep` decompiler or verifying geometric surface-curve incidence over $\mathbb{R}$.
    For `NativeBRepXformProd` / `XformProdMath`: (a) exact integer matrix entries, translations,
    and vertex coordinates are overflow-guarded to `|m_ij, tx, ty, tz, x, y, z| ≤ 2^18`, scale
    `1 ≤ s ≤ 2^18`, and plane offset `|d| ≤ 2^38` (`s = 1`) / `|d| ≤ 2^26` (`s > 1`), guaranteeing
    exact `int64` arithmetic with zero UB and failing closed (`BREP_ERR_CERT_FAIL = 6` /
    `BREP_ERR_CAPACITY = 5`) on non-orthogonal, singular, overflow, or undersized-buffer inputs;
    (b) `brep_xform_produce_{shell,linear_array,polar_array}` verify input half-edge watertightness
    and transform vertices, outward planes, `TopoName` lineage tags (`instance_id`, `src_face_id`,
    `mirror_flip`), and half-edge topology (reversing half-edge cycles on `det = -s^3` mirrors);
    and (c) live C11 dispatch (`brep_xform_prod_live.inc`) routes eligible rational (`deg = 1`)
    pure-planar shells within integer bounds through verified x86-64 `leanqbe_brep_xform_*`
    machine code (and live-certifies rational curved mirror matrices), falling back cleanly to the
    unverified C11 `brep_profiles` engine for `deg > 1` cyclotomic fields or out-of-range inputs.
    For `NativeBRepProfileProd` / `ProfileProdMath`: (1) `prof_live_x64_produce_{extrude,revolve}`
    executes live fail-closed shadow-production + watertightness gating on x86-64 silicon whenever
    normalized profiles fit `|coord| ≤ 2^18`, `lcm_den ≤ 2^18`, `t_den ≤ 16384`, `M ≤ 65536`, and
    non-pole-to-pole revolve arcs, while unverified C11 `brep_profiles_{extrude,revolve}.inc` builds
    the general-frame `BrepNumField` `BrepShell`; (2) `brep_prof_check_loop_2d` skips pure-integer
    shoelace winding sign when `has_arc = true` (arc winding is normalized in `prof_normalize_loops`),
    and `brep_prof_check_seg_2d` requires `r ≥ 0`, `cx ≥ 0` for revolve arcs, and rejects single
    `180°` pole-to-pole arcs (`x0 = x1 = 0`); (3) lower-level exported helpers carry
    `ProfLoopWf`/`ProfInputWf`/`ProfRevolveParamsWf` caller preconditions, while top-level
    producers/checkers validate fail-closed; (4) `prof_revolve_euler_offaxis_{360,partial}` apply
    to off-axis (`r > 0`) profiles (consecutive `r = 0` axis segments in `360°` revolve emit an
    unreferenced interior axis vertex while half-edge watertightness still holds by
    `prof_revolve_watertight`); and (5) `prof_live_x64_produce_{extrude,revolve}` records live calls
    in atomic counters (`brep_profile_prod_get_x64_stats`), while `BrepX64CallStats.profile_prod_calls`
    is populated when calling `brep_profile_prod_{extrude,revolve,check_watertight}_x64(ctx, ...)`
    with non-NULL `ctx`.

### B. Unverified C11 Geometric Producer & Driver (`runtime/brep_exact_core.{h,c}`, `runtime/brep_profiles.{h,c}`, `runtime/brep_minkowski.{h,c}`, `runtime/brep_hlr.{h,c}`, `runtime/brep_freeform.{h,c}`)
- `runtime/brep_exact_core.c` is an **unverified** GMP-free C11 solid-modeling engine (exact $\mathbb{Q}(\theta)$
  up to degree `16` via `BREP_NF_PRIMITIVE = 6` with inline `c[4]` + heap `c_ext`, arbitrary-precision
  `minpoly_bi`, and D5 dynamic splitting in `nfe_inv`/`nfe_div`/`nfe_sgn`, plus SSI, UV arrangement,
  coplanar sub-face merging, triangulation, STEP AP214 export, and witness producer) that compiles
  cleanly under `-std=c11 -Wall -Wextra -Werror` and is stress-tested by `Query/test/test_nf_primitive.c`
  (`147/147` PASS under both `-O3` and `-O2 -fsanitize=address,undefined` with `detect_leaks=1`).
- `runtime/brep_profiles.{h,c}` (`brep_profiles_{extrude,revolve,xform,polar}.inc`) is an **unverified** clean-room
  C11 profile & transform producer adding mixed line + `EntityArc2D` multi-loop planar extrusion, general
  polygon/arc `GroupLathe` ($360^\circ$) and partial-angle `GroupRevolve` (covering planes, cylinders, cones,
  spheres, and tori), native `GroupLinearArray`, arbitrary-$n$ exact cyclotomic `GroupPolarArray` over
  `BREP_NF_PRIMITIVE` ($\mathbb{Q}(\tan(\pi/q))$ up to degree `16`, e.g. $n = 3, 4, 5, 6, 7, 8, 9, 10, 12, \dots$),
  arbitrary-plane Householder `GroupMirror` (`det = -1` with right-handed frame and half-edge/loop orientation
  restoration across all 6 surface kinds), pole-free Cayley / rational stereographic non-90° circular-arc
  snapping (`brep_prof_snap_arc_cayley_f64`, `brep_prof_snap_arc_anchored_start_f64`, `brep_prof_sew_loop_segments`,
  keeping arbitrary 30°/37°/45°/48°/60°/62° circular arcs in pure $\mathbb{Q}$ `deg = 1` with radial-consistency,
  non-collapse, and bounded-drift fail-closed guards; mathematical soundness proved in `Proofs/CayleyArcSnapMath.lean`),
  and complete ISO 10303-214 AP214 STEP root export
  (`brep_export_step_ap214`). Every produced shell and Boolean passes live verified x86-64 checks
  (`brep_check_sheet_topo`, `brep_check_mesh_watertight`, `brep_cert_check`).
- `runtime/brep_minkowski.{h,c}` (`brep_minkowski_{poly,round,ops,step}.inc`) is an **unverified** clean-room
  C11 exact algebraic Minkowski engine implementing convex/non-convex polyhedral Minkowski sums ($A \oplus B$),
  exact sphere rounding / dilation ($A \oplus B_r$: rounded boxes, capsules in $\mathbb{Q}/\mathbb{Q}(\sqrt{d})/\mathbb{Q}(\sqrt{d_1}+\sqrt{d_2})$,
  prisms, toroidal-rim cylinders, non-convex L-brackets), exact duality erosion ($A \ominus B_r$), morphological
  opening (exact $(A \ominus B_r) \oplus B_r$ on convex boxes/cylinders/spheres/prisms and certified maximal-box
  cover opening on rectilinear non-convex polyhedra, fail-closed otherwise), morphological closing (exact concave
  filleting on convex solids and single/disjoint convex axis-box notches such as L-brackets, U-channels, and 3D
  corner pockets, fail-closed on non-convex connected notches), combined outer-envelope round + notch fillet,
  thin-wall shelling (closed cavities, open-top trays, pierced ports; fail-closed on degenerate wall thickness),
  ball-mill swept cuts, and OCCT 7.9 / FreeCAD 1.1.3-compliant AP214 STEP export (`BRepCheck=OK` + `BOPCheck=OK`
  across 21/21 models at `MaxTol = 1.00e-07`). All topology, watertightness, positive-volume, and Boolean steps
  are checked fail-closed by live verified LeanQbe x86-64 machine code.
- `runtime/brep_hlr.{h,c}` (`brep_hlr_{geom,silh,vis}.inc`) is an **unverified** clean-room pure-C11,
  zero-OCCT analytical 2D Hidden-Line Removal (HLR) & silhouette/occluding-contour projector over
  `BrepShell` (drop-in replacement for OCCT `HLRBRep_Algo` in Dune 3D `SolidModel::export_projections`).
  It extracts sharp B-Rep crease edges and exact analytical silhouette loci ($n(u,v)\cdot N = 0$) for
  cylinders, cones, spheres, tori (axial, equatorial across all minor-arc quadrants, and oblique explicit
  $\psi(\phi)$ branches with trim-boundary bisection), and hyperboloids (with exact $v \in \{0,1\}$ &
  trim-boundary bisection) clipped against exact face UV trim loops without `ElCLib::AdjustPeriodic`
  $+2\pi$ periodic sliver wrapping or collapsed micro-arc full-circle wraparound, splits projected
  `LINE`/`ARC`/`ELLIPSE`/`POLYLINE` curves at exact 2D intersections, classifies visibility in a single
  ray-cast pass via local dihedral self-occlusion + analytical 3D ray-surface intersection (including exact
  quartic ray-torus double-root factoring and camera-offset-invariant depth bounds), computes exact
  Green's-theorem 2D projected silhouette areas (with nested-hole subtraction and adaptive thin-wall interior
  probing), and exports standalone SVG (`31/31` PASS in `test/brep_hlr_test.c`, including all `14/14`
  `T60–T62` periodic-sliver cases at max `rel_err = 3.50e-09` with `0` wrapped periodic arcs, plus 6
  adversarial edge-case regressions and `0` ASan/UBSan/LSan findings). While the C11 2D curve
  extraction, ray-casting, & SVG projection pipeline remains unverified C11 (no C0/x86-64 HLR
  certificate checker yet), the exact 3D hidden-line visibility semantics (`HlrVisible2D`), order-key
  ray-box exclusion (`ivBox3_ray_disjoint`), and pure-Lean BVH visibility / interior-witness occlusion
  bridges (`hlr_bvh_ray_disjoint_implies_visible`, `hlr_witness_hit_implies_occluded`,
  `hlr_ivbox_witness_implies_occluded`) are formally proved in `Ref/SuperpowersSet3.lean` and
  `Proofs/SuperpowersSet3.lean`, and all input 3D Boolean solids remain checked live by
  `brep_cert_check`.
- `runtime/brep_freeform.{h,c}` (`brep_freeform_{core,step,local,r01,pipe,loft_bez}.inc`) is an **unverified**
  clean-room pure-C11, zero-OCCT freeform & feature solid-modeling library covering all five remaining Dune 3D
  ops: (1) `brep_chamfer_edges` (`GroupChamfer`: symmetric/asymmetric planar edge chamfers, connected chains,
  concave gussets, exact 3-edge planar corner bevel triangles, and clearance-ray narrow-gap tool clamping),
  (2) `brep_fillet_edges` / `brep_fillet_nonconvex_notch` / `brep_fillet_r01_setback_box` /
  `brep_fillet_variable_canal_box` (`GroupFillet`: single/chain cylindrical fillets with perpendicular-exit
  cutters, 3-edge equal-radius spherical corner blends, `M14d` non-convex connected-notch concave fillets,
  `R01` unequal-radius setback bicubic `(3,3)` vertex blends with exact $G^1$ boundary tangency to the three
  adjacent cylinders and $C^0$ interior radial spoke seams meeting at the apex, and variable-radius
  rolling-ball canal fillets), (3) `brep_pipe_sweep_mitered` & `brep_pipe_sweep_cubic_rail` (`GroupPipe`:
  exact pure-$\mathbb{Q}$ ray-plane mitered planar/non-planar peaked-roof sweeps & closed frames, plus smooth
  3D cubic-rail Bishop RMF $\mathrm{SO}(3,\mathbb{Q})$ rational Bézier sweeps), (4) `brep_loft_profiles_shell`
  & `brep_loft_profiles_smooth` (`GroupLoft`: collinear-free Boolean-ready ruled/transition `BrepShell` lofts
  and smooth $C^2$/Hermite rational Bézier lofts including `R04` with cyclic untwisting alignment and strict
  section monotonicity/positivity guards), and (5) `brep_extrude_bezier2d_freeform` &
  `brep_extrude_bezier2d_shell` (`EntityBezier2D`: mixed `LINE`+`ARC`+cubic `BEZIER2D` multi-loop extrusions
  with strict contour closure validation, hole & downstream Boolean cut support). Every produced `BrepShell`
  and `BrepFreeformSolid` is verified fail-closed by live kernel-verified x86-64 checkers (`brep_cert_check`,
  `leanqbe_brep_check_sheet_topo`, `brep_x64_verify_mesh_out_watertight`, and `NativeBRepBezierCert` under
  `-DBREP_LINK_VERIFIED_X64_CERTS`), plus FreeCAD 1.1.3 / OCCT 7.9.2 AP214 STEP validation (`34/34`
  unit/regression PASS, `25/25` FreeCAD `BRepCheck=OK` + `BOPCheck=OK` at `MaxTol = 1.00e-07`, `0`
  ASan/UBSan/LSan findings).
  *`NativeBRepBezierCert` runtime coverage & range caveats:* `brep_freeform_solid_verify_x64` never silently
  skips non-positive weights, non-finite coordinates, or out-of-bounds indices (all fail closed with
  `BREP_ERR_CERT_FAIL`). Every cubic (`deg == 3`) curve and every `BREP_FF_PATCH_BEZIER` surface patch
  (`(deg_u+1)*(deg_v+1)` control net) is checked live via `leanqbe_brep_bezier_check_ctrl_net_box` against an
  **independent** verified mesh AABB (shifted to the solid's integer origin, with exact pure-$\mathbb{Q}$
  cleared-denominator integers when LCMs fit `w <= 2^20`, `|wx|,|wy|,|wz| <= 2^30`, or bounded integer
  fixed-point scaling otherwise), plus independent curve-endpoint, curve-midpoint, and patch-evaluation
  consistency checks. Exact `leanqbe_brep_bezier_check_de_casteljau_mid` (requiring exact cleared integers
  `|c| <= 2^20`, `w <= 2^20`) and `leanqbe_brep_bezier_check_c1_join` (requiring exact cleared integers
  `|c| <= 2^14`, `w <= 2^14`, exercised on adjacent $C^2$/cubic rail & loft seam pairs) run whenever the
  exact rational control net satisfies those integer bounds; linear/quadratic (`deg <= 2`) edges and
  out-of-range fractional curves still undergo full fail-closed positivity, endpoint, midpoint, and
  independent AABB verification.
- When linked with `-DBREP_LINK_VERIFIED_X64` (default in `Query/python/_build.py` on `x86_64`) against
  the kernel-verified `.S`/`.o` objects emitted on demand by `scripts/EmitBRepAsm.lean`,
  `runtime/brep_exact_core.c`, `Query/runtime/constraints_solve.c` (`constraints_solve_verified_x64.inc`),
  `Query/python/pybrep_bridge.c`, `Query/runtime/flint_solve*.c` (inside symbol-isolated `libflint_valid_range.a`
  when `--rur-nfp-obj` is linked), and the CAD adapters invoke the **kernel-verified LeanQbe x86-64 machine code
  live** for Tier-0 filters, Mode B 2-ULP guards, Cond 1–5 proof-carrying Boolean certification, UV arrangement
  checks, mesh watertightness & export-loop checks, TNP lineage/bsearch (`41/43` distinct verified
  `NativeBRepPureGprFull` symbols), 2D exact constraint solving & Sturm/bisection (`NativeConstraintsSolve`),
  canonical AP214 STEP validation/emission (`NativeBRepStepExport`), `#validMap2D` cover certification
  (`NativeValidMap2DCert`), `SLVS1`/`SLVS2` Krawczyk constraint certification (`NativeSlvs1Krawczyk` + live `System::Solve()` `NativeSlvs2Krawczyk` hook in SolveSpace & Zero-OCCT Dune 3D via unverified C++17 serializer `adapters/solvespace/slvs2_solve_cert.{hpp,cpp}`), and RUR root / D5
  number-field sign verification (`NativeBRepRurNfp`). In addition, `NativeBRepExactRat` (`21` symbols),
  the `19/19` Phase-2 Superpowers symbols (`NativeBRep{Minkowski,Profiles,Bezier}Cert`, also emitted directly by
  `scripts/EmitBRepAsm.lean`), the `11/11` Phase-3b `NativeBRepDcel2D` symbols (`EmitBRepCertsAsm.lean --target dcel2d_cert`),
  the `22/22` Phase-3d `NativeCad2DCert` symbols (`--target cad2d_cert`), the `10/10` Phase-5a `NativeBRepBsp3D`
  public API symbols (`--target bsp3d`, `12` verified functions total), and the `12/12` Phase-5b
  `NativeBRepQuadricSsi` symbols (`scripts/EmitQuadricSsiAsm.lean`) are exercised live on silicon by
  `test/verified_exact_rat_test.c`, `test/verified_superpowers_certs_test.c` (`45/45` PASS, `-Wall -Wextra -Werror`
  + ASan/UBSan/LSan), `test/verified_dcel2d_test.c` (`33/33` PASS), `Query/test/verified_cad2d_test.c` (`78/78` PASS),
  `test/verified_bsp3d_test.c` (`175/175` PASS under `-O3` & ASan/UBSan/LSan, including `1,331/1,331` chained
  CSG oracle checks and full leaf-tree/`INT64_MIN`/`UINT64_MAX`/grazing-face adversarial coverage), and
  `test/verified_quadric_ssi_test.c` (`42/42` PASS under `-O3` & ASan/UBSan/LSan, covering Steinmetz
  cylinder–cylinder, Viviani cylinder–sphere figure-8, cylinder–cone, sphere–torus genus-1, and 20 adversarial
  boundary/overflow/smuggling probes); the unverified
  `brep_minkowski.c`, `brep_profiles.c`, `brep_freeform.c`, and SolveSpace `R05–R08` drivers continue to verify
  every produced shell live through `NativeBRepPureGprFull` (plus `NativeBRepBezierCert` in `brep_freeform.c`).
  Inside `brep_cert_check` (`runtime/brep_cert_live_{bridge,alg,alg_cross,uv,bvh,rays}.inc`), every output face's
  2D UV trim-loop arrangement is checked live via `leanqbe_brep_dcel2d_check_all` (when linked with
  `-DBREP_LINK_VERIFIED_X64_DCEL2D` / `-DBREP_LINK_VERIFIED_X64_CERTS`, with exact pure-C11 parity fallback
  matching `Src/Dcel2DCert.lean` when unlinked — never a no-op stub), `2k`-ray CCW cyclic star pinch
  non-crossing (accepting valid tangent kiss pinches like `T54`/`T56` while rejecting self-crossing bowties),
  exact `BrepNumField` / `BrepRealAlg` `LINE` X/T-crossing & overlap rejection over arbitrary `nf->deg >= 1`
  (zero floating-point tolerances), exact Sylvester-resultant + Sturm + open-subinterval crossing/tangency
  certification on `BREP_UV_SEG_ALG` pairs (`runtime/brep_cert_live_{alg,alg_cross}.inc`, closing R182-P1-2
  and R184 P0-1..P0-4: fail-closed `lc_v` vertical-pole rejection, IFT horizontal-slab box tracking across
  `disc_v` fibers, full shared-curve mixed u/v overlap partitioning, exact `p2_eval_u_nf` & `dF/du`-certified
  local-extremum / tangency checks over arbitrary `Q(theta)`), exact `nfe` shoelace & extreme-point ALG loop
  orientation, and zero-tolerance `ra_cmp` half-open ray-winding outer/hole nesting (covering pure-LINE,
  u-mono, v-mono, and mixed u+v `ALG` loops) to truthfully populate `uv_loops_ok` and `no_cross_ok`. Every
  face's BVH AABB across all 6 surface kinds (Plane, Cylinder, Cone, Sphere, Torus, Hyperboloid — with exact
  `lc_v`/`disc_v`/Sylvester-resultant + Sturm `[0, 1]^2` UV domain and planar 6-half-space `f->bbox`
  certification over the entire real arc parameter range for every `BREP_UV_SEG_ALG`, closing R182-P1-1 and
  R184 P0-1) plus rational Bézier patches (`brep_live_verify_bezier_patch_bvh`) is checked live via exact
  outward-rounded `BrepFb64` / $\mathbb{Q}(\theta)$ `nfe_cmp` enclosure and
  `leanqbe_brep_bezier_check_ctrl_net_box` (`NativeBRepBezierCert`, backed mathematically by
  `Proofs/LiveUvBvhBridge.lean`, `17/17` `#assert_std3`, `audit_axioms --strict-std3 bad=0`, exercised live
  on silicon by `test/verified_live_uv_bvh_test.c`, `52/52` PASS under `-O3` and ASan+UBSan+LSan
  `detect_leaks=1`).
- **Track G6 — Verified `±εn` Face-Side Witnesses (`RaySamplesCoverSolids`), Live Pure-Planar `NativeBRepBsp3D` CSG Fast-Path, & SolveSpace AP214 STEP Export**:
  - *G6a (`Proofs/RaySamplesBridge.lean` + `runtime/brep_cert_live_rays.inc`):* Zero-Mathlib (`42/42`
    `#assert_std3`, `16/16` registered headlines verified `audit_axioms --strict-std3 bad=0`) Lean bridge
    proving path-connected invariance across boundary-free components via `CReal` Dedekind bisection
    (`continuousPath3_avoids_boundary_invariant`, `plPath3_avoids_boundary_invariant`), non-phantom boundary
    crossing from strict `±εn` sign transition (`faceSideStrictTransition_crosses_boundary`), mechanical
    discharge of `MasterSoundness.RaySamplesCoverSolids` (`face_side_witnesses_discharge_raySamplesCoverSolids`
    and `setEq3_regOp_of_face_side_witnesses`), planar `PointInFace` `±εn` and polyhedral `Bsp3D` open-cell
    convexity bridges (`planar_pointInFace_interior_witness_sides`, `bsp3d_face_side_witnesses_discharge_setEq3`),
    and end-to-end `MasterSoundness` corollaries (`dual_partition_setEq3_of_face_side_witnesses`,
    `disjoint_boolean_setEq3_of_face_side_witnesses`). Live inside `brep_cert_check`, `brep_cert_live_rays.inc`
    extracts an exact interior UV witness on every face of `shC` (and validates strict interiority of every
    `sw->wit_u/wit_v` and bounds of every origin/sheet face index fail-closed on active sub-faces of
    `shA`/`shB`), evaluates exact surface points and outward normals, adapts exact rational `±2^{-k}·n` steps
    (down to `2^{-90}` for thin walls & `±1e-14` micro-gaps), classifies both sides via exact
    `brep_point_in_solid` (routing bounded polyhedral solids through live `leanqbe_brep_bsp3d_point_in_tree`),
    enforces strict outward sign transition on `shC` (rejecting inverted normals and phantom internal walls
    fail-closed), and batches all witness points through verified `leanqbe_brep_check_ray_samples_all`.
  - *G6b (`runtime/brep_bsp3d_proto.h` + `runtime/brep_bsp3d_fastpath.inc` + `scripts/EmitBRepAsm.lean`):*
    `brep_boolean_exec` routes eligible pure-planar rational (`nf->deg == 1`) polyhedral solids within
    `NativeBRepBsp3D`'s verified overflow bounds (`|a,b,c,x,y,z| ≤ 2^18`, `|d| ≤ 2^38`) directly through
    live kernel-verified SysV x86-64 `NativeBRepBsp3D` (`leanqbe_brep_bsp3d_{check_tree_wf,boolean_merge,
    prune_inplace,check_poly_wf,classify_poly,filter_faces,point_in_tree}`, tracked via `x64_stats.bsp3d_calls`
    and `BREP_X64_MOD_BSP3D`), decomposing convex/concave/multi-hole planar polygons via exact rational hole
    bridging & ear-clipping, building certified bounded exact integer BSP trees (verifying both the extreme
    ray at infinity and an explicit exterior AABB probe return `OUT`, rejecting inverted-shell complement trees
    fail-closed), executing linear-space Boolean merge, and emitting watertight shells with full exact witnesses
    verified by `brep_cert_check == BREP_OK` (`test/verified_g6_bsp3d_rays_test.c`: `34/34` PASS under `-O3` &
    ASan+UBSan+LSan; `15/15` FreeCAD 1.1.3 OCCT `BRepCheck=OK + BOPCheck=OK` at `MaxTol = 1.00e-07`). Also
    upgrades `Bsp3DMath.lean` to eliminate `CReal.pow` so `bspApplyOp_toSet3` and `bsp3dMerge_toSet3_exact`
    pass `audit_axioms --strict-std3 bad=0`.
  - *SolveSpace AP214 STEP Export:* `brep_export_step_ap214` now lives in `brep_exact_core.c` (with exact
    3-point `CIRCLE` recognition in `brep_export_step`), and `adapters/solvespace/cag_bridge.cpp`
    (`CagExportToStep`) exports directly via `brep_export_step_ap214`.
- **Phase 6 Wave P6-3 — Live End-to-End Verified STEP v2 (`NativeBRepStepExport` v2 + `NativeBRepStepVerify --strict`)**:
  - *Runtime ABI & Live Bridge (`runtime/brep_step_v2_proto.h` + `runtime/brep_step_v2_live.inc`, `+0` `.lean` modules):*
    Exposes strong/weak LP64 `_Static_assert`-locked linkage (`-DBREP_LINK_VERIFIED_X64_STEP_V2` strong,
    `-DBREP_LINK_VERIFIED_X64` weak fallback) for all `13` `NativeBRepStepExport` v2 and `8` `NativeBRepStepVerify`
    SysV x86-64 symbols, tracked in `BrepX64CallStats` (`step_export_v2_calls`, `step_verify_x64_calls`,
    `BREP_X64_MOD_STEP_EXPORT_V2`, `BREP_X64_MOD_STEP_VERIFY`). Eligible polyhedral/planar shells export directly
    through live verified x86-64 `NativeBRepStepExport` v2 (AP214 Ed.3 `flags=0` and AP242 `flags=1`, exact
    GCD-reduced micron edge/plane frames); curved quadric, hyperboloid (`SURFACE_OF_REVOLUTION`), irrational,
    and sub-micron shells use the hardened strict Part 21:2002 C11 emitter (`brep_fmt_step_real`: locale-safe
    `,`->`.` normalization, mandatory `.`, uppercase `E`, `-0.0 -> 0.`, finite check — closing the bare-integer
    `err=111` gap across `brep_profiles`; `brep_export_step_*` emits one `MANIFOLD_SOLID_BREP` per closed sheet,
    while hollow `BREP_WITH_VOIDS` cavities with AIC 514 `WR5` `ORIENTED_CLOSED_SHELL .F.` are emitted by
    `brep_minkowski_export_step_{ap214,ap242}`).
    **Every** STEP export across `brep_exact_core`, `brep_profiles`, `brep_minkowski`, `brep_freeform`, SolveSpace
    (`CagExportToStep{,Ap242}`), Zero-OCCT Dune 3D (`export_step{,_ap242}`), FreeCAD (`fc_export_step{,_ap242}`,
    `fc_verify_step_file_x64`), and `pybrep_query` / CAD Studio (`schema=ap214|ap242`, `X-Step-Verified-X64`,
    `X-Step-Export-V2-Used`, `active_mask=255` across `8/8` verified images) is self-verified in memory / on disk
    by live verified x86-64 `NativeBRepStepVerify --strict` (`flags=1`), failing closed on any conformance violation
    (`test/verified_step_v2_e2e_test.c`: `75/75` PASS under `-O3` & ASan+UBSan+LSan, `18/18` FreeCAD 1.1.3
    `BRepCheck=OK + BOPCheck=OK` at `MaxTol=1.00e-07`, `7/7` adversarial tamper rejections with exact error codes,
    `LC_NUMERIC=de_DE.utf8` comma-locale & OOB/corrupt-loop fail-closed regressions, and `64/64` weak-link fallback
    PASS with `0` NULL-pointer crashes).
- **Phase 6 Wave P6-4 — Live Verified Exact Polyhedral Minkowski, Chamfer & Shelling Producer (`NativeBRepMinkowskiProd`)**:
  - *Runtime ABI & Live Bridge (`runtime/brep_minkowski_prod_proto.h` + `runtime/brep_minkowski_prod_live.inc`):*
    Exposes strong/weak LP64 `_Static_assert`-locked linkage (`-DBREP_LINK_VERIFIED_X64_MINKP` strong,
    `-DBREP_LINK_VERIFIED_X64` weak fallback) for all `14` `NativeBRepMinkowskiProd` SysV x86-64 symbols,
    tracked in `BrepX64CallStats` (`mink_prod_calls`, `BREP_X64_MOD_MINK_PROD = 12`, fn IDs `69..73`). Routes exact
    rectilinear `L∞` box dilation (`A ⊕ [-r,r]³`), `L∞`/`L1` convex half-space erosion (`A ⊖ B_r`), exact integer
    edge/corner polyhedral chamfering (`brep_minkowski_chamfer_{box_i64,poly}`), and closed/open-top hollow-box
    shelling + cavity-separation certification LIVE through verified x86-64 `leanqbe_brep_minkp_*`, seamlessly
    falling back for spherical-corner rounding or out-of-range inputs (`test/verified_minkowski_prod_test.c`:
    `8/8` PASS across all `14/14` exported symbols cross-checked on 3D grids against live verified `NativeBRepBsp3D`
    under `-O3 -Werror` & ASan+UBSan+LSan; `test/brep_minkowski_test.c`: `42/42` PASS live with `mink_prod_calls=47`
    under `-O3` & ASan+UBSan+LSan + `42/42` weak-link fallback PASS + `29/29` FreeCAD 1.1.3 / OCCT 7.9 AP214 STEP
    `BRepCheck=OK + BOPCheck=OK` at `MaxTol=1.00e-07`, `RelErr <= 4.33e-15` on `M15–M20b` and `<= 1.51e-09` across
    all `29` STEP models).
  - *Scope & Trust-Boundary note:* `NativeBRepMinkowskiProd` formally verifies all `14` pure-GPR half-space
    offset, chamfer bevel-plane, `Bsp3D` tree construction (erosion, rectilinear/outer dilation, chamfer, linear-space
    $O(k)$ shelling), and cavity-separation checks over bounded integer inputs (`|a,b,c,x,y,z,r| <= 2^18`,
    `|d| <= 2^38`). Note that `brep_minkp_make_{edge,corner}_chamfer_plane` verify non-zero bounded positive-weight
    bevel/clip plane combinations and strict clipping of the common plane-intersection locus (`setback > 0`),
    leaving geometric adjacency selection of input face planes to the C11 caller. The unverified C11 bridge
    (`runtime/brep_minkowski_prod_live.inc`) handles exact 128-bit Cramer triple-plane vertex materialization,
    convex-hull `BrepSolid` face construction, and fallback spherical Minkowski rounding outside the exact
    rectilinear/polyhedral domain.
- **Track T1 — Arbitrary-Precision Total Polyhedral B-Rep Boolean Producer (`NativeBRepPolyBoolTotal`)**:
  - *Verified Dual-Arch Kernel (`Ref/PolyBoolTotal`, `Src/PolyBoolTotal`, `Spec/PolyBoolTotal`, `Proofs/PolyBoolTotal{Math,CoreWp,GeomWp,ShWp,SplitWp,Wp}`, `{Amd64,Arm64}/NativeBRepPolyBoolTotal`, `scripts/EmitPolyBoolTotalAsm.lean`):*
    `22` pure-GPR Extended C0 functions (`15` exported public API symbols + `7` internal helpers, `0` floats / externs / malloc / rodata, `<= std3`, `0 sorry`, `9,046 B` SysV x86-64 & AAPCS64 Arm64, `0` relocations; `43/43` headlines verified `audit_axioms --strict-std3 bad=0` + `100%` in-file `#assert_std3` including both `*Real`). Eliminates the fixed-width `2^18` coordinate cap and `SPLIT_NEEDED` C11 polygon-splitting handoff via arbitrary-precision base-`2^32` homogeneous multi-limb points/planes, exact homogeneous Sutherland-Hodgman splitting, iterative BSP face filtering, directed-edge coplanar seam cancellation, exact radial dihedral `(BWD, next CCW FWD)` non-manifold pinch-edge pairing, and cellular multi-shell extraction.
  - *Runtime ABI & Live Bridge (`runtime/brep_poly_bool_total_proto.h` + `runtime/brep_poly_bool_total_live.inc`, wired into `runtime/brep_exact_core.{h,c}` right after `brep_boolean_try_bsp3d_fastpath` and `shell_build_topology_ctx`):*
    Exposes strong/weak LP64 `_Static_assert`-locked linkage (`-DBREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL` strong, `-DBREP_LINK_VERIFIED_X64` weak fallback) tracked in `BrepX64CallStats.pbt_calls` (`sizeof = 128`, `offsetof = 120`, `BREP_X64_MOD_POLY_BOOL_TOTAL = 13`, synced in `verified_brep_api.py`). Routes arbitrary-precision `> 2^18` / huge-denominator rational polyhedral Booleans live through `NativeBRepPolyBoolTotal` with exact pre-flight positive-volume & post-BSP exteriority/boundary-agreement checks (rejecting inverted input shells fail-closed with `0` `pbt_calls`), bounded capacity-doubling retry (`1x..8x`) on `BREP_ERR_CAPACITY`, Eberly descending-`u_max` hole bridging, live `cancel_coplanar_seams` certification, and live `pair_pinch_edge` + `extract_cellular_shells` multi-shell topology sewing (`test/verified_poly_bool_total_test.c`: `4,343` standalone checks + `4,573` live runtime `R1–R12` checks with `15,890` live `pbt_calls` across scale-`10^12`, `10^9`-denominator, `10^{-9}` sliver, `S = 2^66` 3-limb chained 4-step oblique cuts, edge-pinch & vertex-pinch 2-shell unions with `0` cross-shell twins, hollow void, unsorted 2-hole plate, inverted-shell fail-closed guard, and coplanar `child_pos` exact UV area conservation under `-O3 -Werror`, `ASan+UBSan+LSan`, and weak-link fallback; `9/9` FreeCAD 1.1.3 / OCCT 7.9 AP214 STEP models passing `BRepCheck=OK` at `MaxTol = 1.00e-07`, `BOPCheck=OK` on all `7/7` single-solid models and per-solid `BOPCheck=OK` on both 2-solid kissing-pinch compounds).
  - *Scope & Trust-Boundary note:* `NativeBRepPolyBoolTotal` formally verifies all `22` pure-GPR arbitrary-precision BigInt arithmetic, homogeneous plane evaluation (`eval_plane_hom`, `plane_dot_sgn`), exact homogeneous edge-plane intersection (`hom_edge_isect`), total Sutherland-Hodgman polygon splitting (`sh_split_poly_hom`), flat BSP well-formedness & iterative face filtering (`check_bsp_wf`, `filter_poly_in_bsp`), coplanar directed-edge seam cancellation (`cancel_coplanar_seams`), exact radial dihedral `(BWD, next CCW FWD)` pinch-edge pairing (`dihedral_lt`, `pair_pinch_edge`), and watertight cellular multi-shell extraction (`extract_cellular_shells`) kernels, together with the math soundness theorems in `PolyBoolTotalMath.lean`. The unverified C11 bridge (`runtime/brep_poly_bool_total_live.inc`) handles `BrepBigRat` <-> `BrepPbtArena` marshaling, Eberly descending-`u_max` hole bridging and 2D ear-clipping triangulation, recursive BSP tree construction (`pbt_live_build_bsp_rec`, independently cross-checked for exteriority and input boundary agreement), exact UV plane-inverse lifting, `BrepSubFaceWit` witness emission (dual-subtree clipped and fail-closed on probe/push error), and `BrepShell` reassembly.
- **Track T2b — Conditional Geometric Totality for Analytic CAD Solids (`NativeBRepAnalyticTotal`)**:
  - *Verified Dual-Arch Kernel (`Ref/AnalyticTotal`, `Src/AnalyticTotal`, `Spec/AnalyticTotal`, `Proofs/AnalyticTotal{Math,CoreWp,Wp}`, `{Amd64,Arm64}/NativeBRepAnalyticTotal`, `scripts/EmitAnalyticTotalAsm.lean`):*
    `17` pure-GPR Extended C0 functions (`16` exported public API symbols + `1` internal helper `check_cell_signs`, `0` floats / externs / malloc / rodata, `<= std3`, `0 sorry`, `5,661 B` SysV x86-64 + `4,288 B` AAPCS64 Arm64, `0` relocations; `36/36` headlines verified `audit_axioms --strict-std3 bad=0` + `120/120` in-file `#assert_std3` covering `100%` of public declarations including both `*Real`). Strictly generalizes 2nd-order `QuadricSsi` curvature jets to arbitrary-order (`jet_ord <= 8`) Taylor/Puiseux contact-jet ordering (`atotal_jet_lt_generalizes_qssi`, `atotal_jet_order_higher_separates`), verifies exact 3D Collins CAD cylindrical cell stacks & adjacencies, computes Requicha `cl(int(RawOp op A B))` regularization eliminating zero-measure tangency curves/isolated points/internal osculating membranes (`atotal_regularize_kills_zero_measure_artifacts`), extracts flux-cancelling 2-chain boundaries (`atotal_extract_boundary_flux_cancel`), decomposes `2k`-sheet non-manifold cellular pinch curves into exact involutive manifold twins (`atotal_branch_even_parity`, `atotal_pinch_twins_involution`), verifies arbitrary-valence (`d >= 3`) vertex-star link-sphere balance (`atotal_triple_vertex_star_balanced`), and establishes conditional geometric totality over `Set3` (`analyticTotal_conditional_totality_set3`) for analytic CAD solids (planes, cylinders, cones, spheres, tori; freeform NURBS/bicubic patches remain on verified soundness + certified adaptive refinement).
  - *Runtime ABI & Live Bridge (`runtime/brep_analytic_total_proto.h` + `runtime/brep_analytic_total_live.inc`, wired into `runtime/brep_exact_core.{h,c}`, `adapters/{dune3d,solvespace,freecad}`, & `Query/python/_build.py`):*
    Exposes strong/weak LP64 `_Static_assert`-locked linkage (`-DBREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL` strong, weak fallback to exact C11 parity reference) for all `16` standalone `brep_atotal_*_live` entrypoints tracked in `BrepX64CallStats.analytic_total_calls` (`sizeof = 144`, `offsetof = 136`, `BREP_X64_MOD_ANALYTIC_TOTAL = 15`, `BREP_X64_FN_ATOTAL_* = 77..92`, `BREP_X64_FN_TOTAL = 93`, synced in `verified_brep_api.py`). End-to-end 3D Collins CAD stack projection inside `brep_boolean_exec` is a follow-up integration step; in `test/verified_analytic_total_e2e_test.c`, the `16` standalone `brep_atotal_*_live` entrypoints are exercised live on synthetic multi-branch/pinch/triple-vertex 3D CAD scenes (`atotal=301`, `461/461 PASS` strong-linked x86-64 under `-O3 -Werror` and `ASan+UBSan+LSan` with `0` leaks/UB; `428/428 PASS` unlinked weak-link C11 parity under `-O3 -Werror` and `ASan+UBSan+LSan`, `atotal=0`), while the `5` concrete analytic STEP benchmarks currently exercise existing `brep_boolean_exec` (`atotal=0`) and are verified in FreeCAD 1.1.3 / OCCT 7.9 (`t2b_tangent_spheres_union`, `t2b_nested_sphere_cavity`, `t2b_sphere_minus_cyl_coax`, `t2b_viviani_sphere_minus_cyl`, `t2b_torus_minus_sphere`: `BRepCheck=OK` on `5/5`, `BOPCheck=OK` + `MaxTol = 1.00e-07` + `RelErr <= 4.35e-13` on all `3` single-solid exact-curve models, per-solid `BOPCheck=OK` + `MaxTol = 1.00e-07` + `RelErr = 3.29e-13` on the 2-solid kissing tangent spheres union compound, and `MaxTol = 1.55e-02` + `RelErr = 4.11e-04` with `BOPCheck` skipped — fails `GeomAbs_C0` / `InvalidCurveOnSurface` due to degree-1 polyline SSI export — on `t2b_viviani_sphere_minus_cyl`).
  - *Scope & Trust-Boundary note:* `NativeBRepAnalyticTotal` formally verifies all `17` pure-GPR C0 kernels over exact bounded integer contact jets (`|tx, ty, jet_c[k]| <= 2^20`, `(tx, ty) ≠ (0, 0)`, `1 <= jet_ord <= 8`) and exact combinatorial/interval 3D Collins CAD cell-stack, regularization, boundary-extraction, `2k`-sheet pinch-twin decomposition, and high-valence vertex-star link-sphere balance structures, together with the `Set3` soundness & conditional totality theorems in `AnalyticTotalMath.lean`. Freeform NURBS/bicubic patches are explicitly outside Track `T2b`'s analytic degree-`<= 4` scope. The unverified C11 producer/bridge supplies the 3D CAD algebraic cell-stack projection, per-cell `sigma_a`/`sigma_b` sign tables, local Taylor/Puiseux contact-jet coefficients `(tx, ty, jet_c[0..7])`, geometric cell-disjointness/sign-invariance (`AtotalCad3DSemantic`), and output `BrepShell` materialization (capacity exhaustion fails closed with `BREP_ERR_CAPACITY = 5`; any invariant violation fails closed with `BREP_ERR_CERT_FAIL = 6`).
- **Track T2a (Phase 6 Wave P6-5) — Exact Plane/Quadric/Torus SSI Curve-Graph & 3-Cell Analytic CSG Producer (`NativeBRepQuadricCsgProd`)**:
  - *Verified Dual-Arch Kernel (`Ref/QuadricCsgProd`, `Src/QuadricCsgProd`, `Spec/QuadricCsgProd`, `Proofs/QuadricCsgProd{Math,CoreWp,SsiWp,CellsWp,Wp}`, `{Amd64,Arm64}/NativeBRepQuadricCsgProd`, `scripts/EmitQuadricCsgProdAsm.lean`):*
    `24` pure-GPR Extended C0 functions (`13` exported public C API symbols + `11` internal helpers, `0` floats / externs / malloc / rodata, `<= std3`, `0 sorry`, `12,943 B` SysV x86-64 + `8,776 B` AAPCS64 Arm64, `0` relocations; `46/46` headlines verified `audit_axioms --strict-std3 bad=0` + `100%` in-file `#assert_std3` including both `*Real`). Directly evaluates exact zero-`sqrt` polynomial signs & outward gradients across all `5` analytic surface kinds (including degree-`4` non-spindle tori in single-word `int64` with zero overflow for `|coord, R, r| <= 8192`), classifies all `15` unordered plane/quadric/torus SSI pairs with exact conic coefficients & discriminants, sorts branch sector rings by exact cyclic + curvature-jet order, produces `UNION`/`INTERSECTION`/`DIFFERENCE` 3-cell truth tables, compacts surviving boundary faces while cancelling internal walls, decomposes `2k`-sheet non-manifold cellular pinches into disjoint manifold twin pairs, and self-certifies `QssiAllOk` by construction.
  - *Runtime ABI & Live Bridge (`runtime/brep_quadric_csg_prod_proto.h` + `runtime/brep_quadric_csg_prod_live.inc`, wired into `runtime/brep_exact_core.{h,c}`, `adapters/{dune3d,solvespace,freecad}`, & `Query/python/_build.py`):*
    Exposes strong/weak LP64 `_Static_assert`-locked linkage (`-DBREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD` strong, weak fallback to exact UBSan-clean C11 parity mirror) for all `13` `brep_qcsg_live_*` entrypoints plus load-bearing curved-pair pruning and witness verification (`qcsg_live_classify_and_verify_curved_pair`) inside `brep_boolean_exec`, tracked in `BrepX64CallStats.qcsg_prod_calls` + `fn_mask_hi` (`sizeof = 160`, `offsetof(qcsg_prod_calls) = 144`, `offsetof(fn_mask_hi) = 152`, `BREP_X64_MOD_QUADRIC_CSG_PROD = 16`, `BREP_X64_FN_QCSG_* = 93..105`, `BREP_X64_FN_TOTAL = 106`, synced byte-for-byte in `verified_brep_api.py`). Tested end-to-end by `test/verified_quadric_csg_prod_e2e_test.c` (`241/241 PASS` strong-linked verified x86-64 silicon with `--step-dir`, `distinct=13/106`, `qcsgp=528`, `pruned=16` live concentric cyl-cyl pairs pruned where Tier-0 IA cannot; `232/232 PASS` strong-linked ASan+UBSan+LSan; `231/231 PASS` weak-unlinked C11 parity under both `-O3 -Werror` and ASan+UBSan+LSan with `qcsgp=0`, `pruned=16`), plus `4/4` FreeCAD 1.1.3 / OCCT 7.9 strict AP214 STEP models (`t2a_box_minus_cyl`, `t2a_cyl_minus_cyl_coax`, `t2a_sph_minus_cyl_coax`, `t2a_sph_union_sph`) passing `BRepCheck=OK + BOPCheck=OK` at `MaxTol = 1.00e-07` and `RelErr <= 2.06e-12`.
  - *Scope & Trust-Boundary note:* `NativeBRepQuadricCsgProd` formally verifies all `24` pure-GPR C0 kernels over cleared-denominator bounded integer analytic descriptors (`|cx,cy,cz,x,y,z,R,r| <= 2^13`, plane axes `|a| <= 64`, plane `|d| <= 2^28`, quadric axes `|a| <= 32`, torus unit axis `||a||² = 1` & non-spindle `0 < r < R`, sector jets `|tx,ty,kappa| <= 2^20` with `(tx,ty) ≠ (0,0)`), proving exact `CReal³` sign/gradient/point-in-solid/conic/disjointness/Set3/watertightness/`QssiAllOk` soundness in `QuadricCsgProdMath.lean`. `brep_qcsg_sector_jet_cmp` validates `|tx,ty,kappa| <= 2^20` and `(tx,ty) ≠ (0,0)` fail-closed itself, returning `BREP_QCSG_EVAL_ERR = 2` on invalid jets or NULL inputs (matching the bounds enforced inside `sort_branch_sectors`, `decompose_cellular_shells`, `verify_branch_ring`, and `verify_produced_graph`). Within `brep_boolean_exec`, `qcsg_live_classify_and_verify_curved_pair` is load-bearing on eligible rational (`deg = 1`) curved analytic pairs: it prunes verified `BREP_QCSG_SSI_EMPTY` face pairs in-place from `cand_pairs` (backed by `qcsg_classify_ssi_empty_disjoint`) and fails closed (`BREP_ERR_CERT_FAIL`) if `classify_*` disagrees or any rational face `wit_pt3` fails `eval_surf_sign == 0`, while the surrounding unverified C11 UV arrangement engine (`boolean_process_side`) handles general `Q(theta)` extension fields, arbitrary-precision coordinates outside the `2^13` integer window, and output `BrepShell` reassembly (capacity exhaustion fails closed with `BREP_ERR_CAPACITY = 5`; any invariant violation fails closed with `BREP_ERR_CERT_FAIL = 6`).
- **Stage V2 — Unified Arena-Backed Verified Exact Algebraic Number & Polynomial Runtime Engine (`NativeBRepVKernelAlg`)**:
  - *Verified Dual-Arch Kernel (`Ref/VKernelAlg`, `Src/VKernelAlg{Header,}`, `Spec/VKernelAlg`, `Proofs/VKernelAlg*`, `{Amd64,Arm64}/NativeBRepVKernelAlg`, `scripts/EmitVKernelAlgAsm.lean`):*
    `51` pure-GPR Extended C0 functions (`24` exported public C API symbols + `27` internal helpers, `0` floats / externs / malloc / rodata / exits, `<= std3`, `0 sorry`, `33,796 B` SysV x86-64 + `26,532 B` AAPCS64 Arm64, `0` relocations; `65/65` headlines verified `audit_axioms --strict-std3 bad=0` + `100%` in-file `#assert_std3` across all `Proofs/` & both `*Real`). Provides arbitrary-precision base-`2^32` `VkBigInt`, certified dyadic ball polynomial sign filtering (`ball_eval_poly1`), exact `ℤ[x]` Sturm real-root isolation & `VkAlgReal` comparison/refinement, exact bivariate `ℤ[u][v]` Bareiss+Newton Sylvester `Res_v`/`Disc_v`, exact algebraic curve half-space & disjointness certification, and exact cyclotomic `Q(cos 2π/n)` minimal polynomial & isolating brackets (`3 <= n <= 32`) in caller-supplied flat arenas.
  - *Standalone Verified Silicon E2E (`runtime/brep_vkernel_alg_proto.h` + `test/verified_vkernel_alg_e2e_test.c`, wired in `test/run_tests.sh` section `2l`):*
    LP64 `_Static_assert`-locked ABI across all `12` structs and `24` exported `leanqbe_brep_vkalg_*` symbols. Links **zero** `brep_exact_core.c` (`450/450` PASS live on x86-64 silicon under both `-std=c11 -O3 -Wall -Wextra -Werror` and `-O2 -g -fsanitize=address,undefined` with `ASAN_OPTIONS=detect_leaks=1`), exercising `> 2^128` multi-limb `VkBigInt` ops, dyadic ball filter sign/escalation on `x^2 - 2`, Wilkinson degree-`6` & Mignotte `x^5 - (100x - 1)^2` Sturm root counts, `VkAlgReal` comparison & 32-step refinement (`< 10^{-9}`), intersecting/disjoint circle `Res_v`/`Disc_v`, all `4` Track `G6`/Audit `R182` exploit curves (vertical pole, bulging arc escaping `[0,1]^2`, squared curve, steep `10^{11}(2u^2-1)^2` irrational tangency at `u = sqrt(2)/2`), exact cyclotomic `Q(cos 2π/n)` frames for all `n = 3..32`, and adversarial fail-closed `NULL`/overflow/capacity-exhaustion probes.
  - *Scope & Trust-Boundary note:* `NativeBRepVKernelAlg` is a standalone, self-contained verified algebraic runtime library ready for Stages V3–V4 integration (not yet replacing C11 `brep_cert_live_alg*.inc` / `brep_profiles_polar.inc` inside `brep_exact_core.c`). All `51` functions verify memory safety, normalization, fail-closed bounds (`deg <= 32` univariate, `deg_u, deg_v <= 12` bivariate, `3 <= n <= 32` cyclotomic, caller arena/scratch capacity checks returning `BREP_ERR_CAPACITY = 5` / `BREP_ERR_DEGENERATE = 3` / `BREP_ERR_CERT_FAIL = 6`), and exact mathematical soundness theorems over `CReal` in `VKernelAlgMath{Base,}.lean`; direct callers must uphold non-aliasing preconditions on output buffers and supply valid `BrepVkAlgArena`/`BrepVkAlgScratch` capacities per `Spec/VKernelAlg.lean`.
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

- `Ref/`, `Src/`, `Spec/`, `Proofs/`: Formally verified LeanQbe Extended C0 kernel & proofs (`78` core + `10` `NumFieldPrim` + `19` Phase-2 Superpowers + `11` Phase-3b `Dcel2DCert` + `23` Phase-3a `QqbarGeom` + `12` Phase-5a `Bsp3D` + `12` Phase-5b `QuadricSsiCert` + `17` `XformProd` + `17` `MinkowskiProd` + `21` `ProfileProd` + `22` `PolyBoolTotal` + `17` `AnalyticTotal` + `24` `QuadricCsgProd` + `51` `VKernelAlg` + `33` `StepExport` + `31` `StepVerify` = **`398` verified Extended C0 fns across `28` `BRep/Src` modules**, plus combined `349`-fn `RurNfpMod`/`RurNfpUnit` and pure-math `CayleyArcSnapMath`, `SuperpowersSet3`, `LiveUvBvhBridge`, `RaySamplesBridge`, `StepRelSpecMath`, & `CurvedBridge{Stereo,Cyl,CylSphere,Torus}`).
- `Build/`, `Amd64/`, `Arm64/`: Strategy-A / Prefix-Reuse Strategy-A+ co-located dual-arch `Realization byteSem` targets & lifted soundness (`NativeBRep{PureGprFull,ExactRat,StepExport,StepVerify,MinkowskiCert,MinkowskiProd,ProfilesCert,ProfileProd,XformProd,BezierCert,Dcel2D,Bsp3D,PolyBoolTotal,QuadricSsi,QuadricCsgProd,AnalyticTotal,VKernelAlg,RurNfp}`, `NativeValidMap2DCert`).
- `Hub.lean`: Subsystem hub (auto-synced by `scripts/sync_hubs.py`).
- `runtime/`: Clean-room C11 engine (`brep_exact_core.{h,c}`, `brep_bsp3d_proto.h`, `brep_bsp3d_fastpath.inc`, `brep_poly_bool_total_proto.h`, `brep_poly_bool_total_live.inc`, `brep_analytic_total_proto.h`, `brep_analytic_total_live.inc`, `brep_quadric_csg_prod_proto.h`, `brep_quadric_csg_prod_live.inc`, `brep_vkernel_alg_proto.h`, `brep_cert_live_{bridge,alg,alg_cross,uv,bvh,rays}.inc`, `brep_tier0_proto.h`, `brep_superpowers_certs_proto.h`), exact profile/revolve/array/polar/mirror producer (`brep_profiles.{h,c}`, `brep_profiles_{extrude,revolve,xform,polar}.inc`), exact Minkowski rounding/filleting/chamfer/shelling producer (`brep_minkowski.{h,c}`, `brep_minkowski_{poly,round,ops,step}.inc`, `brep_minkowski_prod_{proto.h,live.inc}`), native analytical 2D HLR projector (`brep_hlr.{h,c}`, `brep_hlr_{geom,silh,vis}.inc`), pure-C11 freeform/feature solid-modeling producer (`brep_freeform.{h,c}`, `brep_freeform_{core,step,local,r01,pipe,loft_bez}.inc`), and `Makefile`.
- `adapters/solvespace/`: SolveSpace GTK3 GUI + `solvespace-cli` + localhost WebGL `.slvs` Studio + live verified `SLVS2` `System::Solve()` hook (`cag_bridge.{h,cpp}`, `cag_sketch_*`, `slvs2_solve_cert.{hpp,cpp}`, `test_slvs2_solve_hook.cpp`, `studio/`, `solvespace_verified_brep.patch`, `build_solvespace.sh`, `Makefile`).
- `adapters/dune3d/`: **100% OpenCASCADE-free** Dune 3D GTK4 `SolidModelVerified` + live verified `SLVS2` `3rd_party/solvespace` solver hook (`solid_model_verified.{hpp,cpp}`, `verified_brep/`, 9-file `dune3d_verified_brep.patch`, `build_dune3d.sh`, `Makefile` — zero `libTK*`/`libocct*` linked, `61` verified x86-64 symbols!).
- `adapters/freecad/`: FreeCAD 1.1.3 Workbench + OCCT 7.9.2 head-to-head A/B suite (`freecad_verified_brep.{hpp,cpp}`, `fc_c_api.{hpp,cpp}`, `Mod/VerifiedBRep/`, `occt_ab_visual_bench.cpp`, `render_occt_visual_report.py`, `build_freecad.sh`, `Makefile`).
- `test/`: Live silicon unit tests (`verified_pure_gpr_full_test.c`, `verified_exact_rat_test.c`, `verified_superpowers_certs_test.c`, `verified_dcel2d_test.c`, `verified_bsp3d_test.c`, `verified_poly_bool_total_test.c`, `verified_quadric_ssi_test.c`, `verified_quadric_csg_prod_e2e_test.c`, `verified_analytic_total_e2e_test.c`, `verified_vkernel_alg_e2e_test.c`, `verified_minkowski_prod_test.c`, `verified_live_uv_bvh_test.c`, `verified_g6_bsp3d_rays_test.c`), `oss_corpus/` (25-model real-world OSS CAD corpus & onboarding CLI), `t25_mt_stress.c`, `brep_profiles_test.c`, `brep_minkowski_test.c`, `brep_hlr_test.c`, `brep_freeform_test.c`, `brep_4part_assembly_test.c` (40-feature 4-part 3D-printed assembly benchmark), `verify_minkowski_freecad.py`, `solvespace_r05_r08_test.cpp`, `srf_ab_benchmark.cpp`, `dune3d_verified_bench.cpp`, `freecad_adapter_test.cpp`, `brep_visual_dump.h`, `render_visual_report.py`, and standalone `run_tests.sh`.

### Licensing Boundaries (Zero GPLv3 Upstream Source Vendored)

| Scope | License | Notes |
| :--- | :--- | :--- |
| Verified LeanQbe kernel, `runtime/`, `test/`, & clean-room bridges | **Apache-2.0** | Zero SolveSpace, Dune 3D, FreeCAD, or OCCT source vendored. |
| `adapters/solvespace/solvespace_verified_brep.patch` | **GPL-3.0-or-later** | Minimal diff against pinned upstream SolveSpace commit `01c8e8832613d4ab7574dd0628e64bd4512e4d55`; fetched or pointed at locally via `SOLVESPACE_DIR` at build time. |
| `adapters/dune3d/dune3d_verified_brep.patch` | **GPL-3.0-or-later** | Minimal 9-file zero-OCCT + `SLVS2` solver hook diff (~11.0 KiB) against pinned upstream Dune 3D commit `8f740a5e87e36f5bf8fe68d38216506c0feec7f1`; fetched or pointed at locally via `DUNE3D_DIR` at build time. |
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

### Meson (`>= 1.3.0`) for Dune 3D (Debian `rodete` / Older Distros)
Install Meson in one line via either an isolated `venv` (auto-detected by `build_dune3d.sh`) or a
zero-`pip` pure-Python checkout:
```bash
# Option A: isolated Python venv
python3 -m venv ~/.local/share/meson-venv && ~/.local/share/meson-venv/bin/pip install 'meson>=1.3.0'

# Option B: pure-Python clone (zero pip needed; pass MESON_CMD="python3 /tmp/meson_tool/meson.py")
git clone --depth 1 --branch 1.7.2 https://github.com/mesonbuild/meson.git /tmp/meson_tool
```

---

## 4. Interactive CAD Build & Usage Guide (All 3 Desktop CAD Apps)

Every build script emits both verified x86-64 `.o` files on demand via `scripts/EmitBRepAsm.lean`
(or reuses pre-emitted objects when `X64_OBJ_DIR=/path/to/objs` is set) and builds strictly outside
the git tree under `/tmp/`.

### 4.1 SolveSpace (GTK3 GUI + `solvespace-cli` + Localhost WebGL `.slvs` Studio)
See `adapters/solvespace/README.md` for full options.
```bash
# Clone pinned upstream SolveSpace (or reuse SOLVESPACE_DIR=...), patch, and build via CMake + Ninja
bash LeanQbe/T/Examples/BRep/adapters/solvespace/build_solvespace.sh

# Launch interactive GTK3 SolveSpace GUI with verified exact B-Rep enabled (toggle to 0 for upstream)
SOLVESPACE_VERIFIED_BREP=1 /tmp/leanqbe_solvespace_build/solvespace_src/build/bin/solvespace

# Headless CLI regeneration & watertight STL/STEP export
SOLVESPACE_VERIFIED_BREP=1 /tmp/leanqbe_solvespace_build/solvespace_src/build/bin/solvespace-cli \
  export-mesh --output /tmp/out.stl /path/to/model.slvs

# Launch interactive localhost WebGL .slvs Studio (http://127.0.0.1:8765)
python3 LeanQbe/T/Examples/BRep/adapters/solvespace/studio/slvs_web_studio.py \
  --port 8765 --build-dir /tmp/leanqbe_solvespace_build
```

### 4.2 Dune 3D (100% Zero-OpenCASCADE GTK4 Desktop Binary)
See `adapters/dune3d/README.md` for full options, zero-OCCT `ldd`/`readelf -d` verification, and honest fail-closed `STEPImporter` status.
```bash
# Clone pinned upstream Dune 3D (or reuse DUNE3D_DIR=...), patch, and build via Meson + Ninja (0 OCCT!)
bash LeanQbe/T/Examples/BRep/adapters/dune3d/build_dune3d.sh

# Launch zero-OCCT interactive GTK4 Dune 3D GUI backed solely by SolidModelVerified
/tmp/leanqbe_dune3d_build/dune3d_src/build/dune3d

# Run real .d3ddoc E2E suite (Tests 1-20: Extrude, Lathe, Revolve, Arrays, Mirror, Booleans,
# GroupChamfer, GroupFillet, GroupPipe, GroupLoft, EntityBezier2D, native HLR SVG/DXF, 4-part
# multi-body STEP, plus live verified SLVS2 System::solve() algebraic/angular/cyclic-coincident checks)
/tmp/leanqbe_dune3d_build/dune3d_src/build/dune3d_verified_doc_test /tmp/leanqbe_dune3d_build/test_out
```

### 4.3 FreeCAD 1.1.3 Workbench & Real OpenCASCADE 7.9.2 (`libTKBO`) Head-to-Head A/B
See `adapters/freecad/README.md` for full workbench commands and OCCT failure analysis.
```bash
# Build libverified_brep_fc.so + occt_ab_visual_bench and run freecadcmd + 16-case OCCT A/B suite
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh --test

# Launch FreeCAD 1.1.3 GUI with VerifiedBRepWorkbench loaded (isolated, zero ~/.local edits)
VERIFIED_BREP_FC_LIB=/tmp/leanqbe_brep_freecad_build/libverified_brep_fc.so \
  /usr/bin/freecad -M LeanQbe/T/Examples/BRep/adapters/freecad/Mod

# Or install permanently into ~/.local/share/FreeCAD/Mod/VerifiedBRep
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh --install-user

# Render side-by-side OCCT 7.9.2 vs. Verified Exact B-Rep visual gallery (16 PNGs + index.html)
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh \
  --render /tmp/leanqbe_brep_freecad_build/visual_report
```

---

## 5. Verified Standalone Benchmarks & Visual Suite

### Emit Verified x86-64 Assembly on Demand (from Repo Root)
```bash
# Emit all 10 core/Query/Superpowers verified SysV x86-64 images directly into $X64_OBJ_DIR (0 relocations)
X64_OBJ_DIR=/tmp/leanqbe_brep_x64
lake env lean --run scripts/EmitBRepAsm.lean --target all --out-dir "$X64_OBJ_DIR" --stats

# Or emit individual images on demand:
lake env lean --run scripts/EmitBRepAsm.lean --target pure_gpr_full --out "$X64_OBJ_DIR/verified_brep_pure_gpr_full_x64.S"
lake env lean --run scripts/EmitBRepAsm.lean --target rur_nfp --out "$X64_OBJ_DIR/verified_brep_rur_nfp_x64.S"
lake env lean --run scripts/EmitBRepCertsAsm.lean --target dcel2d_cert --out "$X64_OBJ_DIR/verified_brep_dcel2d_x64.S"
lake env lean --run scripts/EmitBRepCertsAsm.lean --target cad2d_cert --out "$X64_OBJ_DIR/verified_cad2d_x64.S"
lake env lean --run scripts/EmitBRepCertsAsm.lean --target bsp3d --out "$X64_OBJ_DIR/verified_brep_bsp3d_x64.S"
# Emit verified 3D Quadric/Torus SSI curve-graph certifier image (12 exported symbols, 3,862 B, 0 relocations):
lake env lean --run scripts/EmitQuadricSsiAsm.lean --out "$X64_OBJ_DIR/verified_brep_quadric_ssi_x64.S" --stats
# Emit verified SLVS2 transcendental Krawczyk image (6 exported symbols, 16,343 B, 0 relocations):
lake env lean --run scripts/EmitSlvs2Asm.lean --out "$X64_OBJ_DIR/verified_slvs2_krawczyk_x64.S"
# Emit verified .step-on-disk validator (8 symbols, 20,230 B) & STEP exporter v2 (13 symbols, 12,992 B, 0 relocations):
lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_verify --out "$X64_OBJ_DIR/verified_brep_step_verify_x64.S"
lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_export --out "$X64_OBJ_DIR/verified_brep_step_export_x64.S"
# Emit verified Phase-6 P6-1 exact rigid/mirror/linear-array/polar-array B-Rep producer (11 exported symbols / 17 fns, 9,981 B, 0 relocations):
lake env lean --run scripts/EmitXformProdAsm.lean --out "$X64_OBJ_DIR/verified_brep_xform_prod_x64.S" --stats
# Emit verified Phase-6 P6-4 exact polyhedral Minkowski/Chamfer/Shelling producer (14 symbols / 17 fns, 6,966 B, 0 relocations):
lake env lean --run scripts/EmitMinkowskiProdAsm.lean --out "$X64_OBJ_DIR/verified_brep_minkowski_prod_x64.S" --stats
```

### Run Standalone Verified Silicon + FreeCAD Adapter + `T25` 8-Thread Stress Suite
```bash
bash LeanQbe/T/Examples/BRep/test/run_tests.sh
```

### Run Full Multi-CAD Suite + Headless Visual Report (`73` Cases)
```bash
SOLVESPACE_DIR=/path/to/solvespace DUNE3D_DIR=/path/to/dune3d \
  bash LeanQbe/T/Examples/BRep/test/run_tests.sh --render /tmp/brep_visual_report
```
When `SOLVESPACE_DIR` and/or `DUNE3D_DIR` are provided, `run_tests.sh` automatically compiles and runs
the head-to-head SolveSpace (`srf_ab_benchmark`) and Dune 3D (`dune3d_verified_bench`) suites linked
live against the kernel-verified x86-64 object files. Passing `--render [out_dir]` emits headless
Z-buffered Phong visual-inspection PNGs, contact sheets, and `index.html` across all 73 CAD tests
(`0` overhead when omitted).

### Headline Benchmark & Live Integration Summary

| CAD System / Suite | Pass Rate | Speed & Highlights (Live Verified x86-64) |
| :--- | :--- | :--- |
| **SolveSpace** (Torture A/B, `R05–R08`/`R03`, Live `SLVS2` Solver Hook, & GUI/CLI/Studio) | **`51 / 51`** vs upstream `33 / 51`; **`27 / 27`** unified `R05–R08` (`59/59` `R06–R08`); **`9 / 9`** FreeCAD STEP `BRepCheck=OK`; **`12 / 12`** upstream + **`5 / 5`** regression `.slvs` PASS; **`33 / 33`** `test_slvs2_solve_hook` PASS (`C`, `de_DE.utf8`, & Valgrind) | `7/12` upstream + `4/4` algebraic regression `.slvs` execute `VERIFIED (CERT OK)` (`3.3x–45.8x` faster); `R03` transcendental helix fails closed (`[X]` badge); live `SLVS2` `System::Solve()` hook certifies algebraic, `ANGLE`/`EQUAL_LINE_ARC_LEN`, crank-slider (`~135 us/check`), four-bar, and real `.slvs` (`17/17`, `~62 us/check`) while catching wrong-root, sub-eps substitution desync, trivial/cyclic redundant `EQ_SUBSTITUTED`, dead-center fold (`SLVS1_ERR_RANK`), `asin(1)` (`SLVS1_ERR_DOMAIN`), oversized `m > n`, and unsupported ops fail-closed (`LEANQBE_SLVS2_STRICT=1`); live drag median `20.67 ms`. |
| **Dune 3D** (100% Zero-OCCT `SolidModelVerified` + Live `SLVS2` Solver Hook + `.d3ddoc`) | **`20 / 20`** standalone (`D01–D20`) + **`97 / 97`** real `.d3ddoc` E2E PASS (`C`, `de_DE.utf8`, & `LEANQBE_SLVS2_STRICT=1`) + **`27 / 27`** FreeCAD 1.1.3 strict STEP (`BRepCheck=OK` + `BOPCheck=OK`) | **ZERO OpenCASCADE** (`ldd` & `readelf -d`: `0` `libTK*`/`libocct*` on both `dune3d` and `dune3d_verified_doc_test`; **`61`** live verified SysV x86-64 symbols = `55` `leanqbe_brep_*` + `6` `leanqbe_slvs2_*`); live `SLVS2` `System::solve()` certification on Tests `1–19` (`74` `OK_KRAWCZYK`, `0` rejections) + Test `20` algebraic (`~40 us`), angular `ConstraintLinesAngle` crank-slider (`~170 us`, `trig=1`, `STRICT=1`), and cyclic-coincident P0-1 rejection; sole native zero-OCCT backend across all 12 `SolidModel::create` features + native `brep_hlr` SVG/DXF + AP214 STEP (`48,905+` live verified x86-64 calls). |
| **FreeCAD 1.1.3 & OCCT 7.9.2** (`libTKBO` A/B) | **`10 / 10`** adapter + live `freecadcmd`/GUI/TNP/`.FCStd` PASS; **`16 / 16`** vs OCCT `7.9.2` **`13 / 16`** | **`2.00x` faster overall** (`858 ms` vs `1,718 ms`; up to `57.9x` on `T33a`, `17.3x` on `T43`); catches real OCCT 7.9.2 topological failures on `T12+`, `T13`, and `T40b`; live x86-64 `toponame_bsearch` survives upstream Boss edit (`1312 -> 1328` raw faces). |
| **Verified Silicon & Geometry** (`T25`, `SuperpowersCerts`, `Dcel2D`, `Cad2D`, `Bsp3D`, `QuadricSsi`, `XformProd`, `MinkowskiProd`, `StepV2 E2E`, `brep_profiles`, `brep_minkowski`, `brep_hlr`, `brep_freeform`, `4-Part Assembly`) | **`12 / 12`** `PureGprFull` + **`6 / 6`** `ExactRat` + **`45 / 45`** `SuperpowersCerts` (`19/19` symbols) + **`33 / 33`** `Dcel2D` (`11/11` symbols) + **`78 / 78`** `Cad2D` (`22/22` symbols) + **`175 / 175`** `Bsp3D` (`10/10` public API symbols, `1,331/1,331` chained CSG oracle) + **`42 / 42`** `QuadricSsi` (`12/12` symbols: Steinmetz, Viviani figure-8, Cylinder–Cone, Sphere–Torus genus-1, + 20 adversarial) + **`17 / 17`** `XformProd` (`11/11` symbols + **`12 / 12`** FreeCAD STEP `BRepCheck=OK` + `BOPCheck=OK` at `MaxTol=1e-7`) + **`8 / 8`** `MinkowskiProd` (`14/14` symbols cross-checked with `Bsp3D`) + **`75 / 75`** `StepV2 E2E` (**`18 / 18`** AP214 Ed.3 & AP242 FreeCAD STEP `BRepCheck=OK + BOPCheck=OK` at `MaxTol=1e-7`, `7/7` tamper rejections, `de_DE.utf8` locale + corrupt/OOB regressions, `64/64` weak-link fallback) + **`8`-thread `T25`** + **`49 / 49`** `brep_profiles` + **`42 / 42`** `brep_minkowski` (**`29 / 29`** FreeCAD STEP) + **`31 / 31`** `brep_hlr` (`14/14` `T60–T62` max `rel_err = 3.50e-09`) + **`34 / 34`** `brep_freeform` (**`25 / 25`** FreeCAD STEP `BRepCheck=OK` + `BOPCheck=OK` at `MaxTol=1e-7`) + **`40 / 40`** `brep_4part_assembly_test` (**`4 / 4`** FreeCAD STEP `BRepCheck=OK` + `BOPCheck=OK` at `MaxTol=1e-7`) | `41/43` `NativeBRepPureGprFull` + `NativeBRepExactRat` + **`19/19`** `NativeBRep{Minkowski,Profiles,Bezier}Cert` + **`11/11`** `NativeBRepDcel2D` + **`22/22`** `NativeCad2DCert` + **`10/10`** `NativeBRepBsp3D` + **`12/12`** `NativeBRepQuadricSsi` + **`11/11`** `NativeBRepXformProd` + **`14/14`** `NativeBRepMinkowskiProd` + **`13/13`** `NativeBRepStepExport` v2 + **`8/8`** `NativeBRepStepVerify` symbols exercised live (`0` ASan/UBSan/TSan/LSan findings). |
