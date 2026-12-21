# Verified Exact B-Rep CAD Kernel — Historical Phases 1–6 & Legacy Runtime Notes

Companion archive linked from [`README.md`](README.md) containing the detailed
Phases 1–6 module scope/trust-boundary caveats, Tracks G2/G6/T1/T2a/T2b runtime
integration notes, and unverified C11 producer architecture preserved verbatim for
historical reference.

## 1. Phases 1–6 Module Scope & Trust-Boundary Notes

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


## 2. Unverified C11 Legacy Producers & Phases 1–6 / Tracks G2, G6, T1, T2a, T2b Bridges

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
- **Track G6 — Verified `±εn` Face-Side Witnesses (`RaySamplesCoverSolids`), Live `NativeBRepBsp3D` CSG Fast-Path, & SolveSpace STEP Export**:
  - *G6a (`Proofs/RaySamplesBridge.lean` + `runtime/brep_cert_live_rays.inc`):* Zero-Mathlib (`42/42` `#assert_std3`, `16/16` `audit_axioms --strict-std3 bad=0`) bridge discharging `MasterSoundness.RaySamplesCoverSolids` (`face_side_witnesses_discharge_raySamplesCoverSolids`, `setEq3_regOp_of_face_side_witnesses`, `bsp3d_face_side_witnesses_discharge_setEq3`). Live inside `brep_cert_check`, extracts interior UV witnesses on every face of `shC` (validating `sw->wit_u/wit_v` & face bounds fail-closed), adapts exact rational `±2^{-k}·n` steps (down to `2^{-90}`), classifies via `brep_point_in_solid` / `leanqbe_brep_bsp3d_point_in_tree`, enforces strict outward sign transitions, and batches through `leanqbe_brep_check_ray_samples_all`.
  - *G6b (`runtime/brep_bsp3d_{proto.h,fastpath.inc}`):* `brep_boolean_exec` routes eligible planar rational (`nf->deg == 1`, `|a,b,c,x,y,z| ≤ 2^18`, `|d| ≤ 2^38`) polyhedra through live `NativeBRepBsp3D` (`test/verified_g6_bsp3d_rays_test.c`: `34/34` PASS `-O3` & ASan+UBSan+LSan; `15/15` FreeCAD OCCT `BRepCheck=OK + BOPCheck=OK` at `MaxTol = 1.00e-07`). `brep_export_step_ap214` lives in `brep_exact_core.c` and drives SolveSpace `CagExportToStep`.
- **Phase 6 Wave P6-3 — Live Verified STEP v2 (`NativeBRepStepExport` v2 + `NativeBRepStepVerify --strict`)**:
  - *Runtime ABI (`runtime/brep_step_v2_{proto.h,live.inc}`):* Strong/weak LP64 `_Static_assert`-locked linkage (`-DBREP_LINK_VERIFIED_X64_STEP_V2`) for all `13` export + `8` verify symbols. Eligible planar shells export through `NativeBRepStepExport` v2 (AP214 Ed.3 / AP242); curved/irrational shells use hardened Part 21:2002 C11 `brep_fmt_step_real`. **Every** STEP export across runtime, SolveSpace, Dune 3D, FreeCAD, and `pybrep_query` is self-verified fail-closed by live `NativeBRepStepVerify --strict` (`flags=1`; `test/verified_step_v2_e2e_test.c`: `75/75` PASS `-O3` & ASan+UBSan+LSan, `18/18` FreeCAD `BRepCheck=OK + BOPCheck=OK` at `MaxTol=1.00e-07`, `7/7` tamper rejections, `64/64` weak-link PASS).
- **Phase 6 Wave P6-4 — Live Verified Polyhedral Minkowski, Chamfer & Shelling (`NativeBRepMinkowskiProd`)**:
  - *Runtime ABI (`runtime/brep_minkowski_prod_{proto.h,live.inc}`):* Strong/weak LP64 linkage (`-DBREP_LINK_VERIFIED_X64_MINKP`) for all `14` symbols (`mink_prod_calls`, `BREP_X64_MOD_MINK_PROD = 12`). Routes `L∞` box dilation, `L∞`/`L1` convex erosion, integer edge/corner chamfers, and hollow-box shelling live through `leanqbe_brep_minkp_*`, falling back for spherical rounding (`verified_minkowski_prod_test.c`: `8/8` PASS; `brep_minkowski_test.c`: `42/42` PASS live & weak-link; `29/29` FreeCAD `BRepCheck=OK + BOPCheck=OK` at `MaxTol=1.00e-07`).
  - *Scope:* Formally verifies all `14` pure-GPR offset/bevel/BSP/cavity-sep kernels for `|a,b,c,x,y,z,r| <= 2^18`, `|d| <= 2^38`; unverified C11 `brep_minkowski_prod_live.inc` handles 128-bit Cramer vertex materialization, face selection, convex-hull `BrepSolid` assembly, and spherical fallback.
- **Track T1 — Arbitrary-Precision Total Polyhedral Boolean Producer (`NativeBRepPolyBoolTotal`)**:
  - *Runtime ABI & Live Bridge (`runtime/brep_poly_bool_total_{proto.h,live.inc}`, see Section 1.A for verified `22`-fn dual-arch kernel):* Strong/weak LP64 linkage (`-DBREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL`, `BrepX64CallStats.pbt_calls`, `BREP_X64_MOD_POLY_BOOL_TOTAL = 13`). Routes arbitrary-precision `> 2^18` / huge-denominator rational polyhedra live through `NativeBRepPolyBoolTotal` with pre-flight positive-volume & post-BSP exteriority checks, `1x..8x` capacity retry, Eberly hole bridging, live `cancel_coplanar_seams`, and `pair_pinch_edge` + `extract_cellular_shells` (`test/verified_poly_bool_total_test.c`: `4,343` standalone + `4,573` live runtime `R1–R12` checks, `15,890` live `pbt_calls`, `-O3 -Werror` + `ASan+UBSan+LSan` + weak-link PASS; `9/9` FreeCAD `BRepCheck=OK` at `MaxTol = 1.00e-07`, `7/7` single-solid & per-solid 2-solid kissing-pinch `BOPCheck=OK`).
  - *Scope:* Formally verifies all `22` BigInt/homogeneous-plane/Sutherland–Hodgman/BSP-filter/seam-cancel/dihedral-pinch/cellular-shell kernels + `PolyBoolTotalMath.lean`; unverified C11 `brep_poly_bool_total_live.inc` handles marshaling, hole bridging/ear-clipping, BSP construction, UV lifting, witness emission, and `BrepShell` reassembly.
- **Track T2b — Conditional Geometric Totality for Analytic CAD Solids (`NativeBRepAnalyticTotal`)**:
  - *Runtime ABI & Live Bridge (`runtime/brep_analytic_total_{proto.h,live.inc}`, see Section 1.A item 26 for verified `17`-fn dual-arch kernel):* Strong/weak LP64 linkage (`-DBREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL`, `analytic_total_calls`, `BREP_X64_MOD_ANALYTIC_TOTAL = 15`, `BREP_X64_FN_ATOTAL_* = 77..92`). `test/verified_analytic_total_e2e_test.c` exercises all `16` `brep_atotal_*_live` entrypoints on synthetic multi-branch/pinch/triple-vertex 3D CAD scenes (`atotal=301`, `461/461` strong / `428/428` weak PASS under `-O3 -Werror` & `ASan+UBSan+LSan`), while `5` analytic STEP benchmarks exercise `brep_boolean_exec` (`BRepCheck=OK` `5/5`, `BOPCheck=OK` on `3/3` single-solid + per-solid 2-solid tangent spheres, `BOPCheck` skipped on degree-1 polyline `t2b_viviani_sphere_minus_cyl`).
  - *Scope:* Formally verifies all `17` pure-GPR contact-jet (`|tx,ty,jet_c[k]| <= 2^20`, `1 <= jet_ord <= 8`), 3D CAD cell-stack, Requicha regularization, boundary-extraction, `2k`-sheet pinch-twin, and vertex-star balance kernels + `AnalyticTotalMath.lean` (analytic degree `<= 4`; freeform NURBS/bicubic excluded). Unverified C11 supplies 3D CAD cell projection, sign tables, contact jets, `AtotalCad3DSemantic`, and `BrepShell` materialization.
- **Track T2a (Phase 6 Wave P6-5) — Analytic SSI Curve-Graph & 3-Cell CSG Producer (`NativeBRepQuadricCsgProd`)**:
  - *Runtime ABI & Live Bridge (`runtime/brep_quadric_csg_prod_{proto.h,live.inc}`, see Section 1.A item 27 for verified `24`-fn dual-arch kernel):* Strong/weak LP64 linkage (`-DBREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD`, `qcsg_prod_calls`, `BREP_X64_MOD_QUADRIC_CSG_PROD = 16`, `BREP_X64_FN_QCSG_* = 93..105`, `BREP_X64_FN_TOTAL = 106`) plus load-bearing curved-pair pruning & witness checking (`qcsg_live_classify_and_verify_curved_pair`) inside `brep_boolean_exec`. `test/verified_quadric_csg_prod_e2e_test.c`: `241/241` PASS strong (`qcsgp=528`, `pruned=16`), `232/232` ASan+UBSan+LSan, `231/231` weak C11 parity, `4/4` FreeCAD strict AP214 STEP `BRepCheck=OK + BOPCheck=OK` at `MaxTol=1.00e-07`, `RelErr <= 2.06e-12`.
  - *Scope:* Formally verifies all `24` pure-GPR kernels over bounded integer analytic descriptors (`|cx,cy,cz,x,y,z,R,r| <= 2^13`, plane axes `|a| <= 64`, plane `|d| <= 2^28`, quadric axes `|a| <= 32`, torus unit axis `||a||² = 1` & `0 < r < R`, jets `|tx,ty,kappa| <= 2^20`, `(tx,ty) ≠ (0,0)`) + `QuadricCsgProdMath.lean`. Unverified C11 `boolean_process_side` handles general `Q(theta)` fields, coordinates outside `2^13`, and `BrepShell` reassembly.
