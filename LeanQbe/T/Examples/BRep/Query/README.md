<!--
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Constructive Algebraic B-Rep Geometry Queries (`LeanQbe/T/Examples/BRep/Query/`)

A formally specified, proof-carrying constructive geometry query language layered directly on top
of the LeanQbe Verified Exact B-Rep CAD Kernel (`LeanQbe/T/Examples/BRep/`).

Instead of fragile numeric face/edge indices (the Topological Naming Problem) or floating-point
sketch tolerances, CAD parts are expressed as **first-order PHOAS geometry queries** over exact
regularized 3D point sets (`BRep.Ref.Set3`) and exact 2D algebraic constraints, lowered directly
to standalone C11 programs that execute against exact dynamic $\mathbb{Q}(\sqrt{d})$ / biquadratic
B-Rep geometry and are **certified fail-closed** by Lean-verified x86-64 machine code and
watertight STEP AP214 / FreeCAD 1.1.3 round-trip verification.

---

## 1. Architecture Overview

```
  Lean 4 PHOAS Program (Query/Ref/{Syntax,Demos}.lean)
     │
     ├──► Tier 1: Weakest-Precondition Proofs (Query/Ref/Semantics.lean, Query/Proofs/QueryExamples.lean)
     │       4-constructor GTy, strictly-positive wp/Wp over BRep.Ref.Set3,
     │       subspace RegularizeIn / TouchSet, fail-closed uniqueness, <= std3, 0 sorry
     │
     └──► Zero-IR Direct C11 Emitter (Query/Ref/EmitC.lean + scripts/EmitBRepQueryC.lean)
             │
             ▼
          Emitted C11 Demos (demo_bracket.c, demo_flange.c, demo_kissing_pipes.c, demo_tight_clearance.c)
             │  #include "query_runtime_helpers.h"
             ├──► Exact 2D Algebraic Solver & 1D #validRange (Query/runtime/constraints_solve.{h,c})
             │       BqRat, BqPt2 in Q(sqrt d), bq_solve_2d / bq_the_point_2d, bq_valid_range_1d
             │       (optional --flint-vr: LeanQbe-verified FLINT QqbarCert + Groebner libflint_valid_range.a)
             └──► Exact Dynamic Q(sqrt d) / BIQUAD B-Rep Engine (runtime/brep_exact_core.{h,c})
                     BREP_NF_QUAD_D / BREP_NF_BIQUAD, brep_make_{box,extruded_poly_z,cyl_z,cone_z}_nf*,
                     brep_query_{extreme_planar_face,touch_line,touch_face}
             │
             ├──► Tier 3: Live Verified x86-64 Certification (verified_brep_pure_gpr_full_x64.o)
             │       brep_cert_check (Cond 1–5), brep_x64_verify_mesh_out_watertight,
             │       exact volume + exact moment-curve brep_point_in_solid probes
             │
             └──► Tier 4: Watertight ISO-10303-21 STEP AP214 + Real FreeCAD 1.1.3 / OCCT 7.9.2
                     brep_export_step + brep_verify_step_watertight (0 naked edges / 0 broken loops)
                     + /usr/bin/freecadcmd Query/test/verify_step_freecad.py
```

### Key Building Blocks

1. **First-Order PHOAS Syntax (`Query/Ref/Syntax.lean`):**
   - Strictly first-order 4-constructor type universe `GTy` (`real`, `unit`, `pair`, `set` — intentionally
     omitting `arrow` so weakest-precondition `Wp` stays strictly positive), with definitional aliases
     `gPt2`, `gPt3`, `gSet3`, `gFrame`, `gLineSeg`, and `gVecR k` (exact `k`-tuple of reals).
   - Exact algebraic scalar AST `RealExpr V` (rationals, PHOAS bindings, projections, ring ops,
     domain-guarded `sqrt`), coordinate-free 2D predicates `Pred2D V` / `Constraint2D V`
     (`lineEq`, `circleEq`, `leftOf`, `rightOf`, `between`, `sameSide`, `halfspace{Gt,Ge,Lt,Le}`),
     and v0.2 general 0-D semi-algebraic polynomial systems `PolyTerm`/`PolyExpr`/`IneqKind`/
     `SemiAlgIneq`/`PolySystem` with pure CAD combinators (`polyVar`, `polyConst`, `polyAdd`,
     `polySub`, `polyMul`, `polySq`, `distSq2D`, `distSq3D`, `tangentCircleCircleEq`,
     `orient2dPoly`, `orient3dPoly`, `inCirclePoly`, and `Pred2D` translations).
   - Core term language `GExpr V t` covering primitives (`box3`, `cylZ`, `coneZ`, `sphere`,
     `extrudePolyZ`), exact regularized CSG (`csg`, `unionAll`), fail-closed 2D and general `k`-D
     algebraic queries (`thePoint2D`, `forEachPoint2D`, `theSolve`, `forEachSolve`), topological
     contact queries (`theTouchLine`, `theTouchFace`, `topFace`), and parameterized 1D validity
     descriptors (`ValidRangeQuery`).
2. **Exact Point-Set Semantics, Weakest Preconditions, & Structural Decomposition (`Query/Ref/{Semantics,Decompose}.lean`):**
   - `Semantics.lean` interprets `GExpr` over `BRep.Ref.Set3` (Requicha regularized point sets over
     `CReal³`) with subspace regularization `RegularizeIn`, contact sets `TouchSet`, and exact
     polynomial-system evaluation `PolyExpr.eval` / `PolySystem.holds`.
   - Fail-closed `wp`/`Wp` semantics: `thePoint2D`, `theSolve`, `theTouchLine`, `theTouchFace`, and
     `topFace` require existence and uniqueness of the witness (rejecting under-constrained,
     ambiguous, or positive-dimensional configurations at the specification level); `forEachSolve`
     requires a finite `Nodup` complete solution list.
   - `Decompose.lean` (`531` LOC, `[P-Ref]`-pure) performs linear variable elimination, Kuhn
     bipartite matching, and Kosaraju SCC Dulmage–Mendelsohn block-triangular decomposition on
     `PolySystem` instances.
3. **Zero-IR Direct C11 Emission (`Query/Ref/EmitC.lean`, `Query/Ref/Demos.lean`, `scripts/EmitBRepQueryC.lean`):**
   - Lowers closed PHOAS programs directly to clean, readable `-std=c11 -Wall -Wextra -Werror` C11
     programs (`demo_bracket.c`, `demo_flange.c`, `demo_kissing_pipes.c`, `demo_tight_clearance.c`,
     plus v0.2 `theSolve`/`forEachSolve` queries via uniform pointer-stable `BqAlgPool`/`BqAlg`
     algebraic scalars) that include `query_runtime_helpers.h` and invoke the `bq_*` runtime bridge.
4. **Dynamic $\mathbb{Q}(\sqrt{d})$, Biquadratic, & Arbitrary Primitive $\mathbb{Q}(\theta)$ Runtime + Exact Geometry Queries (`runtime/brep_exact_core.{h,c}`):**
   - Extends the exact number-field kernel with arbitrary squarefree quadratic extensions
     `BREP_NF_QUAD_D` ($\mathbb{Q}(\sqrt{d})$), biquadratic composita `BREP_NF_BIQUAD`
     (`nf_init_quad_d`, `nf_init_biquad`), and arbitrary real primitive fields `BREP_NF_PRIMITIVE = 6`
     ($\mathbb{Q}[z]/(M(z))$, $\deg \le 16$, zero-overhead inline `c[4]` + heap `c_ext`, exact
     `BrepBigInt minpoly_bi[17]`, `nf_init_primitive`, `nf_clear`, `nf_d5_reduce_factor`, and D5
     dynamic splitting in `nfe_inv`/`nfe_div`/`nfe_sgn`), exact primitives over arbitrary fields
     (`brep_make_box_nf`, `brep_make_extruded_poly_z_nf`, `brep_make_cyl_z_nf_elem`,
     `brep_make_cone_z_nf_elem`), and exact topological queries (`brep_query_extreme_planar_face`,
     `brep_query_touch_line`, `brep_query_touch_face`).
5. **Exact 2D Algebraic Solver & 1D `#validRange` (`Query/runtime/constraints_solve.{h,c}`):**
   - Solves exact 2D line-line, line-circle, and circle-circle systems over $\mathbb{Q}(\sqrt{d})$
     (`BqRat`, `BqPt2`, `BqConstraint`, `bq_solve_2d`, `bq_the_point_2d`) with exact orientation /
     half-space filtering and strict fail-closed uniqueness.
   - Computes exact 1D parameter validity intervals (`BqPolyI64`, `BqInterval`, `bq_valid_range_1d`,
     `bq_intervals_snprint`) from barrier polynomial factors.
   - **Optional Verified FLINT CAS Backend (`--flint-vr` / `flint_solve.h`):**
     `Query/runtime/flint_valid_range.{h,c}`, `Query/runtime/flint_solve*.{h,c}`, and
     `Query/runtime/build_flint_vr.py` build a single symbol-isolated static archive
     `libflint_valid_range.a` from LeanQbe-verified FLINT `QqbarCert` + `Groebner` + `FmpqMat`/
     `FmpqPoly` C0 sources (`ld -r` + `objcopy --keep-global-symbols`, exporting strictly 12
     symbols in `_build.py`'s PIC archive: 4 `flint_vr_*` + 6 `flint_solve_*`/`flint_nf_*` +
     2 `brep_dm_*` (`brep_dm_solve_system`, `brep_dm_check_rur_cert_sparse`), or 10 in
     standalone `build_flint_vr.py`, with zero `bi_*`/`br_*` collision
     against `brep_exact_core.o`). Compiling with `-DBREP_QUERY_USE_FLINT_VR` routes 1D
     barrier-root isolation through verified `qqbar_roots_fmpz_poly_real_cert`; `flint_solve.h`
     additionally provides exact `nvars <= 16` `ORD_DEGREVLEX` Sugar + Gebauer–Möller Buchberger,
     fail-closed 0-D pure-power LM checking (`FLINT_SOLVE_POS_DIM`), Rouillier trace RUR with
     arbitrary multiplicities, D5 `flint_nf_join_primitive` (collapsing shared subfields up to
     deg 16), D5 `flint_nf_eval_sign`, and independent `flint_solve_check_rur_cert`.
6. **Runtime Bridge & Tier-4 STEP/FreeCAD Harness (`Query/runtime/query_runtime_helpers.h`, `Query/test/verify_step_freecad.py`):**
   - Header-only `static inline` C11 glue converting `BqRat`/`BqPt2` into dynamic `BrepNumField` /
     `BrepNfElem` coordinates, executing fail-closed `bq_csg_exec` (`brep_boolean_exec` + live
     verified x86-64 `brep_cert_check`), building coaxial countersinks (`bq_make_countersink_at`),
     and finalizing demos via `bq_finalize_demo` (live x86-64 mesh watertightness, exact volume,
     exact `brep_point_in_solid` probes, AP214 STEP export + `brep_verify_step_watertight`, and live
     x86-64 telemetry).

---

## 2. Trust Boundary

This subsystem maintains a strict, explicit separation between **formally verified Lean 4 artifacts**
and **unverified C11 emitters/producers** checked fail-closed at runtime:

### A. Formally Verified Components (`<= std3`, `0 sorry`, `0 admit`, `0 native_decide`, `0 bv_decide`, `0` Mathlib)
- **Tier-1 PHOAS Specification & Proofs:**
  - `Query/Ref/Syntax.lean`, `Query/Ref/Semantics.lean`, and `Query/Ref/Decompose.lean`: pure
    mathematical specification of `GTy`, `PolySystem`, `GExpr` (`theSolve`/`forEachSolve`),
    `RegularizeIn`, `TouchSet`, strictly-positive `wp`/`Wp` over `BRep.Ref.Set3`, and pure-Lean
    linear-elimination / Dulmage–Mendelsohn block-triangular decomposition.
  - `Query/Proofs/QueryExamples.lean` (`23/23` `#assert_std3`): end-to-end Tier-1
    weakest-precondition proofs covering all 17 v0.1 canonical demo/algebraic theorems plus 6 v0.2
    `theSolve`/`forEachSolve` monotonicity, equivalence, and fail-closed uniqueness theorems,
    audited `<= std3` with zero `sorry`.
  - `Query/Proofs/DecomposeSound.lean` (`19/19` `#assert_std3`): exact solution-set equivalence
    `decompose_sound` (`sys.holds xs ↔ decompPlanHolds (decomposeSystem sys) xs`),
    `wp_theSolve_decompose_iff`, and `wp_forEachSolve_decompose_iff` covering linear elimination
    and Dulmage–Mendelsohn block-triangular decomposition (`<= std3`, `0` `sorry`).
  - `Query/Proofs/BarrierTheory.lean` (`34/34` `#assert_std3`): constructive Sylvester–Bézout
    resultant identity (`paramResultant_bezout`), common-root separation, discriminant multiplicity
    avoidance, general `polyBoolFormula` sign invariance on barrier-free intervals, and
    unconditional `BarrierOk` for parametric linear and quadratic constraint families over `CReal`
    (`<= std3`, `0` `sorry`).
  - `Query/Ref/DemosV02.lean` & `Query/Proofs/QueryExamplesV02.lean` (`15/15` `#assert_std3`): four
    flagship v0.2 algebraic CAD demos (`truss_3radical` deg-8, `apollonius_pocket`,
    `pentagon_flange` deg-4, `tripod_boss`) with exact `CReal` uniqueness, `theSolve` soundness,
    fail-closed ambiguity rejection (`without_rpos`/`without_zpos`), and `DecomposeSound`
    instantiations (`<= std3`, `0` `sorry`).
  - `Query/Ref/ValidMap2D.lean` & `Query/Proofs/ValidMap2DProofs.lean` (`23/23` `#assert_std3`):
    2D parametric CAD validity (`#validMap2D`) via bivariate integer polynomials `BivZPoly`,
    Collins/McCallum projection (`bivLeadU`, `bivResU`, `bivDiscU`, `bivProjFactors`), constructive
    2D rectangle sign invariance, `BarrierOk2D`, cylindrical certificate soundness
    (`validMap2DCert_sound`), and end-to-end 2-parameter `pocket2DParamProg` (`<= std3`, `0` `sorry`).
  - `Query/{Src,Spec,Proofs}/ValidMap2DCert*.lean` (`10/10` `#assert_std3`, FrameCalc V2.8) +
    `Query/Proofs/ValidMap2DCertBridge.lean` (`7/7` `#assert_std3`) +
    `BRep/{Amd64,Arm64}/NativeValidMap2DCert.lean` (`#assert_std3`): pure-GPR Extended C0 2D
    cover-certificate verifier (`bq_check_vm2d_cell_bounds`, `bq_check_vm2d_fiber_partition`,
    `bq_check_vm2d_cover_all`, LP64 `_Static_assert` structs, `0` externs, `0` exits, `0` malloc)
    with closed `validMap2DCertMod_ok : ModuleOk`, `validMap2DCertUnit : QbeUnit`, host-free
    dual-arch SysV x86-64 (`Amd64`) + AAPCS64 (`Arm64`) `Realization byteSem` machine-code
    certificates, and the formal `Nat` order-key → `CReal²` soundness bridge
    (`vm2d_cover_all_sound_creal2`, `vm2d_cover_all_offgrid_validAt2D`, `<= std3`, `0` `sorry`).
  - `Query/Ref/Cad2DCertAutoBarrier.lean` & `Query/Proofs/AutoBarrier.lean` (`46/46` `#assert_std3`):
    production Tier-A automatic parametric barrier synthesizer covering box/cylinder/sphere/cone/torus
    clearance, tangency, bolt-hole collision, feature collapse, and Collins/McCallum discriminant/resultant
    projection barriers (`bivSplitContent_preserves_rel_coeff_signs`, `symPolyResIn_high_deg_prs_exact`),
    exact flange deg-4 bolt-collision barriers (`2p^4 - 20p^2 + 5`, `2p - 25`, `2p - 55`), tripod-boss
    clearance barriers (`p^2 + 8p - 112`), torus clearance, and curved `flange2D` fiber proofs (`<= std3`, `0 sorry`).
    **Explicit Scope:** `autoBarrier_nonzero_implies_topologically_invariant`,
    `autoBarrier2D_nonzero_implies_topologically_invariant`, `autoBarrier_sound_set3`, and
    `autoBarrier1D_sound_set3` prove **well-posedness & non-empty 3D interior equivalence**
    (`ValidAt prog p ↔ ValidAt prog q`, NOT 3D homeomorphism or shell-count invariance) for the
    explicit `synthGuardBarriers1D`/`synthGuardBarriers2D` combinator given `hChar`; the general PHOAS
    `walkGExpr` symbolic walker (`autoBarriers1D`/`autoBarriers2D`, including `includeContacts`
    conservative proxy-box distance guards) is an unverified symbolic barrier generator whose extracted
    polynomials are formally certified per-program (`BarrierOk`/`BarrierOk2D`) or checked fail-closed
    at runtime by `Cad2DCert`.
  - `Query/{Ref,Src,Spec}/Cad2DCert.lean`, `Query/Proofs/Cad2DCert{Math,CoreWp,EvalWp,FiberWp,Wp}.lean`
    (`45/45` `#assert_std3`, FrameCalc V2.10), & `Query/{Amd64,Arm64}/NativeCad2DCert.lean` (`4/4` `#assert_std3`):
    `22`-function pure-GPR Extended C0 2D algebraic CAD & IA box-exclusion certifier (`bq_cad2d_eval_biv_iv`,
    `bq_cad2d_check_barriers`, `bq_cad2d_check_box_sign_inv`, `bq_cad2d_check_fiber_lift`,
    `bq_cad2d_check_quadtree_cover`, `bq_cad2d_check_all` with `CAD2D_MODE_ALL` fiber-to-quadtree
    domain cross-linking; `deg <= 8`, dyadic shift `<= 16`, LP64 `_Static_assert` structs, `0` floats,
    `0` externs, `0` exits, `0` malloc, read-only heap), proved sound over `CReal` (`evalBivIv_sound`,
    `boxSignInv_no_barrier_zeros`, `fiberLift_sector_sign_invariant`, `quadtreeCover_exact_partition`,
    `cad2d_all_sound`) with closed `bqCad2DCertMod_ok` / `bqCad2DCertUnit` and closed host-free dual-arch
    `Realization byteSem` (`6,207 B` x86-64 / `4,784 B` Arm64, `0` relocations; emitted via
    `scripts/EmitCad2DAsm.lean` or `scripts/EmitBRepCertsAsm.lean --target cad2d_cert`, validated
    live on x86-64 silicon by `Query/test/verified_cad2d_test.c`: `78/78` PASS under `-O3` and
    ASan/UBSan/LSan).
    **Honest `ROOT` Bracket Semantics:** `SECTOR` spans certify strict zero-free sign invariance for ALL
    barriers across `[y_lo, y_hi]`; `ROOT` spans certify odd-crossing root *existence*
    (`∃ r ∈ (y_lo, y_hi), P_b(x_s, r) = 0` via IVT from strict opposite endpoint signs while all other
    barriers stay strictly nonzero), NOT unique root isolation (no `∂P/∂y ≠ 0` monotonicity check), so
    `expected_roots` is a certified lower bound on real roots along the fiber.
  - `Query/{Src,Spec}/RurCheck.lean` & `Query/Proofs/RurCheck{Math,SignWp,D5Wp,Wp,Unit}.lean`
    (`110` `#assert_std3` guards — `105/105` `public theorem`s + `5` unit defs, FrameCalc V2.8):
    `13` pure-GPR Extended C0 functions (`brep_rur_check_root`, `brep_nf_prim_sgn` with squarefree
    D5 dynamic splitting, `brep_rur_check_ivt`, `brep_rur_compose_poly_mod`, LP64 `_Static_assert`
    structs, `0` malloc, `0` recursion) composed with FLINT's `326`-fn `flintQqbarRootsMod` into
    the closed `339`-fn `brepRurCheckMod_ok : ModuleOk` + `brepRurCheckUnit : QbeUnit` (`0`
    externs, `0` exits, acyclic, dual-arch `Amd64`+`Arm64` `byteSem` ready), bridged end-to-end
    through `Func.wp brepRurCheckUnit.env brep_rur_check_root.body` to `Flint/Proofs/RurCert.lean`
    via `brepRurCheckUnit_root_sound_rurCert` (`<= std3`, `0` `sorry`).
- **Kernel-Verified Dual-Arch x86-64 & Arm64 Machine-Code Realizations (`Realization byteSem`, `<= std3`, `0 sorry`):**
  - `LeanQbe/T/Examples/BRep/{Amd64,Arm64}/NativeBRepPureGprFull.lean` (`43` verified pure-GPR functions),
    `NativeBRepExactRat.lean` (`47` fns / `21` exported), `NativeBRepStepExport.lean` (`12` verified STEP
    AP214 validators & canonical emitter), `NativeValidMap2DCert.lean` (`3` verified `#validMap2D` cover
    certifiers, `568 B`), `Query/{Amd64,Arm64}/NativeConstraintsSolve.lean` (`26` exported exact 2D solver &
    Sturm/bisection functions), `NumOpt/{Amd64,Arm64}/NativeSlvs1Krawczyk.lean` (`3` verified Krawczyk
    certifiers), **`NumOpt/{Amd64,Arm64}/NativeSlvs2Krawczyk.lean`** (`56` pure-GPR fns / `6` exported
    transcendental `SIN`/`COS`/`ASIN`/`ACOS` + algebraic Krawczyk/Neumann certifier symbols, `16,343 B`
    x86-64, `0` relocations), and **`NativeBRepRurNfp.lean`** (`349` fns / `23` exported RUR root & D5
    number-field symbols via Prefix-Reuse Strategy-A+ reusing `NativeFlintQqbar`'s `82` prefix shards +
    `22` tail shards per arch, `124,822 B` x86-64).
  - Emitted directly in one Lean session via `scripts/EmitBRepAsm.lean --target all` (all **11** images,
    `156` exported verified SysV x86-64 symbols, `0` relocations) and **linked live by default on `x86_64`**
    in `Query/python/_build.py` (all **7** runtime-active verified x86-64 images, `active_mask == 127`:
    `-DBREP_LINK_VERIFIED_X64`, `-DBQ_LINK_VERIFIED_X64`, `-DBREP_LINK_VERIFIED_{STEP,VM2D,SLVS1,SLVS2}_X64`,
    and `-DFLINT_SOLVE_LINK_VERIFIED_RUR_X64`).
- **Symbol-Isolated FLINT CAS + Kernel-Verified `NativeBRepRurNfp` Archive (`--flint-vr` / `flint_solve`):**
  - `libflint_valid_range.a` (`build_flint_vr.py` and `Query/python/_build.py`) compiles LeanQbe-verified
    `Flint.Src.{QqbarCert,Groebner,FmpqPoly,FmpqMat}` C0 sources together with `flint_valid_range.c`,
    `flint_solve*.c`, and (when `--rur-nfp-obj` or `BREP_RUR_NFP_OBJ` is explicitly provided; wired by
    default via `_build.py`'s UID-scoped content-hashed cache) the **kernel-verified
    `verified_brep_rur_nfp_x64.o` (`NativeBRepRurNfp`)** behind a strictly symbol-isolated `12`-symbol C11
    ABI in `Query/python/_build.py` (`ld -r` + `objcopy --keep-global-symbols`: `4` `flint_vr_*` + `6`
    `flint_solve_*`/`flint_nf_*` + `2` `brep_dm_*` (`brep_dm_solve_system`, `brep_dm_check_rur_cert_sparse`);
    `10` symbols in standalone `build_flint_vr.py`, `0` leaked internal symbols, `0` linker clashes with
    `brep_exact_core.o` or direct `rur_nfp` callers).
  - When linked with `-DFLINT_SOLVE_LINK_VERIFIED_RUR_X64`, `flint_solve_check_rur_cert` executes
    kernel-verified x86-64 `leanqbe_brep_rur_check_root` live on silicon and `flint_nf_eval_sign` executes
    kernel-verified x86-64 `leanqbe_brep_nfp_reduce` + `leanqbe_brep_nfp_d5_sgn` live on silicon (validated
    under both `-O3` and `-O2` ASan+UBSan+LSan `detect_leaks=1`: `4/4` VR + `9/9` `test_flint_solve` +
    direct `leanqbe_brep_rur_check_root` & `leanqbe_brep_nfp_d5_inv`/`sgn` silicon tests, `0` leaks, `0` UB).
  - **Honest Verified-vs-Unverified TCB Boundary:** the mathematical RUR certificate soundness theorems
    (`Flint/Proofs/RurCert.lean`, `63/63` `#assert_std3`) and all `23` exported `NativeBRepRurNfp` machine-code
    kernels (`brepRurNfpUnit`, `349` fns, `<= std3`, `0 sorry`) are formally verified; the surrounding C11
    orchestration in `flint_solve*.c` (Buchberger GB, Rouillier trace RUR computation, LLL minpoly shrinking,
    `fs_nf_parse_field` primitive/squarefree/Sturm-count-1 validation, C11 struct marshaling into
    `BrepRurField`/`BrepRurCert`/`BrepNumFieldPrim`, and `BREP_RUR_ERR_BUDGET` exact Sturm fallback) remains
    unverified C11.

### B. Unverified Components (Checked Fail-Closed at Runtime)
- **Direct C11 Emitter (`Query/Ref/EmitC.lean`, `scripts/EmitBRepQueryC.lean`):** unverified pretty-printer
  lowering `GExpr` demos to C11 source.
- **C11 2D Constraint Solver & Default 1D Range Solver (`Query/runtime/constraints_solve.{h,c}`,
  `Query/runtime/constraints_solve_verified_x64.inc`):** unverified C11 orchestration and fallback paths
  wrapping live-wired kernel-verified `NativeConstraintsSolve` x86-64 kernels (`-DBQ_LINK_VERIFIED_X64`,
  validated by `test_constraints_tier2` `12/12` under ASan/UBSan/LSan and `--flint-vr`).
- **C11 B-Rep Geometric Producer & Runtime Glue (`runtime/brep_exact_core.{h,c}`, `Query/runtime/query_runtime_helpers.h`):**
  unverified C11 solid-modeling engine (including `BREP_NF_PRIMITIVE` degree-`<= 16` arithmetic and D5
  splitting, validated by `test/test_nf_primitive.c`) and header-only wrapper; Boolean certification,
  watertightness, and TNP checks are routed live through `NativeBRepPureGprFull` under `-DBREP_LINK_VERIFIED_X64`.
- **Python API v0.3 & Localhost Browser CAD Studio v0.3 (`Query/python/`, `Query/studio/`):**
  unverified CadQuery-compatible Python/ctypes front-end, `pybrep_bridge*.c` marshaling, OCCT A/B
  benchmarks, C11 Dulmage–Mendelsohn / Owen 2D / Sitharam 3D decomposer (`runtime/brep_dm_owen.{h,c}`,
  `python/owen_decomp.py`), damped Newton branch predictor (`python/slvs2_solve.py`), `DOF=1` drag
  predictor-corrector & symbolic KKT enumerator (`python/drag_kkt.py`), exact `Workplane3D` / hybrid
  Cayley–Quaternion 3D assembly mates & multi-part compound AP214 STEP `Assembly`
  (`python/profiles_ops.py`, `python/workplane_mates.py`), 2D CAD producer (`python/validmap2d.py`),
  and the `127.0.0.1`-only 4-mode WebGL CAD Studio v0.3 (`studio/server.py`, `studio/drag_kkt_api.py`,
  `studio/sketcher_editor.py`, `studio/sketch2d_engine.py`, `studio/index.html`, `studio/app.js`,
  `studio/studio_v03.js`, `studio/sketch2d.js` — strict AST whitelist with zero `eval`/`exec`/`import`,
  strict CSP, zero external CDNs).
  - **Honest Verified-vs-Unverified TCB Boundary (v0.3):** By default on `x86_64`, `_build.py` links all
    **7** kernel-verified relocation-free x86-64 images (`active_mask == 127`: `NativeBRepPureGprFull`,
    `NativeConstraintsSolve`, `NativeBRepStepExport`, `NativeValidMap2DCert`, `NativeSlvs1Krawczyk`,
    `NativeBRepRurNfp`, and `NativeSlvs2Krawczyk`). Every `the_solve_near` branch and every `DOF=1`
    `drag_step` pose is certified fail-closed on silicon by verified x86-64 `leanqbe_slvs2_check_krawczyk_iv64`
    / `leanqbe_slvs1_check_krawczyk_iv64`; every `#validMap2D` cell cover is certified on silicon by verified
    x86-64 `NativeValidMap2DCert`; every exact algebraic root from DM/Owen/Sitharam/KKT/Mates is checked
    posterior by verified x86-64 `leanqbe_brep_rur_check_root`; and every B-Rep Boolean & STEP export is
    checked by verified x86-64 `brep_cert_check` & `NativeBRepStepExport`. The Python/C11 producers,
    Newton/Gauss-Newton predictors, Owen/Sitharam graph recombination, AST CAD interpreter, and WebGL
    renderer remain unverified orchestration checked fail-closed at the verified kernel boundaries.
- **Verified RUR Checker Caller Preconditions (`RurCheck` / `brepRurCheckUnit`):**
  `brepRurCheckRootSpec` and `brepRurCheckUnit_root_sound_rurCert` assume `RurFieldAlgebraWf F`,
  `QqbarIsoAt` for `nf->theta`, and `RurFieldIsolates F` as caller preconditions on the input
  `BrepRurField` (dischargeable inside the same `339`-fn `brepRurCheckUnit` via verified
  `qqbar_roots_fmpq_poly_real_cert`).
- **#validMap2D Producer Witness Assumptions (`ValidMap2DCert` / `ValidMap2DCertBridge`):**
  Pure-GPR Extended C0 `ValidMap2DCert` formally verifies the combinatorial/order-key cylindrical
  partition and cover invariants (`u_lo < u_sample < u_hi`, contiguous slabs, `fiber_idx`,
  `sample_valid == status`, `proj_nonzero == 1`, `barriers_nonzero == 1`), and
  `ValidMap2DCertBridge.lean` lifts those discrete invariants to continuous `CReal²` coverage and
  off-grid `ValidAt2D prog u v ↔ c.status = 1`. The strictly monotone `u32 -> ℚ/ℝ` order-key
  embedding (`keyU`, `keyV`) and the per-cell semantic witness flags (`proj_nonzero`,
  `barriers_nonzero`, `sample_valid`) remain explicit hypotheses on the unverified producer.
- **Fail-Closed Runtime Guarantees:** Every CSG Boolean executed through `bq_csg_exec` is checked
  immediately by live verified x86-64 `brep_cert_check` (Cond 1–5; any violation fails closed with
  `BREP_ERR_CERT_FAIL`). Every finalized solid is additionally checked by live verified x86-64
  `brep_x64_verify_mesh_out_watertight`, exact moment-curve `brep_point_in_solid` interior/exterior
  probes, disk round-trip `brep_verify_step_watertight` (`0` naked edges, `0` broken loops, `0`
  collapsed vertices), and independent OpenCASCADE 7.9.2 `BRepCheck` inside FreeCAD 1.1.3. As in
  `BRep/README.md`, geometric witness-bridge hypotheses tying C11 producer outputs to $\mathbb{R}^3$
  remain explicit assumptions on the unverified producer.

---

## 3. Directory Layout

- `Ref/Syntax.lean`: First-order PHOAS `GTy`, `RealExpr`, `Pred2D`, `PolySystem`, `GExpr` (`theSolve`/`forEachSolve`), CAD combinators, `ValidRangeQuery`.
- `Ref/Semantics.lean`: `BRep.Ref.Set3` denotation, `RegularizeIn`, `TouchSet`, `PolySystem.holds`, fail-closed `wp`/`Wp`.
- `Ref/Decompose.lean`: Pure-Lean linear elimination + Kuhn bipartite matching + Kosaraju SCC Dulmage–Mendelsohn block-triangular decomposer.
- `Ref/EmitC.lean`: Zero-IR direct C11 emitter targeting `query_runtime_helpers.h` with uniform `BqAlgPool`/`BqAlg` algebraic scalars.
- `Ref/Demos.lean`: Four end-to-end v0.1 parametric CAD demos (`Bracket`, `Flange`, `KissingPipes`, `TightClearance`).
- `Ref/DemosV02.lean`: Four flagship v0.2 higher-degree algebraic CAD demos (`truss_3radical` deg-8, `apollonius_pocket`, `pentagon_flange` deg-4, `tripod_boss`).
- `Ref/ValidMap2D.lean`: Pure-Lean `#validMap2D` bivariate polynomial, Collins/McCallum projection, and cylindrical cell model.
- `Ref/Cad2DCertAutoBarrier.lean`, `Proofs/AutoBarrier.lean`: Production Tier-A automatic 1D/2D barrier synthesizer & soundness proofs (`46/46` `#assert_std3`, `<= std3`, `0 sorry`).
- `Ref/Cad2DCert.lean`, `Src/Cad2DCert.lean`, `Spec/Cad2DCert.lean`, `Proofs/Cad2DCert{Math,CoreWp,EvalWp,FiberWp,Wp}.lean`, `{Amd64,Arm64}/NativeCad2DCert.lean`: Verified `22`-fn pure-GPR Extended C0 2D algebraic CAD cell-sign, McCallum fiber-lift, & quadtree cover certifier (`bqCad2DCertUnit : QbeUnit`, `49/49` `#assert_std3`, dual-arch `byteSem` `6,207 B` x86-64 / `4,784 B` Arm64, `0` relocations).
- `test/verified_cad2d_test.c`: Live SysV x86-64 silicon suite (`78/78` PASS under `-O3` and ASan/UBSan/LSan) covering all `22` exported `leanqbe_bq_cad2d_*` symbols across flange deg-4, tripod boss, McCallum conic fiber lift, curved `#validMap2D` quadtree cover, `CAD2D_MODE_ALL` cross-linking, direct helper ABI bounds, and adversarial counterexamples.
- `Src/ValidMap2DCert.lean`, `Spec/ValidMap2DCert.lean`, `Proofs/ValidMap2DCertWp.lean`, `Proofs/ValidMap2DCertBridge.lean`: Verified pure-GPR Extended C0 2D cover-certificate checker (`validMap2DCertUnit : QbeUnit`, `10/10` `#assert_std3`, FrameCalc V2.8) and formal `Nat` order-key → `CReal²` soundness bridge (`7/7` `#assert_std3`).
- `Src/RurCheck.lean`, `Spec/RurCheck.lean`, `Proofs/RurCheck{Math,SignWp,D5Wp,Wp,Unit}.lean`: Verified Extended C0 RUR root checker & D5 primitive-field sign evaluator (`13` pure-GPR fns composed into closed `339`-fn `brepRurCheckUnit : QbeUnit`, `110` `#assert_std3` guards, FrameCalc V2.8, bridged end-to-end via `Func.wp` to `Flint/Proofs/RurCert.lean`).
- `Proofs/QueryExamples.lean`: Tier-1 `wp`/`Wp` correctness proofs (`23/23` `#assert_std3`, `<= std3`, `0 sorry`).
- `Proofs/QueryExamplesV02.lean`: Tier-1 v0.2 demo uniqueness, fail-closed ambiguity, and `DecomposeSound` proofs (`15/15` `#assert_std3`, `<= std3`, `0 sorry`).
- `Proofs/ValidMap2DProofs.lean`: `#validMap2D` Collins/McCallum projection, 2D sign invariance, and cylindrical cell soundness proofs (`23/23` `#assert_std3`, `<= std3`, `0 sorry`).
- `Proofs/DecomposeSound.lean`: Exact solution-set equivalence proofs for linear elimination & Dulmage–Mendelsohn decomposition (`19/19` `#assert_std3`, `<= std3`, `0 sorry`).
- `Proofs/BarrierTheory.lean`: Constructive Sylvester–Bézout resultant, discriminant, and general `polyBoolFormula` barrier invariance over `CReal` (`34/34` `#assert_std3`, `<= std3`, `0 sorry`).
- `runtime/constraints_solve.{h,c}`: Exact 2D $\mathbb{Q}(\sqrt{d})$ solver & 1D `#validRange` interval engine.
- `runtime/query_runtime_helpers.h`: Clean header-only C11 glue bridging emitted demos, `constraints_solve.h`, and `brep_exact_core.h`.
- `runtime/flint_valid_range.{h,c}`, `runtime/flint_solve*.{h,c}`, `runtime/build_flint_vr.py`: Symbol-isolated 10-symbol FLINT CAS archive (`4` `flint_vr_*` + `6` `flint_solve_*`/`flint_nf_*`: 1D `#validRange` + 0-D `nvars <= 16` Buchberger/RUR/D5 solver & checker).
- `test/test_flint_solve.c`: Strict `-O2` ASan/UBSan/LSan + `-O3` stress suite (`9/9` suites: deg 4–16 clusters, 3-radical deg-8, Apollonius, pentagon, 3D tripod, shared-subfield joins, `FLINT_SOLVE_POS_DIM`, `7/7` tampered RUR cert rejections, and `D=20` BFS/deg-1/D5-join regressions).
- `test/test_constraints_tier2.c`: Tier-2 unit tests for 2D constraint solving & 1D `#validRange`.
- `test/test_query_core.c`: Tier-2 unit tests for dynamic $\mathbb{Q}(\sqrt{d})$/`BIQUAD` B-Rep primitives & contact queries (live verified x86-64).
- `test/test_nf_primitive.c`: Tier-2 unit & stress tests (`147/147` PASS at `-O3` and ASan/UBSan/LSan) for `BREP_NF_PRIMITIVE` (`deg <= 16`), D5 dynamic splitting, `c_ext` lifecycle, and deg-4/deg-8 B-Rep Booleans.
- `test/verify_step_freecad.py`: Tier-4 FreeCAD 1.1.3 / OpenCASCADE 7.9.2 STEP AP214 verifier.
- `test/run_query_tests.sh`: Standalone all-tier verification runner (builds strictly under `/tmp/`).

---

## 4. Running Verification Tiers 1–4

All build outputs and emitted `.c`/`.o`/`.step` artifacts are written outside the git tree under
`BUILD_DIR` (default: `/tmp/leanqbe_brep_query_build`).

### One-Command Full Suite (Tiers 1–4)
```bash
bash LeanQbe/T/Examples/BRep/Query/test/run_query_tests.sh
```

### Common Flags & Environment Overrides
```bash
# Also build Lean Tier-1 modules (Query/Ref/* + Query/Proofs/QueryExamples) before emitting C11
bash LeanQbe/T/Examples/BRep/Query/test/run_query_tests.sh --build-lean

# Run Tiers 2 & 3 under AddressSanitizer + UndefinedBehaviorSanitizer (detect_leaks=1)
bash LeanQbe/T/Examples/BRep/Query/test/run_query_tests.sh --asan

# Link Tier-2/3 #validRange & all 8/8 v0.1 + v0.2 demos (truss_3radical deg-8, apollonius_pocket,
# pentagon_flange deg-4, tripod_boss) against the 10-symbol FLINT archive + live verified x86-64
# + independent STEP AP214 + real FreeCAD 1.1.3 / OCCT 7.9.2 verification
bash LeanQbe/T/Examples/BRep/Query/test/run_query_tests.sh --flint-vr

# Combine all checks and reuse pre-emitted verified x86-64 objects (0 ASan/UBSan/LSan errors)
X64_OBJ_DIR=/tmp/leanqbe_brep_build \
  bash LeanQbe/T/Examples/BRep/Query/test/run_query_tests.sh --build-lean --flint-vr --asan
```

### Build & Test the 10-Symbol FLINT CAS + Verified `NativeBRepRurNfp` Archive Standalone
```bash
# Emit verified_brep_rur_nfp_x64.o (349 fns, 23 exported symbols, 124,822 B)
X64_OBJ_DIR=/tmp/leanqbe_brep_x64
lake env lean --run scripts/EmitBRepAsm.lean --target rur_nfp --out-dir "$X64_OBJ_DIR"
gcc -c "$X64_OBJ_DIR/verified_brep_rur_nfp_x64.S" -o "$X64_OBJ_DIR/verified_brep_rur_nfp_x64.o"

# Build & test flint_vr (4/4) + flint_solve (9/9) + direct NativeBRepRurNfp (-O3 or --san ASan/UBSan/LSan)
python3 LeanQbe/T/Examples/BRep/Query/runtime/build_flint_vr.py \
  --out-archive "$X64_OBJ_DIR/libflint_valid_range.a" \
  --rur-nfp-obj "$X64_OBJ_DIR/verified_brep_rur_nfp_x64.o" --opt-level 3 --test

# Build the combined 349-fn dual-arch NativeBRepRurNfp realizations (Amd64 + Arm64)
scripts/build_bounded.sh -j 4 -m 20G -t 600 --wfail \
  LeanQbe.T.Examples.BRep.Amd64.NativeBRepRurNfp \
  LeanQbe.T.Examples.BRep.Arm64.NativeBRepRurNfp
```

### Standalone Tier-4 FreeCAD STEP Verification
```bash
# Single STEP file: <step_path> <expected_shells> <min_vol> <max_vol>
/usr/bin/freecadcmd LeanQbe/T/Examples/BRep/Query/test/verify_step_freecad.py \
  /tmp/leanqbe_brep_query_build/step_rel/demo_bracket.step 1 1000.0 50000.0

# Multi-file JSON manifest mode
/usr/bin/freecadcmd LeanQbe/T/Examples/BRep/Query/test/verify_step_freecad.py \
  --pass --manifest /tmp/leanqbe_brep_query_build/step_rel/freecad_manifest.json
```

### Formal Bridge (`Proofs/ValidRangeBridge.lean`)
`LeanQbe/T/Examples/BRep/Query/Proofs/ValidRangeBridge.lean` (`33` `#assert_std3` theorems,
`<= std3`, `0 sorry`) connects constructive `CReal` IVT, `RealRootPartition`, `BarrierOk`,
and `TouchSet`/`SetDisjoint3` boundary disjointness directly to `Query/Ref/Semantics.lean`
(including `bracket_validRange_cells_complete` and `tightClearance_demo_wp_valid`).
