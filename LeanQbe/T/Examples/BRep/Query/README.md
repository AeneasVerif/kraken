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
     `FmpqPoly` C0 sources (`ld -r` + `objcopy --keep-global-symbols`, exporting strictly 10
     symbols: 4 `flint_vr_*` + 6 `flint_solve_*`/`flint_nf_*` with zero `bi_*`/`br_*` collision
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
  - `Query/{Src,Spec}/RurCheck.lean` & `Query/Proofs/RurCheck{Math,SignWp,D5Wp,Wp,Unit}.lean`
    (`110` `#assert_std3` guards — `105/105` `public theorem`s + `5` unit defs, FrameCalc V2.8):
    `13` pure-GPR Extended C0 functions (`brep_rur_check_root`, `brep_nf_prim_sgn` with squarefree
    D5 dynamic splitting, `brep_rur_check_ivt`, `brep_rur_compose_poly_mod`, LP64 `_Static_assert`
    structs, `0` malloc, `0` recursion) composed with FLINT's `326`-fn `flintQqbarRootsMod` into
    the closed `339`-fn `brepRurCheckMod_ok : ModuleOk` + `brepRurCheckUnit : QbeUnit` (`0`
    externs, `0` exits, acyclic, dual-arch `Amd64`+`Arm64` `byteSem` ready), bridged end-to-end
    through `Func.wp brepRurCheckUnit.env brep_rur_check_root.body` to `Flint/Proofs/RurCert.lean`
    via `brepRurCheckUnit_root_sound_rurCert` (`<= std3`, `0` `sorry`).
- **Kernel-Verified x86-64 Machine-Code Certifiers:**
  - `LeanQbe/T/Examples/BRep/Amd64/NativeBRepPureGprFull.lean` (`43` verified pure-GPR x86-64
    functions) and `NativeBRepExactRat.lean` (`47` verified arbitrary-precision `BigInt`/`BigRat`
    functions), emitted on demand via `scripts/EmitBRepAsm.lean` and linked live with
    `-DBREP_LINK_VERIFIED_X64`.
- **Optional Verified FLINT CAS Archive (`--flint-vr` / `flint_solve`):**
  - `libflint_valid_range.a` compiles LeanQbe-verified `Flint.Src.{QqbarCert,Groebner,FmpqPoly,FmpqMat}`
    C0 sources behind a symbol-isolated 10-symbol C11 ABI (`4` `flint_vr_*` + `6`
    `flint_solve_*`/`flint_nf_*`). The underlying FLINT C0 arithmetic (`BigInt`/`BigRat`,
    `fmpz_poly`, `fmpq_poly`, `fmpq_mat`, `arb`/`acb`, `qqbar`, `qqbar_roots_fmpz_poly_real_cert`)
    is LeanQbe-verified C0, and the mathematical RUR certificate soundness/finiteness/completeness
    theorems are formally proved in `Flint/Proofs/RurCert.lean` (`63/63` `#assert_std3`, `<= std3`,
    `0 sorry`). The verified Extended C0 RUR checker (`brepRurCheckUnit`, `339` fns, `110`
    `#assert_std3` guards) lifts untrusted Buchberger/RUR computation out of the soundness TCB at
    the LeanQbe `QbeUnit` level (`brepRurCheckUnit_root_sound_rurCert` via
    `Func.wp brepRurCheckUnit.env brep_rur_check_root.body`), whereas the C11 orchestration and
    marshaling layer (`flint_solve*.c`: Buchberger, Rouillier trace RUR driver, LLL minpoly
    shrinking, and the C11 counterpart `flint_solve_check_rur_cert` currently linked into
    `libflint_valid_range.a`) remains unverified C11 until native codegen of `brepRurCheckUnit` is
    wired into the archive (validated under strict `-O2` ASan/UBSan/LSan + `-O3` via
    `test/test_flint_solve.c`).

### B. Unverified Components (Checked Fail-Closed at Runtime)
- **Direct C11 Emitter (`Query/Ref/EmitC.lean`, `scripts/EmitBRepQueryC.lean`):** unverified pretty-printer
  lowering `GExpr` demos to C11 source.
- **C11 2D Constraint Solver & Default 1D Range Solver (`Query/runtime/constraints_solve.{h,c}`):**
  unverified C11 algebraic solver (validated by Tier-2 exact algebraic unit tests, ASan/UBSan, and
  optional `--flint-vr` cross-check).
- **C11 B-Rep Geometric Producer & Runtime Glue (`runtime/brep_exact_core.{h,c}`, `Query/runtime/query_runtime_helpers.h`):**
  unverified C11 solid-modeling engine (including `BREP_NF_PRIMITIVE` degree-`<= 16` arithmetic and D5
  splitting, validated by `test/test_nf_primitive.c`) and header-only wrapper.
- **Python API & Localhost Browser CAD Studio (`Query/python/README.md`, `Query/studio/README.md`):**
  unverified CadQuery-compatible Python/ctypes front-end, OCCT A/B benchmarks, and `127.0.0.1`-only
  WebGL `#validRange` Studio delegating exact root isolation to `libflint_valid_range.a` and
  geometry/STEP checks to the C11 runtime.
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

### Build & Test the 10-Symbol FLINT CAS Archive Standalone
```bash
# Build & test flint_vr (4/4) + flint_solve (9/9) (-O3 or --san ASan/UBSan/LSan)
python3 LeanQbe/T/Examples/BRep/Query/runtime/build_flint_vr.py \
  --out-archive /tmp/libflint_valid_range.a --opt-level 3 --test

# Build the verified Extended C0 RUR checker QbeUnit (339 fns, 110 #assert_std3 guards)
scripts/build_bounded.sh --stop-beam -j 2 -m 24G -t 600 --wfail \
  LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckUnit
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
