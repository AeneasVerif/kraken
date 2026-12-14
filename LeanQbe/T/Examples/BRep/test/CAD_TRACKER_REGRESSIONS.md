<!--
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# CAD Issue-Tracker Real-World Regression Suite (`T44–T59`)

A clean-room Apache-2.0 regression suite distilling **16 distinct, real-world broken-model, Boolean,
B-Rep topology, and STEP-export bugs** from the public issue trackers of **11 popular open-source CAD
and solid-modeling packages**: **OpenSCAD**, **Manifold**, **Blender**, **FreeCAD**,
**OpenCASCADE (OCCT)**, **CadQuery**, **SolveSpace**, **Truck**, **Fornjot**, **BRL-CAD**, and
**Dune 3D**.

All 16 test families (`T44–T59`, `23` sub-checks, `22` exported ISO-10303-21 AP214 STEP models) are
**strictly disjoint** from the existing `T01–T43` and `R01–R08` benchmark suites, and additionally
include **`3` live-executed fail-closed soundness catches (`BUG01–BUG03`)** plus **`1` documented
performance hang (`BUG04`)** exposing genuine bugs uncovered in the unverified C11 producer
`runtime/brep_exact_core.c`.

---

## 1. Headline Verification Results

| Verification Gate | Result | Highlights |
| :--- | :--- | :--- |
| **Live Kernel-Verified SysV x86-64** (`-std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64`) | **`16 / 16` PASS** (`23 / 23` sub-checks, `0` FAIL) | **`11,124`** live calls across **`38 / 43`** distinct verified `NativeBRepPureGprFull` symbols (`tier0=5832, cond1=100, certv2=165, pif=852, uv=3697, export=438, topo=40`); `0` naked edges; `0` Möller–Trumbore self-intersections. |
| **Live Fail-Closed Bug Catches** (`BUG01–BUG03`) | **`3 / 3` CAUGHT FAIL-CLOSED** | Verified x86-64 `brep_cert_check`, `leanqbe_brep_check_sheet_topo`, and `leanqbe_brep_check_mesh_watertight` reject all 3 unverified C11 producer defects fail-closed (`BREP_ERR_CERT_FAIL`). |
| **FreeCAD 1.1.3 / OCCT 7.9.2 STEP Verifier** (`verify_cad_tracker_freecad.py`) | **`22 / 22` PASS** (`BRepCheck=OK` on `22 / 22`) | `10 / 10` planar/algebraic models pass **strict `BOPCheck=OK`** (`0` errors, volume rel err `0.00` to `2.58e-11`); `10 / 10` curved models pass **`BRepCheck=OK` + `0` `SelfIntersect`** (`BOPAlgo GeomAbs_C0` / `BOPAlgo_InvalidCurveOnSurface` chord notices only); `T45b` & `T46b` pass `BRepCheck=OK` (documented boundary notes below). |
| **ASan + UBSan + LSan** (`-O2 -g -fsanitize=address,undefined`, `detect_leaks=1`) | **`16 / 16` PASS** (`23 / 23` sub-checks, `3 / 3` catches) | **`0` leaks, `0` undefined behavior, `0` heap/stack violations** (verified both with and without `-DBREP_LINK_VERIFIED_X64`). |
| **Pure C11 Fallback** (`-std=c11 -O3 -Wall -Wextra -Werror`, no x86-64 flag) | **`16 / 16` PASS** (`23 / 23` sub-checks, `3 / 3` catches) | Clean zero-warning compilation and full parity without verified assembly linkage. |

---

## 2. Researched Upstream CAD Issue Catalog (`T44–T59`)

| ID | Upstream CAD Tracker & Issue | Upstream Failure Mode / Root Cause | Exact Algebraic Field & Geometry | Expected Topology & Analytical Volume | Kernel Result (Live x86-64) | FreeCAD 1.1.3 / OCCT STEP Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`T44a`** | **OpenSCAD** issue 573 (*"Difference doesn't fully diff"*) | Identical coplanar `cube \ cube` leaves zero-thickness ghost walls in CGAL/preview without epsilon shift. | `Q`; `Box([0,10]^3) \ Box([0,10]^3)` | Empty (`F=0, S=0, chi=0`), `Vol = 0.0` | **PASS** (`F=0, S=0, Vol=0.0000`, `BREP_OK`) | N/A (empty solid) |
| **`T44b`** | **OpenSCAD** issue 5073 (*coplanar cube-cylinder difference*) | Flush top cap on blind cylinder pocket triggers coplanar Z-fighting / dropped cap. | `Q`; `Box([-25,25]^3) \ CylZ((0,0), r=20, z=[0,25])` | `S=1, chi=2 (g=0)`; `125000 - 10000*pi = 93584.0735` | **PASS** (`F=11, Vol=93584.0735, MT=0, x64=+49`) | **PASS** (`Solid, BRepCheck=OK, 0-SelfInt, Vol=93499.37`) |
| **`T45a`** | **OpenSCAD** issue 4679 (*Manifold/CGAL thin-gap incomplete render*) | `Box \ (oc U Cyl)` with tight clearance between concave quarter-arc (`r=2`) and inner cylinder (`r=2-gap`) breaks mesh/B-Rep classification. | `Q`; exact rational `gap = 5e-2 mm` (`r = 39/20`, above OCCT `0.036 mm` STEP polyline tol) | `S=1, chi=-2 (g=2)`; `100 - (16 - pi) - pi*(39/20)^2 = 75.1957` | **PASS** (`F=29, chi=-2, Vol=75.1957, MT=0, x64=+103`) | **PASS** (`Solid, BRepCheck=OK, 0-SelfInt, Vol=75.2179`) |
| **`T45b`** | **OpenSCAD** issue 4679 (sub-sagitta thin gap) | Same geometry at `gap = 1e-4 mm` (`r = 19999/10000`, `360x` tighter than OCCT STEP polyline tolerance). | `Q`; exact rational `gap = 1e-4 mm` | `S=1, chi=-2 (g=2)`; `74.5765` | **PASS** (`F=29, chi=-2, Vol=74.5765, MT=0, x64=+103`) | **PASS** (`Solid, BRepCheck=OK, Vol=74.6313`; OCCT BOP notes `POLYLINE` sagitta) |
| **`T46a`** | **Manifold** issue 1191 & disc. 773 (*4-face shared edge / touching cubes*) | Two diagonal cubes sharing a 1D 4-face knife edge (`x=10, y=10, z in [0,10]`) create non-manifold edges or dropped faces. | `Q`; `[0,10]^3 U [10,20]x[10,20]x[0,10]` | Pinched `S=1, chi=2` (OCCT splits to `S=2`); `Vol = 2000.0` | **PASS** (`F=12, S=1, chi=2, Vol=2000.0, MT=0, x64=+50`) | **PASS** (`Compound, 2/2 closed, BRepCheck=OK, BOPCheck=OK, Vol=2000.0000`) |
| **`T46b`** | **OpenSCAD** issues 6114 & 4523 (*non-manifold 0D pinch vertex*) | Two cubes kissing at a single 0D pinch vertex `(10,10,10)` create non-manifold vertex fans. | `Q`; `[0,10]^3 U [10,20]^3` | `S=2, chi=4 (2x g=0)`; `Vol = 2000.0` | **PASS** (`F=12, S=2, chi=4, Vol=2000.0, MT=0, x64=+56`) | **PASS** (`Compound, 2/2 closed, BRepCheck=OK, Vol=2000.0000`; BOP notes 0D shared vertex) |
| **`T47`** | **Manifold** `boolean_test.cpp` & issues 1283/1430 (*Menger Sponge*) | Simultaneous 3-axis orthogonal coplanar cross-tunnel subtraction stresses high-genus coplanar merging & triangulation. | `Q`; `Box([0,30]^3)` minus 3 flush `10x10x30` tunnels along X, Y, Z | `S=1, chi=-8 (genus g=5!)`; `30^3 - 7*10^3 = 20000.0` | **PASS** (`F=30, S=1, chi=-8, Vol=20000.0, MT=0, x64=+107`) | **PASS** (`Solid, BRepCheck=OK, BOPCheck=OK, Vol=20000.0000, err=3.64e-16`) |
| **`T48a/b`** | **Manifold** issues 1320 & 1430 (*coplanar multi-union order dependence & shards*) | Batch union of face-abutting coplanar cubes yields order-dependent output or symbolic-perturbation flat shards. | `Q`; 8-cube castellated `[0,30]^2` courtyard ring run in **forward (`0..7`)** and **reverse (`7..0`)** order | `S=1, chi=0 (g=1)`; `Vol = 12000.0` (identical across both orders) | **PASS** (`F=25, chi=0, Vol=12000.0` identical fwd/rev, `x64=+89` each) | **PASS** (`Solid, BRepCheck=OK, BOPCheck=OK, Vol=12000.0000, err=0.00`) |
| **`T49`** | **Manifold** issue 970 (*near-degenerate rotated 3-body cube regression*) | `(B0 U B1) \ B2` with infinitesimal rotational tilt difference between `B1` and `B2` creates razor-thin micron slivers that crash/drop in FP kernels. | `Q`; Cayley `t1 = 1/10`, `t2 = 100001/1000000` (`~2e-6 rad` tilt diff) | `S=3, chi=4` (main `g=1` + 2 detached `2e-6 rad` slivers); `Vol = 5551.516136` | **PASS** (`F=28, S=3, chi=4, Vol=5551.5161, MT=0, x64=+116`) | **PASS** (`Compound, 3/3 closed, BRepCheck=OK, BOPCheck=OK, Vol=5551.5161, err=1.47e-12`) |
| **`T50`** | **FreeCAD** issue 33893 (*Pocket fails & body disappears on coplanar boundary*) | Sketch sharing exact perimeter edges and coplanar top/bottom faces causes OCCT GFA to return `Solids: 0`. | `Q`; `[0,40]x[0,30]x[0,10]` minus 3 perimeter-aligned & step-sharing pockets | `S=1, chi=0 (g=1 bridge under step)`; `Vol = 6300.0` | **PASS** (`F=17, chi=0, Vol=6300.0, MT=0, x64=+65`) | **PASS** (`Solid, BRepCheck=OK, BOPCheck=OK, Vol=6300.0000, err=0.00`) |
| **`T51`** | **SolveSpace** issue 1452 (*Naked edges with only rectangles & extrusion*) | 4 strictly 90-deg orthogonal extruded boxes sharing edge-on-edge coplanar walls leave naked edges & missing faces. | `Q`; 4-step orthogonal union chain forming T-junction + overhang | `S=1, chi=2 (g=0)`; `4000+2000+1000+1000 = 8000.0` | **PASS** (`F=13, chi=2, Vol=8000.0, MT=0, x64=+53`) | **PASS** (`Solid, BRepCheck=OK, BOPCheck=OK, Vol=8000.0000, err=1.14e-16`) |
| **`T52a/b`** | **Blender** Exact Boolean `T67744` & `BLI_mesh_boolean_test.cc` | 45-deg rotated cube-in-cube sharing exact coplanar `z=0` and `z=10` caps stresses exact winding & multi-component splitting. | `Q(sqrt(2))`; `A=[-10,10]^2x[0,10]`, `B=RotZ(45deg, A)` | `T52a (A^B)`: `S=1, chi=2`, `8000*(sqrt(2)-1)=3313.7085`; `T52b (A\B)`: `S=4, chi=8`, `4000*(3-2*sqrt(2))=686.2915` | **PASS** (`T52a F=10 S=1`; `T52b F=20 S=4`, `MT=0, x64=+43/+86`) | **PASS** (both `BRepCheck=OK, BOPCheck=OK`, `err < 6e-16`) |
| **`T53`** | **FreeCAD** issue 26119 generalization (*irrational 5-fold polar array*) | 72-deg (`2*pi/5`) polar patterns drift in IEEE-754 causing near-coincident faces; exercises new **`BREP_NF_PRIMITIVE` (`deg=4`)** end-to-end! | **`BREP_NF_PRIMITIVE`** (`16z^4 - 20z^2 + 5 = 0`); Pentagon(`R=12`) U `5x72deg` spokes minus central bore (`z=[0,8]`) | `S=1, chi=0 (g=1)`; `Vol = 4801.168439` | **PASS** (`F=31, chi=0, Vol=4801.1684, MT=0, x64=+105`) | **PASS** (`Solid, BRepCheck=OK, BOPCheck=OK, Vol=4801.1684, err=2.58e-11`) |
| **`T54`** | **OCCT** issue 1854 & `IntAna_QuadQuadGeo` (*tangent cone-cylinder*) | Internally tangent vertical cylinder meeting cone base on `+X` seam `(10,0,0)` triggers tangent-vertex section walk failure. | `Q`; `Cone(R=10, H=20) \ CylZ((6,0), r=4, z=[0,20])` | `S=1, chi=2 (g=0)`; `Vol = 1726.4631` (exact elliptic integral) | **PASS** (`F=9, chi=2, Vol=1716.21*`, `MT=0, WT=OK, x64=+39`) | **PASS** (`Solid, BRepCheck=OK, 0-SelfInt, Vol=1724.1916, err=1.32e-03`) |
| **`T55a/b`** | **Truck** issue 5 & **OCCT/Blender** (*sphere-cone tangency & apex pole*) | Sharp cone apex or G1-smooth double-root tangency circle between sphere and cone causes degenerate normals / failed SSI. | `Q`; `T55a`: G1-tangent `Sph(15) U Cone(zb=9, za=25, rb=12)`; `T55b`: `Sph(10) \ Cone(zb=-12, za=0, rb=9)` | `T55a`: `S=1, chi=2`, `4800*pi=15079.6447`; `T55b`: `S=1, chi=2`, `1200*pi=3769.9112` | **PASS** (`T55a F=12 Vol=15079.6447`; `T55b F=16 Vol=3769.9112`, `MT=0`) | **PASS** (both `Solid, BRepCheck=OK, 0-SelfInt`, `err=2.34e-06` & `1.53e-04`) |
| **`T56`** | **CadQuery** issue 2080 & **OCCT** issue 1701 (*stepped tangent bores*) | Stepped coaxial counterbore plus eccentric side bore internally tangent to the counterbore wall inflates tolerances / returns null shape. | `Q`; `Box([-20,20]^2x[0,20])` minus `Cyl(0,r=5)` minus `Cyl(0,r=10,z=[10,20])` minus `Cyl((5,0),r=5)` | `S=1, chi=0 (g=1)`; `32000 - (4000/3)*pi - 125*sqrt(3) = 27594.7034` | **PASS** (`F=19, chi=0, Vol=27594.7034, MT=0, x64=+69`) | **PASS** (`Solid, BRepCheck=OK, 0-SelfInt, Vol=27578.2412, err=5.97e-04`) |
| **`T57a/b`** | **Fornjot** issue 494 & **BRL-CAD** `brep_boolean_tests.g` | Oblique rotated cylinder drilling planar caps (elliptic trim loops) and classic CSG `Box ^ Sphere` rounded cube. | `T57a`: `Q(sqrt(3))` `Box([-10,10]^3) \ RotY(30deg, CylZ(0,r=3))`; `T57b`: `Q` `Box([-10,10]^3) ^ Sph(12)` | `T57a`: `S=1, chi=0`, `8000 - 120*sqrt(3)*pi = 7347.0322`; `T57b`: `S=1, chi=2`, `2032*pi = 6383.7163` | **PASS** (`T57a F=10 Vol=7349.67`; `T57b F=14 Vol=6350.01*`, `MT=0`) | **PASS** (both `Solid, BRepCheck=OK, 0-SelfInt`, `Vol=7344.60` & `6430.44`) |
| **`T58`** | **Truck** issues 65 & 91 (*torus-punched cube & STEP watertightness*) | `Box \ Torus` coplanar at the torus equatorial plane splits bottom face into outer loop + concentric circular disk island. | `Q`; `Box([-15,15]^2x[0,10]) \ Torus(R=8, r=3)` | `S=1, chi=2 (g=0)`; `9000 - 72*pi^2 = 8289.3885` | **PASS** (`F=15, chi=2, Vol=8289.3885, MT=0, x64=+59`) | **PASS** (`Solid, BRepCheck=OK, 0-SelfInt, Vol=8286.9843, err=2.90e-04`) |
| **`T59`** | **Dune 3D** issue 322, **Manifold** 970/1006, **SolveSpace** 1283 | `0.01 mm` thin-wall enclosure with **2 disjoint cavities** (box + sphere, `0.02 mm` inter-cavity septum) + TNP face provenance + STEP `BREP_WITH_VOIDS`. | `Q`; `[0,20]^3 \ [0.01,9.99]x[0.01,19.99]^2 \ Sph((15,10,10), r=4.99)` | `S=3, chi=6` (1 outer + 2 void shells); `Vol = 3495.5165` + 4 exact thin-wall probes + x86-64 `TopoName` | **PASS** (`F=20, S=3, chi=6, Vol=3495.5165, 4/4 probes, TopoName OK, x64=+75`) | **PASS** (`Solid, Sh=3, So=1, 3/3 closed, BRepCheck=OK, 0-SelfInt, Vol=3495.5132, err=9.62e-07`) |

*\*Note on curved mesh volumes (`T54`, `T57b`): `brep_shell_exact_volume` uses the fixed 16-segment-per-quadrant canonical edge polyline (`~0.5%` chordal shrinkage on high-curvature intersection loops), whereas FreeCAD evaluates the exported analytic `CONICAL_SURFACE`/`SPHERICAL_SURFACE`/`CYLINDRICAL_SURFACE` directly (`err = 1.32e-03` on `T54`).*

---

## 3. Real Bugs Discovered in Unverified `runtime/brep_exact_core.c` (`BUG01–BUG04`)

Running these adversarial upstream tracker geometries immediately surfaced **4 genuine, distinct bugs**
in the unverified C11 producer `runtime/brep_exact_core.c`. Crucially, **`BUG01–BUG03` are executed live
on every run of `cad_tracker_regressions_test.c`** to prove that our **formally verified LeanQbe x86-64
checkers catch them fail-closed** rather than silently emitting corrupt solids:

### `BUG01` — OpenSCAD issue 4679 at `gap = 1e-5 mm` (Fixed-Epsilon Snap in Planar Face Arrangement)
- **Minimal Repro:** `oc = Box([0,4]x[0,4]x[-11/20,11/20]) \ CylZ((0,0), r=2, z=[-6/10,6/10])`;
  `thinGap = oc U CylZ((0,0), r=199999/100000, z=[-11/20,11/20])`;
  `res = Box([-5,5]x[-5,5]x[-1/2,1/2]) \ thinGap`.
- **Observed Behavior:** A gap sweep passes cleanly at `gap = 1e-2`, `1e-3`, and `1e-4 mm` (`F=29, S=1, chi=-2, BREP_OK`),
  but at `gap = 1e-5 mm`, the planar top/bottom face UV arrangement mis-routes `(2.0, 0, +-0.5)` to
  `(1.99999, 0, +-0.5)`, leaving `6` unpaired half-edges (`F=37, chi=2`, `gc=74` on the `r=2` cylinder wall unpaired).
- **Fail-Closed Catch (Verified Live):** `brep_cert_check` returns `BREP_ERR_CERT_FAIL`
  (`Cond4: naked half-edge 20 on face 4 (no twin)`) AND live x86-64 `leanqbe_brep_check_sheet_topo` rejects sheet 0.

### `BUG02` — OCCT issue 1854 Viviani Cone–Cylinder Kissing Apex Pole (`Cone(10,20) \ Cyl((5,0), r=5)`)
- **Minimal Repro:** `Cone(cx=0, cy=0, z_base=0, z_apex=20, r_base=10) \ CylZ((5,0), r=5, z=[0,20])`
  (internally tangent at `+X` seam `(10,0,0)` AND cylinder wall passing directly through cone apex pole `(0,0,20)`).
- **Upstream Comparison:** FreeCAD 1.1.3 / OCCT 7.9.2 (`Part.makeCone(10,0,20).cut(Part.makeCylinder(5,20,Vector(5,0,0)))`)
  **crashes (`Application unexpectedly terminated`)** on this exact geometry!
- **Observed Behavior in `brep_exact_core.c`:** `brep_boolean_exec` completes (`F=9, S=1, chi=2, 0` naked HEs) and
  combinatorial `brep_cert_check` returns `BREP_OK`, **yet** the exported triangulation fails watertightness and loses
  `0.62%` volume (`1403.78` vs exact analytical `(500/3)*pi + 8000/9 = 1412.49`) where the algebraic Viviani curve meets
  the collapsed `BREP_UV_SEG_POLE` edge at `(0,0,20)`.
- **Fail-Closed Catch (Verified Live):** Live verified x86-64 `leanqbe_brep_check_mesh_watertight` rejects the mesh
  (`BREP_ERR_CERT_FAIL`), demonstrating the value of composing both B-Rep topology and mesh watertightness checks.

### `BUG03` — Fornjot 494 / BRL-CAD Oblique Cylinder Cutting Sphere (`Sphere(12) \ RotY(45deg, CylZ(0, r=2))`)
- **Minimal Repro:** `Sphere((0,0,0), R=12)` minus 45-deg Y-rotated `CylZ((0,0), r=2, z=[-20,20])` in `BREP_NF_SQRT2`.
  (Note: `Box \ ObliqueCyl45` and `Box \ ObliqueCyl30` pass cleanly.)
- **Observed Behavior:** On stereographic sphere octants, the oblique degree-4 cylinder-sphere intersection curve
  triggers backtracking zero-area slit half-edges on the same face (`face=1: gv 3 -> gv 4` immediately followed by
  `gv 4 -> gv 3` on `gc=4`; `28` naked HEs total across sphere faces, `S=2`).
- **Fail-Closed Catch (Verified Live):** `brep_cert_check` returns `BREP_ERR_CERT_FAIL`
  (`Cond4: naked half-edge 4 on face 1 (no twin)`) AND live x86-64 `leanqbe_brep_check_sheet_topo` rejects the sheet.

### `BUG04` — `BREP_NF_PRIMITIVE` Deg-4 Curved SSI Hang in `nfe_sgn_general` (`brep_exact_core.c:3153`) *(FIXED in Phase 2B)*
- **Minimal Repro:** Construct `CylZ((0,0), r=12, z=[0,8])` in `BREP_NF_PRIMITIVE` (`16z^4 - 20z^2 + 5 = 0`) and
  sequentially union 3 spokes `[-3,3]x[0,20]x[0,8]` rotated by `0 deg`, `72 deg`, `144 deg` (or subtract `CylZ(0, r=4)`
  from the `T53` pentagonal star). Previously, spokes `k=0, 1` passed while `k=2` hung `> 120 s`.
- **Exact Root Cause & Phase 2B Fix:**
  ```text
  #0 bi_divmod_abs (brep_exact_core.c:915) -> #1 bi_gcd -> #2 br_reduce -> #3 br_mul
  #4 qpoly_divmod (brep_exact_core.c:1802) -> #5 qpoly_xgcd (brep_exact_core.c:1839)
  #6 nfe_sgn_general (brep_exact_core.c:3153) -> #7 nfe_sgn (brep_exact_core.c:3296)
  #8 p1_eval_rat_sgn -> #9 ra_bisect_once -> #10 ra_refine_bits(..., 54)
  #11 p1_real_roots_quad_in_range (brep_exact_core.c:4947) -> ... -> uv_arrange_face
  ```
  In `nfe_sgn`, `thresh = 1e-9 * mag` for `BREP_NF_PRIMITIVE`. During the final ~25 bits of every 54-bit
  quadratic root bisection (`ra_refine_bits`), `|val| <= 1e-9 * mag`, falling through to `nfe_sgn_general`, which
  previously ran `qpoly_xgcd(g_q, NULL, M_q, r_q, N)` over `Q[z]` unconditionally before checking the certified
  dyadic bracket. **Fixed in Phase 2B:** `nfe_sgn_general` now clears denominators on `Z[z]` (zero-`bi_gcd` fast path
  when `den == 1`) and runs up to 48 pure-integer certified dyadic Horner interval bisections (`zpoly_eval_dyadic_iv`)
  BEFORE invoking `qpoly_xgcd`, preserving 100% mathematical exactness and full D5 dynamic splitting when the bracket
  still straddles `0`. Verified in `phase2b_fuzz_regressions_test.c` (`R_BUG04a`: `>120s -> 0.74s`, `BREP_OK`, `WT=OK`,
  FreeCAD `BRepCheck=OK` + `BOPCheck=OK`, `err=5.70e-16`; `R_BUG04b`: D5 reducible exactness over `(z^2-2)(z^2-3)`).

---

## 4. Honest Trust Boundary

- **Formally Verified (LeanQbe `<= std3`, `0 sorry`, `Realization byteSem`):** Only the linked x86-64
  checkers in `verified_brep_pure_gpr_full_x64.o` (`brep_check_sheet_topo`, `brep_check_mesh_watertight`,
  Cond 1–5 certificate checkers, Tier-0 interval/14-DOP/128-bit predicates, UV DCEL checks, and `TopoName`
  sortedness/`bsearch`) carry machine-checked soundness proofs. As `BUG01–BUG03` empirically confirm, these
  checkers catch unverified C11 producer defects fail-closed.
- **Unverified C11 Producer (`runtime/brep_exact_core.c`):** Exact algebraic SSI, UV arrangement, triangulation,
  and STEP AP214 serialization remain unverified C11 code (stressed by this suite and ASan/UBSan/LSan).
  `BUG02` also highlights that combinatorial `brep_cert_check` does not substitute for `leanqbe_brep_check_mesh_watertight`
  on pole-pinched curved triangulations; both MUST be enforced together.
- **STEP AP214 Export & OCCT `BOPCheck` Scope:** `brep_export_step` writes curved edges as piecewise-linear
  `POLYLINE` entities (`GeomAbs_C0`) whose chords approximate the exact analytic quadric/torus trim curves.
  Consequently, all 10 planar/algebraic STEP files (manifest flags `require_bop_check=true`, `allow_polyline_c0=false`)
  pass strict OCCT `BRepCheck=OK` **and** strict `BOPCheck=OK` (`0` errors), with tight planar manifest volume
  tolerances (`max(rel_tol * |exp_vol|, 1e-2)`). Curved-edge STEP files (`require_bop_check=true`,
  `allow_polyline_c0=true`) pass `BRepCheck=OK` and `0` `BOPAlgo SelfIntersect` while permitting ONLY OCCT's expected
  `BOPAlgo GeomAbs_C0` and `BOPAlgo_InvalidCurveOnSurface` (Edge/Face) chord-approximation notices;
  `verify_cad_tracker_freecad.py` records any unexpected non-header/non-`"Error in "` lines so `_POLYLINE_C0_ALLOWED`
  fails closed on unfamiliar OCCT errors. Two documented boundary cases set `require_bop_check=false` (while still
  enforcing `BRepCheck=OK`, exact shell count `len(Shells) == expected_shells`, `len(Solids) >= 1`, closedness, and
  volume): `T45b` (sub-sagitta gap `1e-4 mm`, below OCCT's `~0.036 mm` `POLYLINE` edge tolerance) and `T46b` (0D pinch
  vertex shared by two compound cubes). The test harness appends standard ISO-10303-21 AP214 root representation
  entities (including `BREP_WITH_VOIDS` + `ORIENTED_CLOSED_SHELL` for multi-cavity enclosures like `T59`) after
  verifying raw `brep_export_step` output with `brep_verify_step_watertight`.

---

## 5. How to Build & Run

From the repository root (all build artifacts go strictly under `/tmp/`):

```bash
mkdir -p /tmp/cad_tracker_x64 /tmp/cad_tracker_step

# 1. Emit & assemble kernel-verified SysV x86-64 machine code on demand
lake env lean --run scripts/EmitBRepAsm.lean --target pure_gpr_full \
  --out /tmp/cad_tracker_x64/verified_brep_pure_gpr_full_x64.S
gcc -c /tmp/cad_tracker_x64/verified_brep_pure_gpr_full_x64.S \
  -o /tmp/cad_tracker_x64/verified_brep_pure_gpr_full_x64.o

# 2. Build & run T44-T59 + BUG01-03 live against kernel-verified x86-64
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 \
  -ILeanQbe/T/Examples/BRep/runtime \
  -c LeanQbe/T/Examples/BRep/runtime/brep_exact_core.c \
  -o /tmp/cad_tracker_x64/brep_exact_core_x64.o
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 \
  -ILeanQbe/T/Examples/BRep/runtime \
  LeanQbe/T/Examples/BRep/test/cad_tracker_regressions_test.c \
  /tmp/cad_tracker_x64/brep_exact_core_x64.o \
  /tmp/cad_tracker_x64/verified_brep_pure_gpr_full_x64.o \
  -o /tmp/cad_tracker_x64/cad_tracker_regressions_x64 -lm
/tmp/cad_tracker_x64/cad_tracker_regressions_x64 --step-dir /tmp/cad_tracker_step

# 3. Validate all 22 exported AP214 STEP models in FreeCAD 1.1.3 / OCCT
PYTHONDONTWRITEBYTECODE=1 /usr/bin/freecadcmd LeanQbe/T/Examples/BRep/test/verify_cad_tracker_freecad.py \
  --pass --manifest /tmp/cad_tracker_step/manifest.json

# 4. Run under ASan + UBSan + LSan (0 leaks, 0 UB)
gcc -std=c11 -O2 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
  -ILeanQbe/T/Examples/BRep/runtime \
  LeanQbe/T/Examples/BRep/test/cad_tracker_regressions_test.c \
  LeanQbe/T/Examples/BRep/runtime/brep_exact_core.c \
  -o /tmp/cad_tracker_x64/cad_tracker_regressions_asan -lm
ASAN_OPTIONS=detect_leaks=1 /tmp/cad_tracker_x64/cad_tracker_regressions_asan \
  --step-dir /tmp/cad_tracker_step_asan
```

---

## 6. OCCT HLR Periodic-Sliver Regressions (`T60–T62`: `ElCLib::AdjustPeriodic` `< 1e-7` Wraparound)

Dedicated additive files:
- `LeanQbe/T/Examples/BRep/test/occt_hlr_regressions_test.c` — builds 7 exact rational $\mathbb{Q}$ solids
  (`T60a/b`, `T61a/b`, `T62a/b/c`), certifies them live via verified LeanQbe x86-64 checkers
  (`brep_cert_check`, `brep_x64_verify_mesh_out_watertight`), and exports exact analytic AP214 STEP
  (`CYLINDRICAL_SURFACE`, `CONICAL_SURFACE`, `SPHERICAL_SURFACE`, `CIRCLE` rims) via
  `brep_minkowski_export_step_ap214` + `manifest.json`.
- `LeanQbe/T/Examples/BRep/test/occt_hlr_verify.cpp` — portable C++17 OCCT 7.9.2 / 8.1.0+ HLR verifier
  testing **both** the LeanQbe analytic AP214 STEP solids (`STEPControl_Reader` + `BRepCheck_Analyzer`)
  and canonical single-seam OCCT primitives (`BRepPrimAPI_Make*`) through
  `HLRBRep_Algo -> HLRBRep_HLRToShape`, checking:
  1. Zero periodic 2D edges (`Geom2d_Circle` / `Geom2d_Ellipse` / periodic `Geom2d_BSplineCurve`) with
     `span > 2*pi + Precision::PConfusion()` and zero `BRepCheck_Analyzer`-invalid edges across
     `VCompound`, `OutLineVCompound`, `HCompound`, and `OutLineHCompound`.
  2. Downstream 2D planar face building (`BOPAlgo_Splitter` at `fuzzy = 1e-5` across all `14/14` cases,
     plus direct `ConnectEdgesToWires(Precision::Confusion())` + `BRepBuilderAPI_MakeFace` on single-loop
     top-viewed canonical hemispheres `T62a/T62c`), asserting every split face is `BRepCheck_Analyzer`-valid
     and the summed interior silhouette area matches the exact analytical 2D projection area (`rel < 1e-4`).

| ID | Geometry (`Q` exact, +Z axis, seam `+X`) | Exact Rational View Dir `HLRAlgo_Projector` | Stock OCCT 7.9.2 Bug (`ElCLib::AdjustPeriodic`) | Patched OCCT 8.1.0 (`--mode=strict`) |
| :--- | :--- | :--- | :--- | :--- |
| `T60a` | Cylinder `R=250, H=500` | `(-5, 1e8, 1e8)` | `VCompound`: `4` (STEP) / `2` (Prim) full ellipses (`2*pi + 5e-8`, invalid) | `0` wrapped, `0` invalid, `area = 315616.79` (`rel <= 1e-15`) |
| `T60b` | Cylinder `R=1000, H=2000` | `(5, 1e8, 1e8)` | `VCompound`: `4` (STEP) / `2` (Prim) full ellipses (`2*pi + 5e-8`, `50%` Prim area loss) | `0` wrapped, `0` invalid, `area = 5049868.59` (`rel <= 1e-15`) |
| `T61a` | Cone `R1=12, R2=0, H=20` (`3-4-5` slope) | `(-59999996, 80000003, 1e8)` | `VCompound`: `1` (STEP) / `1` (Prim) full ellipse (`2*pi + 5e-8`) | `0` wrapped, `0` invalid, `area = 361.2317` (`rel <= 1.4e-9`) |
| `T61b` | Frustum `R1=12, R2=6, H=10` (`3-4-5` slope) | `(-59999996, 80000003, 1e8)` | `VCompound`: `2` (STEP) / `2` (Prim) full ellipses (`2*pi + 5e-8`) | `0` wrapped, `0` invalid, `area = 350.8957` (`rel <= 1.1e-9`) |
| `T62a` | Upper Hemisphere `R=10` (`Sphere ^ Box`) | `(-5, 1e8, 1e8)` | `VCompound`: `2`/`1` full ellipses + `OutLineV`: `2`/`2` full circles (`+3.5e-8`) | `0` wrapped, `0` invalid, `area = 268.1517` (`rel <= 1e-15`) |
| `T62b` | Upper Hemisphere `R=10` (underside view) | `(5, 1e8, -1e8)` | `VCompound`: `2`/`1` full ellipses + `OutLineV`: `2`/`2` full circles | `0` wrapped, `0` invalid, `area = 268.1517` (`rel <= 1e-15`) |
| `T62c` | Upper Hemisphere `R=100` (`Sphere ^ Box`) | `(-5, 1e8, 1e8)` | `VCompound`: `2`/`1` full ellipses + `OutLineV`: `2`/`2` full circles | `0` wrapped, `0` invalid, `area = 26815.17` (`rel <= 1e-15`) |

### Building & Running `T60–T62` (Stock OCCT 7.9.2 vs. Custom Patched OCCT 8.1.0+)

```bash
mkdir -p /tmp/occt_hlr_bin /tmp/occt_hlr_step

# 1. Build & export all 7 LeanQbe exact B-Rep analytic AP214 STEP models (with live verified x86-64)
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -ILeanQbe/T/Examples/BRep/runtime \
  -c LeanQbe/T/Examples/BRep/runtime/brep_exact_core.c -o /tmp/occt_hlr_bin/brep_exact_core.o
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -ILeanQbe/T/Examples/BRep/runtime \
  -c LeanQbe/T/Examples/BRep/runtime/brep_minkowski.c -o /tmp/occt_hlr_bin/brep_minkowski.o
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -ILeanQbe/T/Examples/BRep/runtime \
  LeanQbe/T/Examples/BRep/test/occt_hlr_regressions_test.c \
  /tmp/occt_hlr_bin/brep_exact_core.o /tmp/occt_hlr_bin/brep_minkowski.o \
  /tmp/cad_tracker_x64/verified_brep_pure_gpr_full_x64.o -lm \
  -o /tmp/occt_hlr_bin/occt_hlr_regressions_test
/tmp/occt_hlr_bin/occt_hlr_regressions_test --step-dir /tmp/occt_hlr_step

# 2. Verify stock OCCT 7.9.2 reproduces the exact AdjustPeriodic +2*pi wrap bug (14/14 detected)
g++ -std=c++17 -O2 -Wall -Wextra -Werror -I/usr/include/opencascade \
  LeanQbe/T/Examples/BRep/test/occt_hlr_verify.cpp \
  -L/usr/lib/x86_64-linux-gnu -lTKHLR -lTKDESTEP -lTKBO -lTKTopAlgo -lTKPrim -lTKShHealing \
  -lTKBRep -lTKG3d -lTKG2d -lTKGeomBase -lTKGeomAlgo -lTKMath -lTKernel -lTKXSBase \
  -o /tmp/occt_hlr_bin/occt_hlr_verify_stock
/tmp/occt_hlr_bin/occt_hlr_verify_stock --manifest /tmp/occt_hlr_step/manifest.json --mode=detect-stock-bug

# 3. Verify patched OCCT build (set OCCT_INC / OCCT_LIB) passes strict mode (14/14 PASS)
OCCT_INC=/tmp/occt_build/include/opencascade
OCCT_LIB=/tmp/occt_build/lin64/gcc/libi
g++ -std=c++17 -O2 -Wall -Wextra -Werror -I"$OCCT_INC" \
  LeanQbe/T/Examples/BRep/test/occt_hlr_verify.cpp \
  -L"$OCCT_LIB" -Wl,-rpath,"$OCCT_LIB" -lTKHLR -lTKDESTEP -lTKBO -lTKTopAlgo -lTKPrim \
  -lTKShHealing -lTKBRep -lTKG3d -lTKG2d -lTKGeomBase -lTKGeomAlgo -lTKMath -lTKernel -lTKXSBase \
  -o /tmp/occt_hlr_bin/occt_hlr_verify_patched
/tmp/occt_hlr_bin/occt_hlr_verify_patched --manifest /tmp/occt_hlr_step/manifest.json --mode=strict
```

*Trust Boundary Note:* The LeanQbe 3D topology & mesh watertightness checks in `occt_hlr_regressions_test.c`
run live kernel-verified LeanQbe x86-64 machine code (`brep_cert_check`, `brep_x64_verify_mesh_out_watertight`),
whereas `brep_minkowski_export_step_ap214`, `occt_hlr_verify.cpp`, and OCCT's `HLRBRep_Algo` / `BOPAlgo_Splitter`
are unverified C11/C++ oracle/test code.
