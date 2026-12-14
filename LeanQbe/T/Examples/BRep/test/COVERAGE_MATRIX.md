<!--
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Anti-Surprise CI: Surface × Contact × Operation Coverage Matrix

Empirical verification and bug-discovery ledger for LeanQbe B-Rep (`2c8b9c652`), produced by the
Phase 2 Anti-Surprise CI toolchain:
- **Stateful Degeneracy-Biased CSG + Float-Sketch Fuzzer:** [`brep_stateful_fuzzer.c`](brep_stateful_fuzzer.c) + [`brep_stateful_fuzzer_ir.h`](brep_stateful_fuzzer_ir.h)
- **Automated Delta-Minimizer (`ddmin` + C11 repro emitter):** [`minimize_csg_repro.py`](minimize_csg_repro.py)
- **OCCT 7.9.2 / FreeCAD 1.1.3 Differential Oracle:** [`verify_fuzz_occt.py`](verify_fuzz_occt.py)
- **One-Command Anti-Surprise CI Runner:** [`run_anti_surprise_ci.sh`](run_anti_surprise_ci.sh)

---

## 1. Live Campaign & Regression Gate Scorecard (`2c8b9c652`)

| Verification Gate | Result | Empirical Telemetry |
| :--- | :--- | :--- |
| **`brep_profiles_test`** (live x86-64) | **`48 / 48` PASS** (`0` FAIL) | `7,705` live verified x86-64 calls across `35 / 43` distinct symbols |
| **`brep_minkowski_test`** + OCCT 7.9.2 | **`31 / 31` PASS**, **`21 / 21` STEP PASS** | `12,858` live verified x86-64 calls (`29 / 43` symbols); strict `BRepCheck=OK` + `BOPCheck=OK` |
| **`cad_tracker_regressions_test`** (`T44–T59`) + OCCT 7.9.2 | **`16 / 16` PASS** (`23 / 23` sub-checks), **`3 / 3` `BUG01–03` caught**, **`22 / 22` STEP PASS** | `11,124` live verified x86-64 calls (`38 / 43` symbols) |
| **600-Seed Stateful Degeneracy-Biased Fuzz Campaign** (`seeds 1..600`, 2–6 steps/seed, 16 workers, `82.27s`, **uninstrumented** fork-isolated) | **`299` `VERIFIED_OK`** · **`76` `FAIL_CLOSED_UNSUPPORTED`** · **`109` `CERT_CAUGHT_PRODUCER_BUG`** · **`116` `TIMEOUT_HANG`** · **`0` `CRASH/ASAN`** | **`431,063`** live verified x86-64 calls (`35 / 43` symbols in `verified_brep_pure_gpr_full_x64.o`: `tier0=259658, cond1=4043, certv2=3013, pif=18623, uv=110077, export=35649`) |
| **ASan + UBSan + LSan Replay Gate** (`40`-seed sample, `ASAN_OPTIONS=detect_leaks=1`) | **`40 / 40` PASS** (`0` leaks, `0` UB, `0` heap/stack errors) | Sampled `20` `VERIFIED_OK` + `20` `CERT_CAUGHT_PRODUCER_BUG` traces replayed in-process (`FAIL_CLOSED_UNSUPPORTED` & `TIMEOUT_HANG` seeds not in this sample) |
| **OCCT 7.9.2 / FreeCAD 1.1.3 Differential Oracle** (`verify_fuzz_occt.py`, external unverified oracle) | **`42 / 43` strict `OCCT_OK`** (`43 / 43` `BRepCheck=OK` & exact volume); **`1` `OCCT_DIFF_MISMATCH`** (`seed_223`); **`8 / 8` Native OCCT CSG match** | `100%` `BRepCheck=OK` & volume agreement on all sampled verified STEP files; `seed_223` is a 1D tangent-line 2-solid pinch (`err=5.3e-10`) |
| **Automated Delta-Minimizer** (`minimize_csg_repro.py`) | **`18` minimized seeds** across **`16` table rows** (`14` minimized bug/hang classes + `1` unminimized OCCT diff row = **`15` distinct classes / `17` total rows**) | All `18 / 18` emitted standalone `.min.c` reproducers compile with `-std=c11 -Wall -Wextra -Werror` and match fuzzer oracle checks |

---

## 2. Explicit Verified-vs-Unverified Trust Boundary & Coverage Gaps

To avoid conflating formally proved guarantees with empirical testing, the Phase 2 stack separates cleanly into three trust layers and explicit empirical boundaries:

1. **Formally Verified Lean→x86-64 Machine Code (`verified_brep_pure_gpr_full_x64.o`):**
   - Only the `43` exported SysV x86-64 pure-GPR leaf functions emitted from `NativeBRepPureGprFull` (`scripts/EmitBRepAsm.lean`) carry kernel-checked Lean proofs (`tier0`, `cert_cond1`, `cert_v2`, `point_in_face`, `uv_arrange`, `shell_export`).
   - The 600-seed fuzz campaign exercised **`35 / 43`** of these symbols across **`431,063`** live calls (and `cad_tracker_regressions_test` exercised **`38 / 43`**).
2. **Unverified C11 Runtime, Certification Orchestration & Fuzzer Oracle:**
   - The C11 runtime and harness (`brep_exact_core.c`, `brep_profiles.c`, `brep_minkowski.c`, `brep_stateful_fuzzer.c`) — including outer `brep_cert_check` orchestration/marshaling, arbitrary-precision bignum & algebraic number-field arithmetic, SSI solvers, Boolean face splitting/selection producers, `brep_export_mesh`, AP214 STEP export, Moller-Trumbore self-intersection checks, and volume monotonicity checks — are **unverified C11** validated empirically, not formally proved.
   - Producer defects (`109` seeds) are caught fail-closed by the combined C11 orchestration + live verified x86-64 leaf checkers (`brep_cert_check`, `leanqbe_brep_check_sheet_topo`, `brep_x64_verify_mesh_out_watertight`).
3. **External Unverified Differential Oracle (`OCCT 7.9.2` / `FreeCAD 1.1.3`):**
   - Used strictly as an empirical third-party cross-check for AP214 STEP ingestion (`BRepCheck`, `BOPCheck`) and independent volume comparison on pure-`Q` primitive chains; OCCT/FreeCAD is neither formally verified nor authoritative over exact arithmetic.
4. **Instrumentation Scope (`600` Uninstrumented Seeds vs. `40`-Seed ASan/UBSan/LSan Sample):**
   - The full `600`-seed campaign ran **uninstrumented** under fork isolation (`0` fatal signals/crashes); uninstrumented runs do not prove absence of UB or memory leaks across all `600` seeds.
   - `ASan + UBSan + LSan` (`detect_leaks=1:halt_on_error=1`) covered a **`40`-seed replay sample** (`20` `VERIFIED_OK` + `20` `CERT_CAUGHT_PRODUCER_BUG`, `0` violations).
   - **`FAIL_CLOSED_UNSUPPORTED` (`76` seeds)** and **`TIMEOUT_HANG` (`116` seeds)** were **not** exercised in the `40`-seed ASan/UBSan/LSan sample (and `TIMEOUT_HANG` seeds are skipped in the bounded 30s ASan replay gate, with any slow ASan `rc=124` timeouts logged explicitly).
5. **Known Coverage Gaps:**
   - **`HYPERBOLOID`:** Covered in unit/mirror regression suites (`T4`), **not** generated in the random stateful CSG fuzzer pool (`0` seeds).
   - **`rdiff` (`OP_RDIFF`):** Supported in the IR, executor, oracle, minimizer, and replay codec, but **not** emitted by `generate_program()` (`0` seeds in the 600-seed campaign).
   - **`transform` (`OP_TRANSFORM`):** Supported in the IR, executor, oracle, minimizer, and replay codec, but **not** emitted as a standalone step by `generate_program()` (`0` seeds; rotations are currently exercised via `ShapeSpec.rot_*` during shape construction).
   - **`TIMEOUT_HANG` (`116 / 600` seeds, `19.3%`):** High timeout rate on curved/algebraic chains (e.g., `Q(sqrt(3))` polar arrays and degree-4 torus SSI) masks deeper downstream states and excludes timed-out seeds from OCCT STEP diffing and ASan replay.

---

## 3. Surface × Contact Coverage Matrix (600-Seed Live Campaign)

Cell format: **`OK / FC / BUG / TO`** = (`VERIFIED_OK` / `FAIL_CLOSED_UNSUPPORTED` / `CERT_CAUGHT_PRODUCER_BUG` / `TIMEOUT_HANG`), with **`0` `CRASH/ASAN`** in every cell. Note that multi-step seeds touch multiple surfaces and contact biases, so totals reflect seed participation in each cell.

| Surface Family | `coplanar_flush` | `coaxial_tangent` | `thin_slit_gap` (`1e-1..1e-5`) | `float_sketch_snap` (15°..345°) | `cross_field_join` (`Q..deg4`) | `mirror_array` (`det=-1`/polar) | `tilted_cut` (Cayley/oblique) | `pinch_edge_vertex` | `minkowski_op` | Overall Status |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`PLANE`** (`571` seeds) | `138/18/27/59` | `88/11/37/49` | `83/16/70/36` | `111/39/48/47` | `77/25/19/57` | `54/12/21/46` | `52/8/18/18` | `25/4/10/12` | `28/24/10/29` | **Verified-OK** (core); bugs in `1e-4` slit + planar `linear_array` mesh (`FUZZ-B11`) |
| **`CYLINDER`** (`435` seeds) | `101/11/22/51` | `77/7/32/49` | `69/16/51/35` | `100/33/44/48` | `49/22/18/47` | `36/7/15/38` | `33/8/12/15` | `19/3/9/11` | `24/18/6/31` | **Verified-OK** (core); bugs in `1e-3` coaxial gap mesh (`FUZZ-B01`), seam tangency (`FUZZ-B05/B06/B07`) |
| **`CONE`** (`201` seeds) | `56/8/13/33` | `32/4/18/34` | `17/2/25/16` | `46/9/27/25` | `19/4/7/27` | `18/4/9/17` | `16/2/6/7` | `8/1/3/5` | `4/4/1/12` | **Verified-OK** (`T54/T55`); bugs in `1e-4` slit (`FUZZ-B02`), `1e-5` coaxial Cond5 (`FUZZ-B04`) |
| **`SPHERE`** (`173` seeds) | `37/2/12/21` | `28/3/18/29` | `15/5/26/21` | `32/7/18/21` | `16/2/7/17` | `7/3/5/19` | `9/2/7/9` | `6/1/2/6` | `17/8/6/25` | **Verified-OK** (`T55/T57b/T59`); bugs in `1e-4` slit Cond3 (`FUZZ-B03`), post-mirror Cond1 (`FUZZ-B10`) |
| **`TORUS`** (`140` seeds) | `38/7/8/37` | `13/1/6/28` | `13/2/11/19` | `36/8/13/35` | `6/2/1/25` | `5/2/2/21` | `7/0/4/8` | `7/0/1/7` | `8/5/3/24` | **Verified-OK** (`T58`/revolve); bugs in torus-torus mesh (`FUZZ-B09`), deg-4 SSI timeout (`FUZZ-H02`) |
| **`HYPERBOLOID`** | *Reg. suite only* | *Reg. suite only* | *Untested in fuzz* | *N/A* | *Reg. suite only* | *Verified (`T4`)* | *Reg. suite only* | *N/A* | *Fail-Closed* | **Verified-OK** on unit/mirror tests; not yet generated in random CSG pool |

---

## 4. Operation × Verification Contract Matrix

| Operation | Seeds Exercised | `VERIFIED_OK` | `FAIL_CLOSED_UNSUPPORTED` | `CERT_CAUGHT_PRODUCER_BUG` | `TIMEOUT_HANG` | `CRASH/ASAN` | Contract Classification |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`init`** (10 shape families) | `600` | `299` | `76` | `109` | `116` | `0` | **Verified-OK / Fail-Closed-Certified** (0 init-only oracle failures; invalid float-snap arcs fail closed cleanly) |
| **`union`** (Boolean `A U B`) | `358` | `162` | `41` | `67` | `88` | `0` | **Verified-OK** with active producer bugs (`FUZZ-B01/B06/B07`) caught fail-closed |
| **`diff`** (Boolean `A \ B`) | `423` | `204` | `38` | `81` | `100` | `0` | **Verified-OK** with active producer bugs (`FUZZ-B01..B05, B08..B10`) caught fail-closed |
| **`rdiff`** (Boolean `B \ A`) | `0` | `0` | `0` | `0` | `0` | `0` | **Known Gap (not generated):** Supported in IR/executor/oracle/replay, not yet emitted by `generate_program()` |
| **`intersect`** (Boolean `A ^ B`) | `160` | `88` | `16` | `19` | `37` | `0` | **Verified-OK** with curved/cross-field Cond4 & mesh bugs caught fail-closed |
| **`mirror`** (Householder `det=-1`) | `75` | `34` | `7` | `10` | `24` | `0` | **Verified-OK** standalone (`48/48`); post-mirror curved UV (`FUZZ-B10`) & `include_orig=true` (`FUZZ-B12b`) caught fail-closed |
| **`polar_array`** (cyclotomic `n=2..6`) | `41` | `11` | `2` | `10` | `18` | `0` | **Self-Catches `BREP_ERR_CERT_FAIL`** (`FUZZ-B12a`) & hangs on overlapping curved `n=3` (`FUZZ-H01`) |
| **`linear_array`** (`n=2..3`) | `32` | `15` | `4` | `4` | `9` | `0` | **Verified-OK** (`T3.1–3.4`); planar odd-triangle mesh bug (`FUZZ-B11`) caught by x86-64 watertight check |
| **`transform`** (standalone rigid xform) | `0` | `0` | `0` | `0` | `0` | `0` | **Known Gap (not generated):** Supported in IR/executor/oracle/replay, not yet emitted as a standalone step by `generate_program()` |
| **`mink_dilate`** (`A (+) B_r`) | `11` | `2` | `8` | `0` | `1` | `0` | **Fail-Closed-Certified** (`0` bugs; unsupported non-polyhedral inputs refuse cleanly) |
| **`mink_open`** (`(A (-) B_r) (+) B_r`) | `9` | `2` | `7` | `0` | `0` | `0` | **Fail-Closed-Certified** (`0` bugs, `0` timeouts; non-rectilinear inputs refuse cleanly) |
| **`mink_close`** (`(A (+) B_r) (-) B_r`) | `9` | `6` | `0` | `0` | `3` | `0` | **Verified-OK** (`0` bugs; 3 timeouts on complex non-convex notch inputs) |
| **`mink_shell`** (`A \ (A (-) B_t)`) | `13` | `3` | `7` | `1` | `2` | `0` | **Fail-Closed-Certified** + 1 self-caught `BREP_ERR_CERT_FAIL` on slit-pocket array (`FUZZ-B12c`) |

---

## 5. Top Delta-Minimized Bugs Discovered (`FUZZ-B01..B12`, `FUZZ-H01..H02`, `FUZZ-OCCT01`)

This catalog records **`18` minimized seeds** grouped into **`16` minimized table rows** (`FUZZ-B01`
and `FUZZ-B10` each list two distinct minimized seeds: `seed_16`/`seed_38` and `seed_112`/`seed_446`)
covering **`14` minimized bug/hang classes** (`FUZZ-B01..B12` with `B12` subdivided into `B12a–c`,
plus `FUZZ-H01..H02`), alongside **`1` unminimized OCCT differential finding** (`FUZZ-OCCT01`,
`seed_223`) — **`15` top-level finding classes / `17` rows total**. Every minimized seed below was
automatically delta-minimized by `minimize_csg_repro.py` from the live 600-seed campaign, verified to
preserve its exact failure signature on `--replay`, and verified to emit a standalone C11 reproducer
that compiles cleanly under `-std=c11 -Wall -Wextra -Werror`.

### A. Combinatorial & Topology Producer Bugs (Caught Fail-Closed by Verified x86-64 `brep_cert_check`)

| Bug ID | Seed (Steps) | Frequency (600 seeds) | Exact Delta-Minimized Reproducer | Verified x86-64 Catch Reason | Actionable Suspected Root Cause (Phase 1/3) |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **`FUZZ-B02`** | `seed_42` (`4 -> 2`) | `15x` (`diff(box)` Cond4) | `ConeZ((0,0), r=[1,0], z=[0,1]) \ Box([0,1] x [0,1/10000] x [0,1])` (`Q`) | `Cond4: naked half-edge 1 on face 0 (no twin)` | Fixed-epsilon UV vertex/edge snapping in planar/conical arrangement merges `1e-4 mm` slit across `+X` seam (generalization of `BUG01` to cones/boxes at `1e-4 mm`). |
| **`FUZZ-B03`** | `seed_491` (`4 -> 2`) | `4x` (`Cond3`) | `Sphere((0,0,0), r=9) \ Box([0,1/10000] x [0,1] x [-9,0])` (`Q`) | `Cond3: output face bijection / orientation mismatch!` | `1e-4 mm` thin slit straddling sphere equator/meridian corrupts sub-face orientation or witness selection bijection. |
| **`FUZZ-B04`** | `seed_93` (`4 -> 2`) | `1x` (`Cond5`) | `ConeZ((0,0), r=[9,0], z=[0,1]) \ CylZ((0,0), r=899999/100000, z=[0,1])` (`Q`) | `Cond5: sheet 0 failed infinity-anchored winding (w_in=0, w_out=0)` | Coaxial `1e-5 mm` cone-cylinder wall separation flips/collapses sheet ray-winding classification (`w_in=0, w_out=0`). |
| **`FUZZ-B05`** | `seed_148` (`6 -> 2`) | `9x` (`diff(cyl)` Cond4) | `Box([-6,1] x [-1,2] x [0,10]) \ CylZ((0,0), r=6, z=[0,10])` (`Q`, pure integers!) | `Cond4: naked half-edge 12 on face 3 (no twin)` | **Pure-integer `Q` tangent contact** at `x = -6, y = 0` (`-X` cylinder quadrant seam tangent to box face `x = -6`) leaves unpaired half-edge on tangent plane/cylinder split. |
| **`FUZZ-B06`** | `seed_10` (`3 -> 3`) | `4x` (`union(cyl)` Cond4) | `Box([-4,1]x[-1,10]x[0,8]) U RotY(45deg, Box([0,1]^3)) U CylZ((0,0), r=3, z=[0,8])` (`Q(sqrt(2))`) | `Cond4: naked half-edge 3 on face 0 (no twin)` | Cross-field `Q(sqrt(2))` flush-cap cylinder union with 45°-tilted plane splits cylinder/plane loop without matching twin HE. |
| **`FUZZ-B07`** | `seed_119` (`3 -> 2`) | `3x` (`profile_arc` Cond4) | `CylZ((0,0), r=2, z=[0,1], phase=30deg) U ProfArc(concave scallop [-4,5]x[0,2]x[0,1], deg=180)` (`Q(sqrt(3))`) | `Cond4: naked half-edge 3 on face 0 (no twin)` | Phase-rotated (`30°`, `Q(sqrt(3))`) cylinder union with concave circular-arc profile wall drops twin on shared/coincident cap seam. |
| **`FUZZ-B10`** | `seed_112`, `seed_446` (`6 -> 4`) | `4x` (`Cond1`) | `((Sphere(8) U CylZ(r=5,z=[0,1])) -> Mirror(y=0)) \ Box([0,1]x[0,1]x[0,10])` (`seed_112`); `((Sphere(10) \ Torus(0,0,10,R=1,r=2)) -> Mirror(x=0)) \ Sphere(10,0,0,r=1)` (`seed_446`) | `Cond1: incomplete input-face UV partition` | Both failing chains apply `brep_make_mirror_plane_rat` (`det=-1`) to a post-Boolean curved solid right before the next Boolean; mirrored curved UV trim orientation/domain breaks subsequent UV face partitioning. |

### B. Triangulation Watertightness Bugs (`brep_cert_check == BREP_OK`, Caught by Verified x86-64 `brep_x64_verify_mesh_out_watertight`)

| Bug ID | Seed (Steps) | Frequency (600 seeds) | Exact Delta-Minimized Reproducer | Verified x86-64 Catch Reason | Actionable Suspected Root Cause (Phase 1/3) |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **`FUZZ-B01`** | `seed_16`, `seed_38` (`5 -> 2`, `4 -> 2`) | **`19x`** (#1 bug!) | `CylZ((0,-1), r=7, z=[0,1]) U CylZ((0,-1), r=6999/1000, z=[0,1])` (`seed_16`); `CylZ((-2,-1), r=8, z=[0,1]) \ CylZ((-2,-1), r=7999/1000, z=[0,1])` (`seed_38`) | `x64_mesh_watertight failed rc=BREP_ERR_CERT_FAIL (F=8..10, T=638..642)` | Coaxial concentric cylinders with `1e-3 mm` radial clearance pass exact B-Rep Cond 1–5, but `brep_export_mesh` vertex-key / cap annulus ear-clipping collapses or duplicates a `1e-3 mm` edge. |
| **`FUZZ-B11`** | `seed_191` (`5 -> 4`) | `2x` (`linear_array` mesh) | `((Box([-4,8]x[-11,7]x[0,1]) -> Mirror(x-y=0)) \ Box([0,1]^3)) -> LinearArray(step=(17,0,0), n=3)` (**Pure Planar `Q`!**) | `x64_mesh_watertight failed rc=BREP_ERR_CERT_FAIL (F=18, T=61)` | **Pure planar solid with odd triangle count (`T=61`, impossible on closed 2-manifold!)** — ultra-minimal planar triangulation / coplanar linear-array merge T-junction defect. |
| **`FUZZ-B08`** | `seed_8` (`6 -> 2`) | `5x` (`revolve` mesh) | `RotX(15deg, Box([0,2]x[1,4]x[-1,10])) \ Revolve(cone+cyl+hemi, r=3, deg=45)` (`Q(sqrt(2),sqrt(3))`) | `x64_mesh_watertight failed rc=BREP_ERR_CERT_FAIL (F=37, T=8517)` | Partial revolve (pole + 45° cap) cut by 15°-tilted box passes B-Rep Cond 1–5, but triangulation around cone/sphere pole + algebraic trim breaks edge pairing (same family as `BUG02`). |
| **`FUZZ-B09`** | `seed_236` (`3 -> 2`) | `1x` (`diff(torus)` mesh) | `Revolve(torus elbow R=4, r=2, deg=90) \ Torus((0,0,0), R=5, r=1)` (`Q`) | `x64_mesh_watertight failed rc=BREP_ERR_CERT_FAIL (F=10, T=2804)` | Torus-torus degree-4 intersection loop passes B-Rep Cond 1–5, but polyline sampling across adjacent toroidal patches produces non-matching mesh boundary edges. |

### C. High-Level Producer Self-Catches, Hangs, and OCCT Differential Findings

| Bug ID | Seed (Steps) | Frequency (600 seeds) | Exact Delta-Minimized Reproducer | Observed Classification / Reason | Actionable Suspected Root Cause (Phase 1/3) |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **`FUZZ-B12a`** | `seed_29` (`6 -> 3`) | `6x` | `ProfArc(rounded rect [-1,8]x[-4,8]x[0,1], r=4) ^ Box([-1,4]x[0,4]x[0,1]) -> PolarArray(origin=(1,0,0), n=4)` | `polar_array rc=BREP_ERR_CERT_FAIL` | Internal Boolean union cert-check inside `brep_make_polar_array_n_rat` catches self-overlapping 90°-rotated arc faces fail-closed. |
| **`FUZZ-B12b`** | `seed_156` (`5 -> 3`) | `2x` | `CylZ((0,0), r=4999/1000, z=[0,1]) \ Box([0,1]x[-3,0]x[0,1]) -> Mirror(2x-y=0, include_orig=true)` | `mirror rc=BREP_ERR_CERT_FAIL` | Internal union of `src U mirror(src)` across oblique plane `2x-y=0` with `r=4.999` cylinder fails cert-check fail-closed. |
| **`FUZZ-B12c`** | `seed_349` (`4 -> 4`) | `1x` | `(Box([-1,4]x[0,4]x[0,1]) \ Box([0,1/1000]x[0,4]x[0,1])) -> PolarArray(n=2) -> MinkShell(t=1/2, open=-Z)` | `mink_shell rc=BREP_ERR_CERT_FAIL` | Thin-wall shelling on multi-component `1e-3 mm` slit-separated polar array triggers internal cert failure fail-closed. |
| **`FUZZ-H01`** | `seed_14` (`5 -> 3`; hangs on step 1) | Part of `116x` timeouts | `ProfArc(rounded rect [0,5]x[0,5]x[0,1], r=2) -> PolarArray(n=3, Z-axis) [-> U Box([0,1]^3) unreached step 2]` (`Q(sqrt(3))`) | `TIMEOUT_HANG` (`> 4s`) | Sequential certified union of overlapping rounded-corner cylinders in `Q(sqrt(3))` explodes exact bignum/SSI runtime on step 1 (`PolarArray(n=3)` alone already exceeds 4s; trailing step 2 `U Box([0,1]^3)` was retained in the 3-step trace because `fail_step == -1` on timeouts; related to `BUG04` unguarded rational polynomial GCD). |
| **`FUZZ-H02`** | `seed_6` (`4 -> 3`) | Part of `116x` timeouts | `Torus((0,0,0), R=2, r=2) \ ProfArc(concave scallop [-5,5]x[0,2]x[0,1]) ^ CayleyY(t=2, Box([0,1]^3))` | `TIMEOUT_HANG` (`> 4s`) | Horn-torus (`R == r`) × curved cylinder + oblique plane degree-4 algebraic SSI blows past 4s budget. |
| **`FUZZ-OCCT01`** | `seed_223` (`3 steps`) | `1 / 43` STEP checked | `CylZ((0,2), r=8, z=[0,14], phase=75deg) \ TrapezoidWedge \ CylZ((6,2), r=2, z=[0,14])` | `OCCT_DIFF_MISMATCH` (`BOPAlgo SelfIntersect`; `BRepCheck=OK`, `Vol err=5.3e-10`) | Internally tangent `r=2` cylinder at `x=6` kisses outer `r=8` cylinder along 1D vertical tangent line `(8,2,[0,14])`, splitting solid into 2 valid closed solids kissing on a 1D edge (same class as `T46b`; exact volume matches to 10 digits). |

---

## 6. How to Run Anti-Surprise CI & Reproduce Any Finding

All build outputs, traces, STEP files, and reports go strictly under `/tmp/phase2_fuzz/` (zero repo dirt):

```bash
# 1. One-command Anti-Surprise CI (regression suites + fuzz campaign + ASan/LSan + OCCT 7.9.2 + ddmin smoke)
bash LeanQbe/T/Examples/BRep/test/run_anti_surprise_ci.sh \
  --out-dir /tmp/phase2_fuzz --seeds 120 --jobs 8 --timeout-sec 8

# 2. Deep 600-seed stateful fuzz campaign (reproduces the full scorecard above)
bash LeanQbe/T/Examples/BRep/test/run_anti_surprise_ci.sh \
  --out-dir /tmp/phase2_fuzz --seed-start 1 --seeds 600 --jobs 16 --timeout-sec 8 --step-every 6 --asan-replays 40

# 3. Replay any saved trace JSON deterministically
/tmp/phase2_fuzz/bin/brep_stateful_fuzzer_x64 \
  --replay /tmp/phase2_fuzz/fuzz/traces/seed_191.json --out-dir /tmp/phase2_fuzz/replay

# 4. Auto delta-minimize any failing trace JSON into minimal JSON + standalone C11 reproducer
python3 -B LeanQbe/T/Examples/BRep/test/minimize_csg_repro.py \
  /tmp/phase2_fuzz/fuzz/traces/seed_191.json \
  --fuzzer /tmp/phase2_fuzz/bin/brep_stateful_fuzzer_x64 \
  --out-json /tmp/phase2_fuzz/minimized/seed_191.min.json \
  --out-c /tmp/phase2_fuzz/minimized/seed_191.min.c
```
