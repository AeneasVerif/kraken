<!--
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Anti-Surprise CI: Surface × Contact × Operation Coverage Matrix

Empirical verification and bug-discovery ledger for LeanQbe B-Rep (updated in Phase 2B on
`feat/phase2b-fuzz-bugfixes` off `523a41492`, preserving historical `2c8b9c652` baseline),
produced by the Phase 2 Anti-Surprise CI toolchain:
- **Stateful Degeneracy-Biased CSG + Float-Sketch Fuzzer:** [`brep_stateful_fuzzer.c`](brep_stateful_fuzzer.c) + [`brep_stateful_fuzzer_ir.h`](brep_stateful_fuzzer_ir.h)
- **Automated Delta-Minimizer (`ddmin` + C11 repro emitter):** [`minimize_csg_repro.py`](minimize_csg_repro.py)
- **OCCT 7.9.2 / FreeCAD 1.1.3 Differential Oracle:** [`verify_fuzz_occt.py`](verify_fuzz_occt.py)
- **Phase 2B Fuzzer-Driven Producer Bugfix Regression Suite:** [`phase2b_fuzz_regressions_test.c`](phase2b_fuzz_regressions_test.c)
- **One-Command Anti-Surprise CI Runner:** [`run_anti_surprise_ci.sh`](run_anti_surprise_ci.sh)

---

## 1. Live Campaign & Regression Gate Scorecard (Phase 2B After Fixes vs. `523a41492` Baseline)

### 1a. 600-Seed Stateful Fuzzer A/B Comparison (`seeds 1..600`, `--jobs 16 --timeout-sec 8 --step-every 6`)

| Metric | Historical (`2c8b9c652`) | Before (`523a41492`, Phase 1A base) | **After (Phase 2B Bugfixes)** | Delta (After vs. `523a41492`) |
| :--- | :---: | :---: | :---: | :---: |
| **`VERIFIED_OK`** | `299` (`49.8%`) | `292` (`48.7%`) | **`329` (`54.8%`)** | **`+37` (`+12.7%`)** |
| **`FAIL_CLOSED_UNSUPPORTED`** | `76` (`12.7%`) | `44` (`7.3%`) | **`48` (`8.0%`)** | `+4` |
| **`CERT_CAUGHT_PRODUCER_BUG`** | `109` (`18.2%`) | `120` (`20.0%`) | **`94` (`15.7%`)** | **`-26` (`-21.7%`)** |
| **`TIMEOUT_HANG`** (`> 8s`) | `116` (`19.3%`) | `144` (`24.0%`) | **`129` (`21.5%`)** | **`-15` (`-10.4%`)** |
| **`CRASH/ASAN`** | `0` | `0` | **`0`** | **`0`** |
| **Wall Time (`16` workers)** | `82.27s` | `100.66s` | **`94.71s`** | `-5.95s` |
| **Live Verified x86-64 Calls** (`35 / 43` syms) | `431,063` | `400,393` | **`453,132`** | **`+52,739`** |
| **Per-Seed Regressions** (`OK/FC -> BUG/TO`) | — | — | **`0` / `600`** | `22` `BUG->OK/FC`, `19` `TO->OK/FC`, `5` `TO->BUG`, `9` `BUG->TO` |

*Note on `2c8b9c652` vs. `523a41492`: Phase 1A (`523a41492`) introduced Cayley rational arc snapping, converting `~32` formerly `FAIL_CLOSED_UNSUPPORTED` float-sketch seeds into live geometry that exercised deeper Boolean/meshing code paths. Phase 2B delivers **`0` per-seed regressions** relative to `523a41492` while eliminating **`26` net producer bugs** and **`15` net timeouts**.*

### 1b. Complete Regression & Oracle Gate Scorecard (Phase 2B)

| Verification Gate | Result | Empirical Telemetry |
| :--- | :--- | :--- |
| **`brep_profiles_test`** (live x86-64) | **`49 / 49` PASS** (`0` FAIL) | `7,705` live verified x86-64 calls across `35 / 43` distinct symbols |
| **`brep_minkowski_test`** + OCCT 7.9.2 | **`31 / 31` PASS**, **`21 / 21` STEP PASS** | `12,858` live verified x86-64 calls (`29 / 43` symbols); strict `BRepCheck=OK` + `BOPCheck=OK` |
| **`brep_4part_assembly_test`** (live x86-64) | **`40 / 40` PASS** (`0` FAIL) | `50,441` live verified x86-64 calls (`29 / 43` symbols); all 4 3D-printed parts watertight |
| **`cad_tracker_regressions_test`** (`T44–T59`) + OCCT 7.9.2 | **`16 / 16` PASS** (`23 / 23` sub-checks), **`3 / 3` `BUG01–03` caught**, **`22 / 22` STEP PASS** | `11,124` live verified x86-64 calls (`38 / 43` symbols) |
| **`occt_hlr_regressions_test`** (`T60–T62`) | **`7 / 7` PASS** (`0` FAIL) | Exact analytic AP214 STEP export + live verified x86-64 topology/watertightness |
| **`phase2b_fuzz_regressions_test`** (`BUG04`, `FUZZ-B01/B05/B10/B11`) + OCCT 7.9.2 + ASan/UBSan/LSan | **`9 / 9` PASS** (`0` FAIL), **`8 / 8` STEP PASS**, **`0` ASan/UBSan/LSan errors/leaks** | `5,168` live verified x86-64 calls (`30 / 43` symbols); `8 / 8` `BRepCheck=OK`, `6 / 8` strict `BOPCheck=OK` (`0..7.6e-11` vol err) |
| **`t25_mt_stress`** (8 threads × 2 rounds) | **`64 / 64` T22 adversarial rejects**, **BIT-IDENTICAL PASS** | `77,840` live verified x86-64 calls (`34 / 43` symbols), `1,536` coplanar merges |
| **600-Seed Stateful Fuzz Campaign** (`seeds 1..600`, `16` workers, `94.71s`, **uninstrumented** fork-isolated) | **`329` `VERIFIED_OK`** · **`48` `FAIL_CLOSED_UNSUPPORTED`** · **`94` `CERT_CAUGHT_PRODUCER_BUG`** · **`129` `TIMEOUT_HANG`** · **`0` `CRASH/ASAN`** | **`453,132`** live verified x86-64 calls (`35 / 43` symbols in `verified_brep_pure_gpr_full_x64.o`: `tier0=265759, cond1=4194, certv2=3131, pif=20896, uv=121412, export=37740`) |
| **ASan + UBSan + LSan Replay Gate** (`40`-seed sample, `ASAN_OPTIONS=detect_leaks=1`) | **`36 / 36` completed PASS** (`4` 30s ASan timeouts: `seed_103`, `seed_235`, `seed_44`, `seed_46`; **`0` leaks, `0` UB, `0` heap/stack errors**) | Sampled `20` `VERIFIED_OK` + `20` `CERT_CAUGHT_PRODUCER_BUG` traces replayed in-process (`FAIL_CLOSED_UNSUPPORTED` & `TIMEOUT_HANG` seeds not in this sample) |
| **OCCT 7.9.2 / FreeCAD 1.1.3 Differential Oracle** (`verify_fuzz_occt.py`, external unverified oracle) | **`44 / 46` strict `OCCT_OK`** (`46 / 46` `BRepCheck=OK` & exact volume); **`2` `OCCT_DIFF_MISMATCH`** (`seed_7`, `seed_223`); **`8 / 8` Native OCCT CSG match** | `100%` `BRepCheck=OK` & volume agreement on all `46` sampled verified STEP files (`seed_7` `err=2.2e-12`, `seed_223` `err=5.3e-10`; both 1D tangent-pinch contacts) |
| **Automated Delta-Minimizer** (`minimize_csg_repro.py`) | **`18` minimized seeds** cataloged + CI smoke PASS (`seed_25`, `3 -> 2` steps, `54` evals) | Emitted standalone `.min.c` reproducers compile with `-std=c11 -Wall -Wextra -Werror` and match fuzzer oracle checks |

---

## 2. Explicit Verified-vs-Unverified Trust Boundary & Coverage Gaps

To avoid conflating formally proved guarantees with empirical testing, the Phase 2 stack separates cleanly into three trust layers and explicit empirical boundaries:

1. **Formally Verified Lean→x86-64 Machine Code (`verified_brep_pure_gpr_full_x64.o`):**
   - Only the `43` exported SysV x86-64 pure-GPR leaf functions emitted from `NativeBRepPureGprFull` (`scripts/EmitBRepAsm.lean`) carry kernel-checked Lean proofs (`tier0`, `cert_cond1`, `cert_v2`, `point_in_face`, `uv_arrange`, `shell_export`).
   - The Phase 2B 600-seed fuzz campaign exercised **`35 / 43`** of these symbols across **`453,132`** live calls (and `cad_tracker_regressions_test` exercised **`38 / 43`**).
2. **Unverified C11 Runtime, Certification Orchestration & Fuzzer Oracle:**
   - The C11 runtime and harness (`brep_exact_core.c`, `brep_profiles.c`, `brep_minkowski.c`, `brep_stateful_fuzzer.c`) — including outer `brep_cert_check` orchestration/marshaling, arbitrary-precision bignum & algebraic number-field arithmetic, SSI solvers, Boolean face splitting/selection producers, `brep_export_mesh`, AP214 STEP export, Moller-Trumbore self-intersection checks, and volume monotonicity checks — are **unverified C11** validated empirically, not formally proved.
   - Producer defects (`94` remaining seeds in Phase 2B, down from `120` on `523a41492`) are caught fail-closed by the combined C11 orchestration + live verified x86-64 leaf checkers (`brep_cert_check`, `leanqbe_brep_check_sheet_topo`, `brep_x64_verify_mesh_out_watertight`).
3. **External Unverified Differential Oracle (`OCCT 7.9.2` / `FreeCAD 1.1.3`):**
   - Used strictly as an empirical third-party cross-check for AP214 STEP ingestion (`BRepCheck`, `BOPCheck`) and independent volume comparison on pure-`Q` primitive chains; OCCT/FreeCAD is neither formally verified nor authoritative over exact arithmetic.
4. **Instrumentation Scope (`600` Uninstrumented Seeds vs. `40`-Seed ASan/UBSan/LSan Sample):**
   - The full `600`-seed campaign ran **uninstrumented** under fork isolation (`0` fatal signals/crashes); uninstrumented runs do not prove absence of UB or memory leaks across all `600` seeds.
   - `ASan + UBSan + LSan` (`detect_leaks=1:halt_on_error=1`) covered a **`40`-seed replay sample** (`20` `VERIFIED_OK` + `20` `CERT_CAUGHT_PRODUCER_BUG`: `36` completed cleanly, `4` hit the 30s ASan timeout `rc=124` on `seed_103`, `seed_235`, `seed_44`, `seed_46`; **`0` memory/UB/leak violations**), plus all `9 / 9` checks of `phase2b_fuzz_regressions_test` (`0` leaks, `0` UB).
   - **`FAIL_CLOSED_UNSUPPORTED` (`48` seeds)** and **`TIMEOUT_HANG` (`129` seeds)** were **not** exercised in the `40`-seed ASan/UBSan/LSan sample.
5. **Known Coverage Gaps:**
   - **`HYPERBOLOID`:** Covered in unit/mirror regression suites (`T4`), **not** generated in the random stateful CSG fuzzer pool (`0` seeds).
   - **`rdiff` (`OP_RDIFF`):** Supported in the IR, executor, oracle, minimizer, and replay codec, but **not** emitted by `generate_program()` (`0` seeds in the 600-seed campaign).
   - **`transform` (`OP_TRANSFORM`):** Supported in the IR, executor, oracle, minimizer, and replay codec, but **not** emitted as a standalone step by `generate_program()` (`0` seeds; rotations are currently exercised via `ShapeSpec.rot_*` during shape construction).
   - **`TIMEOUT_HANG` (`129 / 600` seeds, `21.5%`, down from `144` on `523a41492`):** High timeout rate on curved/algebraic chains (e.g., `Q(sqrt(3))` polar arrays and degree-4 torus SSI) masks deeper downstream states and excludes timed-out seeds from OCCT STEP diffing and ASan replay.

---

## 3. Surface × Contact Coverage Matrix (Phase 2B 600-Seed Live Campaign)

Cell format: **`OK / FC / BUG / TO`** = (`VERIFIED_OK` / `FAIL_CLOSED_UNSUPPORTED` / `CERT_CAUGHT_PRODUCER_BUG` / `TIMEOUT_HANG`), with **`0` `CRASH/ASAN`** in every cell. Note that multi-step seeds touch multiple surfaces and contact biases, so totals reflect seed participation in each cell.

| Surface Family | `coplanar_flush` | `coaxial_tangent` | `thin_slit_gap` (`1e-1..1e-5`) | `float_sketch_snap` (15°..345°) | `cross_field_join` (`Q..deg4`) | `mirror_array` (`det=-1`/polar) | `tilted_cut` (Cayley/oblique) | `pinch_edge_vertex` | `minkowski_op` | Overall Status |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`PLANE`** (`579` seeds) | `152/15/28/61` | `100/10/30/53` | `98/13/53/44` | `127/21/57/56` | `94/20/11/57` | `61/12/17/57` | `59/4/14/22` | `31/3/6/13` | `29/26/10/30` | **Verified-OK** (core + `FUZZ-B11` multi-hole bridge FIXED); remaining bugs in `1e-4` slit |
| **`CYLINDER`** (`455` seeds) | `114/11/23/58` | `89/7/25/54` | `84/13/35/47` | `116/21/53/58` | `65/17/10/51` | `42/7/11/50` | `40/4/8/19` | `25/2/5/12` | `25/20/6/33` | **Verified-OK** (core + `FUZZ-B01` thin-gap & small-chord mesh, `FUZZ-B05` `-X` seam, `FUZZ-B06` `seed_10`, tangent `seed_62/116` FIXED) |
| **`CONE`** (`206` seeds) | `65/7/12/35` | `37/5/15/33` | `20/3/21/20` | `54/5/25/27` | `26/3/4/27` | `19/3/7/21` | `18/1/5/8` | `12/0/1/5` | `4/5/0/13` | **Verified-OK** (`T54/T55`); bugs in `1e-4` slit (`FUZZ-B02`), `1e-5` coaxial Cond5 (`FUZZ-B04`) |
| **`SPHERE`** (`177` seeds) | `45/2/6/23` | `32/5/13/34` | `22/4/21/25` | `40/4/15/25` | `22/2/4/18` | `10/3/3/22` | `12/2/5/9` | `9/1/1/5` | `18/8/6/25` | **Verified-OK** (`T55/T57b/T59` + `FUZZ-B10` post-mirror Cond1 FIXED); remaining bug in `1e-4` slit Cond3 (`FUZZ-B03`) |
| **`TORUS`** (`150` seeds) | `42/6/7/42` | `15/2/5/27` | `15/3/10/23` | `40/8/14/38` | `10/2/1/27` | `7/2/1/24` | `8/0/4/9` | `7/0/1/7` | `8/7/3/24` | **Verified-OK** (`T58`/revolve + `FUZZ-B10` mirrored spindle torus FIXED); remaining bugs in torus-torus mesh (`FUZZ-B09`), deg-4 SSI timeout (`FUZZ-H02`) |
| **`HYPERBOLOID`** | *Reg. suite only* | *Reg. suite only* | *Untested in fuzz* | *N/A* | *Reg. suite only* | *Verified (`T4`)* | *Reg. suite only* | *N/A* | *Fail-Closed* | **Verified-OK** on unit/mirror tests; not yet generated in random CSG pool |

---

## 4. Operation × Verification Contract Matrix (Phase 2B)

| Operation | Seeds Exercised | `VERIFIED_OK` | `FAIL_CLOSED_UNSUPPORTED` | `CERT_CAUGHT_PRODUCER_BUG` | `TIMEOUT_HANG` | `CRASH/ASAN` | Contract Classification |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`init`** (10 shape families) | `600` | `329` | `48` | `94` | `129` | `0` | **Verified-OK / Fail-Closed-Certified** (0 init-only oracle failures; Cayley arc snap + clean fail-closed) |
| **`union`** (Boolean `A U B`) | `369` | `184` | `26` | `57` | `102` | `0` | **Verified-OK** (`FUZZ-B01`/`B06` FIXED; remaining `FUZZ-B07` caught fail-closed) |
| **`diff`** (Boolean `A \ B`) | `433` | `229` | `25` | `68` | `111` | `0` | **Verified-OK** (`FUZZ-B01`/`B05`/`B10` FIXED; remaining `B02..B04, B08..B09` caught fail-closed) |
| **`rdiff`** (Boolean `B \ A`) | `0` | `0` | `0` | `0` | `0` | `0` | **Known Gap (not generated):** Supported in IR/executor/oracle/replay, not yet emitted by `generate_program()` |
| **`intersect`** (Boolean `A ^ B`) | `171` | `101` | `12` | `16` | `42` | `0` | **Verified-OK** with curved/cross-field Cond4 & mesh bugs caught fail-closed |
| **`mirror`** (Householder `det=-1`) | `80` | `37` | `6` | `6` | `31` | `0` | **Verified-OK** (`49/49` + post-mirror curved UV `FUZZ-B10` FIXED; `include_orig=true` `FUZZ-B12b` caught fail-closed) |
| **`polar_array`** (cyclotomic `n=2..6`) | `47` | `12` | `4` | `9` | `22` | `0` | **Self-Catches `BREP_ERR_CERT_FAIL`** (`FUZZ-B12a`) & hangs on overlapping curved `n=3` (`FUZZ-H01`) |
| **`linear_array`** (`n=2..3`) | `36` | `19` | `2` | `3` | `12` | `0` | **Verified-OK** (`T3.1–3.4` + multi-hole planar `FUZZ-B11` FIXED) |
| **`transform`** (standalone rigid xform) | `0` | `0` | `0` | `0` | `0` | `0` | **Known Gap (not generated):** Supported in IR/executor/oracle/replay, not yet emitted as a standalone step by `generate_program()` |
| **`mink_dilate`** (`A (+) B_r`) | `13` | `2` | `9` | `0` | `2` | `0` | **Fail-Closed-Certified** (`0` bugs; unsupported non-polyhedral inputs refuse cleanly) |
| **`mink_open`** (`(A (-) B_r) (+) B_r`) | `12` | `2` | `9` | `0` | `1` | `0` | **Fail-Closed-Certified** (`0` bugs; non-rectilinear inputs refuse cleanly) |
| **`mink_close`** (`(A (+) B_r) (-) B_r`) | `10` | `5` | `1` | `0` | `4` | `0` | **Verified-OK** (`0` bugs; timeouts on complex non-convex notch inputs) |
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
| **`FUZZ-B05`** *(FIXED Phase 2B)* | `seed_148` (`6 -> 2`) | `9x` (`diff(cyl)` Cond4) | `Box([-6,1] x [-1,2] x [0,10]) \ CylZ((0,0), r=6, z=[0,10])` (`Q`, pure integers!) | **FIXED** (`R_FUZZ_B05`, `BREP_OK` + `WT=OK` + FreeCAD `BRepCheck=OK`, `err=3.3e-14`) | Root cause: `shell_imprint_vertices_on_edges` & `uvseg_alg_eval_v_at_rat` allowed f64-rounded `ug` at irrational critical endpoint `x=-sqrt(35)` to bleed `4e-19` outside `(u_lo, u_hi)`, jumping `qrts[rank]` onto the opposite circle branch. Fixed via exact `ra_cmp` open-interval guards! |
| **`FUZZ-B06`** *(FIXED Phase 2B)* | `seed_10` (`3 -> 3`) | `4x` (`union(cyl)` Cond4) | `Box([-4,1]x[-1,10]x[0,8]) U RotY(45deg, Box([0,1]^3)) U CylZ((0,0), r=3, z=[0,8])` (`Q(sqrt(2))`) | **FIXED** (`seed_10` now `VERIFIED_OK` in 600-seed campaign!) | Same `shell_imprint_vertices_on_edges` / `uvseg_alg_eval_v_at_rat` out-of-slab branch-jump root cause as `FUZZ-B05`; resolved by exact `ra_cmp` open-interval guards. |
| **`FUZZ-B07`** | `seed_119` (`3 -> 2`) | `3x` (`profile_arc` Cond4) | `CylZ((0,0), r=2, z=[0,1], phase=30deg) U ProfArc(concave scallop [-4,5]x[0,2]x[0,1], deg=180)` (`Q(sqrt(3))`) | `Cond4: naked half-edge 3 on face 0 (no twin)` | Phase-rotated (`30°`, `Q(sqrt(3))`) cylinder union with concave circular-arc profile wall drops twin on shared/coincident cap seam. |
| **`FUZZ-B10`** *(FIXED Phase 2B)* | `seed_112`, `seed_446` (`6 -> 4`) | `4x` (`Cond1`) | `((Sphere(8) U CylZ(r=5,z=[0,1])) -> Mirror(y=0)) \ Box([0,1]x[0,1]x[0,10])` (`seed_112`); `((Sphere(10) \ Torus(0,0,10,R=1,r=2)) -> Mirror(x=0)) \ Sphere(10,0,0,r=1)` (`seed_446`) | **FIXED** (`R_FUZZ_B10a/b`, both `BREP_OK` + `WT=OK` + FreeCAD `BRepCheck=OK`; `seed_112` & `seed_446` now `VERIFIED_OK`!) | Root cause: `brep_make_mirror_plane_nf` Map 2 (`CONE`/`SPHERE`/`TORUS`) dropped `se->curve_g` on horizontal/vertical `BREP_UV_SEG_LINE` trims with irrational `BrepRealAlg` endpoints (e.g. `v=8-3*sqrt(7)`). Fixed by preserving/transforming `curve_g` via `prof_p2_mirror_u_mobius` + `uv_arrange_face` `v0.poly` defense-in-depth! |

### B. Triangulation Watertightness Bugs (`brep_cert_check == BREP_OK`, Caught by Verified x86-64 `brep_x64_verify_mesh_out_watertight`)

| Bug ID | Seed (Steps) | Frequency (600 seeds) | Exact Delta-Minimized Reproducer | Verified x86-64 Catch Reason | Actionable Root Cause / Phase 2B Fix |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **`FUZZ-B01`** *(FIXED Phase 2B)* | `seed_16`, `seed_38` (`5 -> 2`, `4 -> 2`) | **`19x`** (#1 bug!) | `CylZ((0,-1), r=7, z=[0,1]) U CylZ((0,-1), r=6999/1000, z=[0,1])` (`seed_16`); `CylZ((-2,-1), r=8, z=[0,1]) \ CylZ((-2,-1), r=7999/1000, z=[0,1])` (`seed_38`) | **FIXED** (`R_FUZZ_B01a/b/c`, `BREP_OK` + `WT=OK` + FreeCAD `BRepCheck=OK` + `BOPCheck=OK`, `err <= 2.15e-13`; `R_FUZZ_B01b` mesh vol `+14.7%`; tangent `seed_62`/`116` also `VERIFIED_OK`!) | Root cause: fixed 16-segment outer circle chord sagitta (`~0.0085 mm`) exceeded `1e-3 mm` radial clearance, crossing the inner circle in 2D UV (uniform vs. cosine-clustered mismatch crossed internally tangent circles; `chord3d < 0.02` curves were trapped at 4 steps). Fixed via explicit `force_steps` in `sample_uvseg_3d` + symmetric planar outer/hole refinement in `shell_refine_crossing_gcurves` + cosine endpoint grading on shared-vertex tangencies! |
| **`FUZZ-B11`** *(FIXED Phase 2B)* | `seed_191` (`5 -> 4`) | `2x` (`linear_array` mesh) | `((Box([-4,8]x[-11,7]x[0,1]) -> Mirror(x-y=0)) \ Box([0,1]^3)) -> LinearArray(step=(17,0,0), n=3)` (**Pure Planar `Q`!**) | **FIXED** (`R_FUZZ_B11`, `F=18, T=72` even, `Vol=621.0`, `MT=0`, `WT=OK`, FreeCAD `BRepCheck=OK` + `BOPCheck=OK`, `err=0.0`; `seed_191` now `VERIFIED_OK`!) | Root cause: `bridge_hole_into_outer` overwrote `bridge_oi` with an earlier duplicate copy of vertex `P` from a previous hole's bridge, twisting multi-hole bridges across each other. Fixed with `pt_in_vertex_cone` angular-sector containment, upward-edge ray casting, duplicate-`P` exclusion, and `ray_enters_tri_wedge` duplicate-corner guard in `ear_clip_polygon_simple`! |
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
