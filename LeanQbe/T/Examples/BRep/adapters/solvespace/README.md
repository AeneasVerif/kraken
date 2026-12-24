# SolveSpace Verified Exact B-Rep Integration

Drop-in integration connecting LeanQbe's formally verified x86-64 B-Rep &
constraint-certification kernels into upstream **SolveSpace**, supporting two
clean build modes:

1. **Stage V5d-2 / Wave G5 Strict Verified-Only Mode (`-DSOLVESPACE_STRICT_VERIFIED_ONLY=ON` /
   `-DBREP_STRICT_VERIFIED_ONLY`, `build_solvespace.sh --strict-verified-only`)**:
   - **Unlinks ALL 9 upstream `src/srf/` `.cpp` B-Rep/Boolean/NURBS files**
     (`boolean.cpp`, `surfinter.cpp`, `curve.cpp`, `surface.cpp`, `merge.cpp`,
     `ratpoly.cpp`, `raycast.cpp`, `shell.cpp`, `triangulate.cpp`) and compiles
     ZERO `brep_exact_core.c` / `cag_bridge.cpp` / `brep_freeform*` / `brep_hlr*` /
     `brep_minkowski*` C11 code.
   - Links **EXCLUSIVELY** against LeanQbe's **19 kernel-verified SysV x86-64
     machine-code objects** (`libvbrep.a` = 18 B-Rep objects + `verified_slvs2_krawczyk_x64.o`
     = **261 defined verified `leanqbe_*` text symbols**, `255` B-Rep + `6` SLVS2):
     `VKernelPoly`, `VKernelAlg`, `VKernelCurvedSsi`, `QuadricCsgProd`,
     `AnalyticTotal`, `VKernelAnalyticBool`, `VKernelCad3D`, `VKernelFillet`, `VKernelHlr`,
     `StepExport` (v2), `StepExportV3`, `StepVerify`, `ProfileProd`, `XformProd`,
     `MinkowskiProd`, `PolyBoolTotal`, `Bsp3D`, `Dcel2D`, and `Slvs2Krawczyk`.
   - Routes all SolveSpace 3D group operations (`EXTRUDE`, `LATHE`, `REVOLVE`,
     `TRANSLATE`, `ROTATE`, `UNION`/`DIFFERENCE`/`INTERSECTION`/`ASSEMBLE`,
     2D HLR, analytic fillets, AP214 Ed.3 / AP242 STEP export gated by
     `NativeBRepStepVerify --strict`, and `SLVS2` `System::Solve()` Krawczyk
     certification) through `cag_vkernel_strict.{hpp,cpp}` +
     `vkernel_strict_{core,hlr_fillet,analytic,analytic_bools}.hpp` +
     clean-room 2D-sketch-only `srf_strict_stub.cpp`, delegating `promote_shell_to_pbt`,
     `analytic_strictly_contains` (closed-form convex containment), and `validate_analytic_cap_loops`
     (2D loop simplicity) LIVE to kernel-verified `leanqbe_brep_vkcad3d_*`!
   - **Strict Fail-Closed Honesty**: unsupported freeform NURBS cubic-Bézier
     sweeps, constant-pitch transcendental helices (`FAIL_CLOSED
     (TRANSCENDENTAL_HELIX)`), mesh-forced groups (`forceToMesh=true` ->
     `FAIL_CLOSED (FORCE_TO_MESH_UNSUPPORTED)`), linked external shells, and
     out-of-domain curved intersections fail closed cleanly with explicit
     diagnostics — ZERO silent fallback to unverified `src/srf/` geometry.
2. **Legacy Hybrid Mode (default `-DENABLE_VERIFIED_BREP=ON`,
   `-DSOLVESPACE_STRICT_VERIFIED_ONLY=OFF`)**:
   - Preserved 100% intact for backward compatibility with `brep_exact_core.c`,
     `cag_bridge.cpp`, `verified_interactive_test`, and `slvs_web_studio.py`.

> **Trust Boundary:** Only the Lean-verified SysV x86-64 machine-code objects
> (`19` strict verified objects = `261` exported `leanqbe_*` symbols in strict
> mode; `NativeBRepPureGprFull`, `NativeBRepExactRat`, and `NativeSlvs2Krawczyk`
> in legacy mode) and their lifted Lean soundness theorems are inside the formal
> soundness claim. The C++17 adapter/marshaling layers
> (`vkernel_strict_{core,hlr_fillet,analytic,analytic_bools}.hpp`,
> `cag_vkernel_strict.{hpp,cpp}`, `srf_strict_stub.cpp`,
> `slvs2_solve_cert.{hpp,cpp}`) are unverified host glue that pack ABI
> descriptors and enforce fail-closed verification on every kernel & STEP output.
> See [`../../README.md`](../../README.md) §1.

- **Live Verified `SLVS2` `System::Solve()` Constraint Certifier (`slvs2_solve_cert.{hpp,cpp}`, `test_slvs2_solve_hook.cpp`):**
  - Hooks kernel-verified SysV x86-64 `leanqbe_slvs2_check_krawczyk_iv64` (emitted on demand by `scripts/EmitSlvs2Asm.lean`, all 13 opcodes `CONST..SQUARE + SIN/COS/ASIN/ACOS`) live right before `System::Solve()` returns `SolveResult::OKAY` (for non-empty `eq.n > 0`).
  - Deduplicates `Expr*` trees into a compact flat topological DAG (rejecting any unsupported `Expr::Op` cleanly as `SLVS2_CERT_UNSUPPORTED_OP`, never silently certifying), partitions active vs free columns via row-equilibrated complete pivoting, computes refined $R \approx J_y(y^*)^{-1}$, and invokes live x86-64 `leanqbe_slvs2_check_krawczyk_iv64` (`< 200 us`/check on algebraic, angular `ANGLE`/`EQUAL_LINE_ARC_LEN`, crank-slider, and real `.slvs` fixtures).
  - Exposes thread-safe, `LC_NUMERIC`-agnostic telemetry (`Slvs2SolveCertStats`) and strict fail-closed mode (`LEANQBE_SLVS2_STRICT=1`), which turns `SLVS1_ERR_{RESIDUAL,RANK,KRAWCZYK,DOMAIN,BAD_WIRE}` directly into `SolveResult::DIDNT_CONVERGE`.
- Live exact algebraic Booleans (`UNION`, `DIFFERENCE`, `INTERSECTION`, `ASSEMBLE`)
  certified by the 5-part proof-carrying `brep_cert_check` checker.
- Track 2 analytic sketch builders (`cag_sketch_builders.{h,cpp}`): general
  circular-arc + multi-hole extrusions, full 360-degree lathes & partial
  revolves, exact rigid transforms, and step-and-repeat patterns.
- Live GTK3 GUI & headless CLI integration with `[V]` / `[F]` / `[X]` group badges,
  configuration checkbox, per-face provenance (`STriangle.meta.face` +
  `SSurface.face`) for 3D face-picking, and exact GeomVert-ID STEP AP214 export.
- Localhost Interactive WebGL Studio (`studio/slvs_web_studio.py` +
  `slvs_studio_worker`) with live constraint-drag sliders, side-by-side
  Verified vs. Upstream A/B toggle, and `SKdNode` leak inspection.
- Exact rational degree-`(3,3)` tensor-product B-Rep & `R05–R08` / `R03` torture builders
  (`cag_rat_patch.h`, `cag_sketch_gear_twist.{h,cpp}`, `cag_sketch_r06_r08.{h,cpp}`,
  `cag_sketch_r06_lathe.inc`, `cag_sketch_r07_arrange.inc`, `cag_sketch_r08_coinc_hourglass.inc`,
  `r05_gear_test.cpp`, `r06_r08_torture_test.cpp`, `test/solvespace_r05_r08_test.cpp`):
  - **`R05a` (`SS-550` `gear90`)**: 8-tooth, $45^\circ$-rotated 2-cubic-Bézier involute
    gear extrusion over exact $\mathbb{Q}(\sqrt{2})$ (`BREP_NF_SQRT2`) with exact bore &
    keyway hole and companion 5-part `brep_cert_check` Boolean certification.
  - **`R05b` (Rational Deg-`(3,3)` $90^\circ$ Helical Gear Twist)**: exact stereographic
    rational degree-`(3,3)` Bézier twist over $\mathbb{Q}(\sqrt{2})$ with exact Cavalieri
    volume match to `R05a` and OCCT/FreeCAD AP214 `RATIONAL_B_SPLINE_SURFACE` export.
  - **`R03` (`helix.zip` Fail-Closed Transcendental Rejection)**: explicit fail-closed
    classification (`ERR_TRANSCENDENTAL_HELIX`, rendered with red `[X]` `FAIL_CLOSED` badge
    in GUI & WebGL Studio) rejecting non-algebraic constant-pitch helices while admitting
    zero-pitch revolves, zero-sweep extrudes, and rational stereographic twists.
  - **`R06` (`SS-315` Cubic-Bézier Lathe Booleans)**: exact stereographic `(1,1,2)` deg-`(2,3)`
    cubic-Bézier lathe differenced against off-axis box & off-axis cylinder with exact SSI.
  - **`R07` (`SS-1152` Self-Intersecting 2D TrueType Glyph Regularization)**: exact `BrepBigRat`
    2D arrangement & `NONZERO`/`EVEN_ODD` winding regularizer verified live via `orient2d_i128` /
    `UvArrange` x86-64 kernels and extruded via `brep_make_extrude_general_rat`.
  - **`R08` (Coincident Cubic-Bézier Union + Hourglass $r=0$ Pinch)**: exact algebraic
    Bernstein control-point coincidence check for curved degree-`(3,1)` cubic-Bézier
    walls, live `leanqbe_brep_coplanar_faces_mergeable` certification on genuinely planar
    coplanar side walls and caps (with full 2-face half-edge loops), plus 2-sheet pinched
    cone and deg-`(2,3)` cubic hourglass lathes.
  - **5 Clean-Room Regression Fixtures (`studio/fixtures/*.slvs.txt`)**: synthetic Apache-2.0
    ASCII fixtures (materialized with SolveSpace's 3-byte magic header into `$BUILD_DIR` by
    `build_solvespace.sh`) reproducing `SS-738`, `SS-1091`, `SS-472`, `SS-550`, and `R03`
    transcendental helix live in `solvespace-cli`, GTK3 `solvespace`, and `slvs_web_studio.py`.
  - *Trust boundary:* `cag_rat_patch.h`, `cag_sketch_gear_twist.{h,cpp}`, and
    `cag_sketch_r06_r08.*` are unverified C++17 geometry producers; topology, mesh
    watertightness, per-face UV-triangle Jacobian winding, 2D arrangement checks, and
    companion Booleans are checked live by kernel-verified LeanQbe x86-64 machine code
    (`-DBREP_LINK_VERIFIED_X64`).

---

## Pinned Upstream SolveSpace Commit

- Repository: `https://github.com/solvespace/solvespace.git`
- Pinned SHA: `01c8e8832613d4ab7574dd0628e64bd4512e4d55`
- Required submodules: `extlib/libdxfrw`, `extlib/mimalloc`

---

## Build Prerequisites (Debian / Ubuntu)

```bash
sudo apt-get update
sudo apt-get install -y \
  build-essential cmake ninja-build git pkg-config python3 \
  libgtkmm-3.0-dev libpangomm-1.4-dev libcairomm-1.0-dev \
  libgl-dev libglu1-mesa-dev libfreetype-dev libfontconfig1-dev \
  libpng-dev zlib1g-dev libjson-c-dev libeigen3-dev libspnav-dev
```

For emitting the kernel-verified x86-64 `.o` files on demand, Lean 4 / `lake`
must be available in `PATH` (or pass `X64_OBJ_DIR=/path/to/prebuilt_objs` to
reuse previously emitted `verified_brep_pure_gpr_full_x64.o`,
`verified_brep_exact_rat_x64.o`, and `verified_slvs2_krawczyk_x64.o`).

---

## One-Command Build

From the LeanQbe repository root:

```bash
bash LeanQbe/T/Examples/BRep/adapters/solvespace/build_solvespace.sh
```

Useful optional environment overrides:

```bash
# Reuse an existing local SolveSpace checkout and pre-emitted verified .o files:
SOLVESPACE_DIR=/path/to/solvespace \
X64_OBJ_DIR=/path/to/verified_x64_obj \
BUILD_DIR=/tmp/leanqbe_solvespace_build \
JOBS=8 \
  bash LeanQbe/T/Examples/BRep/adapters/solvespace/build_solvespace.sh

# Headless-only build (skips GTK3 GUI binary):
ENABLE_GUI=OFF bash LeanQbe/T/Examples/BRep/adapters/solvespace/build_solvespace.sh
```

This builds into `$BUILD_DIR/solvespace_src/build/bin/`:
- `solvespace` (GTK3 GUI, when `ENABLE_GUI=ON`)
- `solvespace-cli` (headless CLI)
- `verified_interactive_test` (headless end-to-end verification + demo generator)
- `test_slvs2_solve_hook` (33-check live `SLVS2` `System::Solve()` certification & adversarial bug-catch suite)
- `slvs_studio_worker` (persistent JSON-lines worker for the WebGL Studio)

---

## Running SolveSpace with the Verified Exact B-Rep Kernel

### 1. GTK3 Interactive GUI

```bash
SOLVESPACE_VERIFIED_BREP=1 /tmp/leanqbe_solvespace_build/solvespace_src/build/bin/solvespace
```

- Set `SOLVESPACE_VERIFIED_BREP=1` (default ON) or `0` to toggle the verified
  kernel from the environment.
- Toggle live at runtime inside the Property Browser:
  - **Configuration** -> `[x] use verified exact B-Rep kernel`
  - **Group info** -> `[x] verified exact B-Rep kernel` (displays live
    `B-Rep: VERIFIED (CERT OK ...)`, `FALLBACK (...)`, or red `FAIL_CLOSED (...)` telemetry)
- In the group tree, solid groups display **`[V]`** when backed by a live
  certified exact B-Rep shell, **`[F]`** when gracefully falling back to
  upstream `SShell`, or red **`[X]`** when explicitly failing closed (e.g.
  `FAIL_CLOSED (TRANSCENDENTAL_HELIX)` on constant-pitch `Group::Type::HELIX`).

### 2. Headless CLI (`solvespace-cli`)

```bash
SOLVESPACE_VERIFIED_BREP=1 \
  /tmp/leanqbe_solvespace_build/solvespace_src/build/bin/solvespace-cli \
  export-surfaces -o /tmp/out.step /path/to/model.slvs
```

### 3. Headless Interactive Verification Suite & Demo Generator

Runs full sketch -> extrude -> 3D ray face-picking -> pocket/boss Booleans ->
watertight STEP round-trip, 20-frame constraint-drag latency benchmark, T12+/T13
coplanar-union staircase, and all 12 upstream `test/group/boolean_*/*.slvs`
cases, and writes `flange_bracket.slvs` and `t13_coplanar_staircase.slvs` into
`$BUILD_DIR/solvespace_src/studio/demos/`:

```bash
/tmp/leanqbe_solvespace_build/solvespace_src/build/bin/verified_interactive_test \
  /tmp/leanqbe_solvespace_build/solvespace_src
```

### 4. Localhost Interactive WebGL Studio

```bash
python3 /tmp/leanqbe_solvespace_build/solvespace_src/studio/slvs_web_studio.py --port 8765
```

Or launch directly from this repository directory by pointing `--build-dir` at
your build workspace:

```bash
python3 LeanQbe/T/Examples/BRep/adapters/solvespace/studio/slvs_web_studio.py \
  --build-dir /tmp/leanqbe_solvespace_build \
  --port 8765
```

Then open `http://127.0.0.1:8765` in a browser to orbit, inspect live
face-picking IDs, drag parametric constraint sliders, and toggle Verified vs.
Upstream side-by-side.

### 5. Standalone `srf_ab_benchmark` Makefile

To build only the headless 51-case head-to-head `srf_ab_benchmark` against an
unpatched local SolveSpace checkout:

```bash
make -C LeanQbe/T/Examples/BRep/adapters/solvespace \
  SOLVESPACE_DIR=/path/to/solvespace \
  X64_OBJ=/path/to/verified_brep_pure_gpr_full_x64.o
```

### 6. Standalone `R05–R08` & `R03` Torture Suite (Zero Upstream Headers Needed)

Compiles cleanly under `-std=c++17 -O3 -Wall -Wextra -Werror` and links live against
kernel-verified `verified_brep_pure_gpr_full_x64.o` (exports 9 AP214 STEP solids verified
`BRepCheck=OK` in FreeCAD 1.1.3):

```bash
make -C LeanQbe/T/Examples/BRep/adapters/solvespace \
  BUILD_DIR=/tmp/r05_r08_build \
  X64_OBJ=/path/to/verified_brep_pure_gpr_full_x64.o r05_r08_test
/tmp/r05_r08_build/solvespace_r05_r08_test --step-dir /tmp/r05_r08_build/step_out
```

### 7. Stage V5d-2 Strict Verified-Only Build & Binary Gate Audit (`-DBREP_STRICT_VERIFIED_ONLY`)

Build real GTK3 `solvespace`, headless `solvespace-cli`, `strict_solvespace_e2e_test`,
and `test_slvs2_solve_hook` with ZERO upstream `src/srf/` Booleans and ZERO
`brep_exact_core.c`:

```bash
# Full strict verified-only SolveSpace build + automatic binary symbol audit:
VERIFIED_X64_OBJ_DIR=/path/to/v5d_x64_objs \
BUILD_DIR=/tmp/leanqbe_solvespace_strict \
JOBS=4 \
  bash LeanQbe/T/Examples/BRep/adapters/solvespace/build_solvespace.sh --strict-verified-only

# Standalone headless CI + ASan+UBSan+LSan (zero upstream SolveSpace headers needed):
make -C LeanQbe/T/Examples/BRep/adapters/solvespace strict_test \
  VERIFIED_X64_OBJ_DIR=/path/to/v5d_x64_objs BUILD_DIR=/tmp/strict_slvs_ci
make -C LeanQbe/T/Examples/BRep/adapters/solvespace strict_test_asan \
  VERIFIED_X64_OBJ_DIR=/path/to/v5d_x64_objs BUILD_DIR=/tmp/strict_slvs_ci

# Audit any built strict binary explicitly:
bash LeanQbe/T/Examples/BRep/adapters/solvespace/check_solvespace_strict_audit.sh \
  /tmp/leanqbe_solvespace_strict/solvespace_src/build_strict/bin/solvespace-cli
```

#### Verified Strict Binary Symbol Audit & Silicon Validation Results

| Binary | `OCCT_LIBS` | `UNVERIFIED_BREP_SYMS` | `UNVERIFIED_SRF_BOOL_SYMS` | `VERIFIED_LEANQBE_SYMS` | Status |
|---|---:|---:|---:|---:|---|
| `solvespace` (GTK3 GUI) | `0` | `0` | `0` | `245` (`239` BRep + `6` SLVS2) | **PASS** |
| `solvespace-cli` (headless CLI) | `0` | `0` | `0` | `245` (`239` BRep + `6` SLVS2) | **PASS** |
| `strict_solvespace_e2e_test` | `0` | `0` | `0` | `245` (`239` BRep + `6` SLVS2) | **PASS** |
| `test_slvs2_solve_hook` | `0` | `0` | `0` | `245` (`239` BRep + `6` SLVS2) | **PASS** |
| `strict_solvespace_vkernel_test` | `0` | `0` | `0` | `261` (`255` BRep + `6` SLVS2) | **PASS** |
| `strict_solvespace_vkernel_test_asan` | `0` | `0` | `0` | `261` (`255` BRep + `6` SLVS2) | **PASS** |

- **Standalone Strict VKernel CI (`make strict_test` + `strict_test_asan`, Wave G5)**:
  - `51/51 PASS` under `LC_ALL=C`, `51/51 PASS` under `LC_ALL=de_DE.utf8`, and `51/51 PASS` under `ASan+UBSan+LSan` (`detect_leaks=1`, `0` findings, `477,569` live x86-64 calls, including live `vkcad3d_promote_poly_to_pbt`, `vkcad3d_check_convex_containment` via `analytic_strictly_contains`, `vkcad3d_check_2d_loop_simple`, `vkcad3d_build_and_regularize`, all `30/30` cyclotomic folds `3..32` across `±X`, `±Y`, `±Z`, chained blind-pocket/flush-boss + through-hole, and colliding/non-overlapping opposing blind-pocket regressions).
  - Audited clean by BOTH `check_solvespace_strict_audit.sh` AND `../../scripts/check_strict_verified_only.sh --expect-v5d --forbid-solvespace-srf` (`261` verified syms = `255` B-Rep + `6` SLVS2, `0` OCCT, `0` unverified B-Rep, `0` `SShell`).
  - **19/19** exported AP214/AP242 STEP solids (polyhedral plate+boss union, Minkowski chamfer, 5-fold cyclotomic polar arrays on `X`/`Y`/`Z`, analytic plate+blind counterbore, chained pocket/boss + through-hole, non-overlapping opposing blind pockets `RelErr=3.84e-15`, cone frustum, sphere, torus, hollow tube, Steinmetz `Cyl ∩ Cyl` `ELLIPSE` SSI, Viviani `Sphere - Cyl` 120 cubic B-splines + 240 PCURVEs, hollow `BREP_WITH_VOIDS` + `WR5`, and `VKernelFillet` `FILLET1`/`FILLET4TOP`/`ROUNDED`) passed **FreeCAD 1.1.3 / OCCT 7.9 `BRepCheck=OK + BOPCheck=OK`** (`RelErr <= 1.46e-07`, `MaxTol <= 1.56e-06`, `1.00e-07` on 15/19).
- **Real Compiled Strict SolveSpace E2E (`strict_solvespace_e2e_test` + `test_slvs2_solve_hook` + `solvespace-cli`)**:
  - `55/55 PASS` under `LC_ALL=C` and `55/55 PASS` under `LC_ALL=de_DE.utf8` (`15,001` live x86-64 calls; `382/383` live `SLVS2` `System::Solve()` Krawczyk certifications).
  - `test_slvs2_solve_hook`: `33/33 PASS` (including 50/50 crank-slider `OK_KRAWCZYK` at `133.4 us/check` and 5/5 real `.slvs` fixtures `17/17 OK_KRAWCZYK` at `59.6 us/check`).
  - **18/18** real SolveSpace `StepFileWriter::ExportSurfacesTo` STEP solids (chained 3-feature flange bracket `RelErr=2.93e-15`, T12+/T13 staircase, torus lathe, 6-fold cyclotomic polar rotate, 3x linear translate, upstream `boolean_coplanar_union`, 6 real OSS CAD Corpus `.slvs` **verified prefix** solids, chained boss+through-hole, certified hollow sphere `BREP_WITH_VOIDS`, `TWO_SIDED [-22.5°, +22.5°]` partial revolve, `TWO_SIDED` 4-copy `90°` polar rotate, and `n_fold=19` `k_mult={10,11}` obtuse half-angle polar rotates) passed **FreeCAD 1.1.3 / OCCT 7.9 `BRepCheck=OK + BOPCheck=OK`** under BOTH `LC_ALL=C` and `LC_ALL=de_DE.utf8` (`MaxTol = 1.00e-07` on 13/18, max `8.47e-07`; `0` leaks on every verified mesh).
  - All 8 real OSS CAD Corpus `.slvs` models loaded with 0 crashes: **6/8** models exported verified **prefix** `StepVerify --strict` + FreeCAD-clean STEP solids (**`7/72`** solid groups strict-verified with `0` leaks), while the remaining `65/72` solid groups (unsupported curved revolves, curved Booleans, and `forceToMesh=true` mesh-forced groups) failed closed cleanly (`FAIL_CLOSED (...)`).
  - `r03_transcendental_helix.slvs`, cubic-Bézier extrusions, and `forceToMesh=true` groups failed closed strictly (`FAIL_CLOSED (TRANSCENDENTAL_HELIX)`, `FAIL_CLOSED (UNSUPPORTED_CUBIC_BEZIER)`, `FAIL_CLOSED (FORCE_TO_MESH_UNSUPPORTED)`).

---

## License Summary

See [`./LICENSE`](./LICENSE) for full details:

- **Apache-2.0** (matching the repository root `LICENSE`): applies to all
  clean-room files in this directory (`vkernel_strict_core.hpp`,
  `vkernel_strict_hlr_fillet.hpp`, `vkernel_strict_analytic.hpp`,
  `vkernel_strict_analytic_bools.hpp`, `cag_vkernel_strict.{hpp,cpp}`,
  `srf_strict_stub.cpp`, `strict_solvespace_vkernel_test.cpp`,
  `strict_solvespace_e2e_test.cpp`, `check_solvespace_strict_audit.sh`,
  `cag_bridge.{h,cpp}`, `cag_sketch_builders.{h,cpp}`, `cag_sketch_internal.h`,
  `cag_sketch_*.inc`, `cag_rat_patch.h`, `cag_sketch_gear_twist.{h,cpp}`,
  `cag_sketch_r06_r08.{h,cpp}`, `r05_gear_test.cpp`, `r06_r08_torture_test.cpp`,
  `slvs2_solve_cert.{hpp,cpp}`, `test_slvs2_solve_hook.cpp`,
  `verified_interactive_test.cpp`, `include/`, `studio/` incl. clean-room
  `studio/fixtures/*.slvs.txt`, `build_solvespace.sh`, `Makefile`, `README.md`).
- **GPL-3.0-or-later**: applies to `solvespace_verified_brep.patch` (derivative
  diff against upstream SolveSpace, which is GPL-3.0-or-later) and any binary
  built by linking against upstream SolveSpace.
