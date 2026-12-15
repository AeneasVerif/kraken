# SolveSpace Verified Exact B-Rep Integration

Drop-in integration connecting the unverified exact algebraic C11 B-Rep engine
(`runtime/brep_exact_core.{h,c}`) and LeanQbe's formally verified x86-64 machine-code
checkers & exact-rational primitives (`NativeBRepPureGprFull` + `NativeBRepExactRat`)
into upstream **SolveSpace**, including:

> **Trust Boundary:** Only the Lean-verified `NativeBRepPureGprFull` (43 fns),
> `NativeBRepExactRat` (47 fns), and `NativeSlvs2Krawczyk` (`56` fns / `6` exported
> symbols, `16,343 B`, `0` relocations) machine-code entrypoints and lifted soundness
> theorems (`NativeBRepSoundness`, `NativeSlvs2KrawczykSoundness`) are inside the formal
> soundness claim. `runtime/brep_exact_core.{h,c}`, `cag_bridge.{h,cpp}`,
> `cag_sketch_builders.*`, and `slvs2_solve_cert.{hpp,cpp}` are unverified C/C++
> producers/serializers checked fail-closed by the verified checkers: in particular,
> `slvs2_solve_cert.cpp` translates SolveSpace's `System::eq` (`Expr*`) trees and
> untrusted candidate `(x*, R, box_rad)` snapshots into the flat `SLVS2` binary tape,
> while verified x86-64 `leanqbe_slvs2_check_krawczyk_iv64` certifies the solved snapshot's
> residual bound, Neumann full row rank, exact `DOF = n_vars - m_eqs`, Krawczyk local
> root existence/uniqueness, and strict domain guards (`div != 0`, `sqrt > 0`, `|asin/acos| < 1`).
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
- `test_slvs2_solve_hook` (26-check live `SLVS2` `System::Solve()` certification & adversarial bug-catch suite)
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

---

## License Summary

See [`./LICENSE`](./LICENSE) for full details:

- **Apache-2.0** (matching the repository root `LICENSE`): applies to all
  clean-room files in this directory (`cag_bridge.{h,cpp}`,
  `cag_sketch_builders.{h,cpp}`, `cag_sketch_internal.h`, `cag_sketch_*.inc`,
  `cag_rat_patch.h`, `cag_sketch_gear_twist.{h,cpp}`, `cag_sketch_r06_r08.{h,cpp}`,
  `r05_gear_test.cpp`, `r06_r08_torture_test.cpp`, `slvs2_solve_cert.{hpp,cpp}`,
  `test_slvs2_solve_hook.cpp`, `verified_interactive_test.cpp`,
  `include/`, `studio/` incl. clean-room `studio/fixtures/*.slvs.txt`, `build_solvespace.sh`,
  `Makefile`, `README.md`).
- **GPL-3.0-or-later**: applies to `solvespace_verified_brep.patch` (derivative
  diff against upstream SolveSpace, which is GPL-3.0-or-later) and any binary
  built by linking against upstream SolveSpace.
