# Dune 3D Zero-OpenCASCADE Verified Exact B-Rep Integration (`adapters/dune3d/`)

Full live **100% OpenCASCADE-free** integration replacing OpenCASCADE (`SolidModelOcc`,
`HLRBRep_Algo`, `TopoDS_Shape`, `STEPCAFControl_Writer`, `BRepFilletAPI_*`,
`BRepOffsetAPI_*`, and ALL `libTK*` / `libocct*` libraries) in **Dune 3D** with LeanQbe's
exact algebraic B-Rep runtime (`brep_exact_core`, `brep_profiles`, `brep_minkowski`,
`brep_hlr`, `brep_freeform`) and live kernel-verified SysV x86-64 machine-code checkers
(`NativeBRepPureGprFull`, `NativeBRepExactRat`, `NativeBRepBezierCert`), plus a lightweight
standalone headless benchmark adapter requiring no GTK4 dependencies.

> **Trust Boundary:** This directory supports **two** zero-OpenCASCADE build modes:
> 1. **Stage V1b/V5c/V5d/Wave G5/Stage P5/Tracks A–G/Extensions 1–3 Strict Verified-Only (`--strict-verified-only`, `-DBREP_STRICT_VERIFIED_ONLY`, `SolidModelStrictVerified`):**
>    Links **ZERO OpenCASCADE** and **ZERO unverified C11 B-Rep producer files** — exclusively
>    `28` Lean-verified SysV x86-64 `.o` images (`libvbrep.a` = `27` B-Rep `.o`s / `329` `leanqbe_brep_*`
>    symbols + `verified_slvs2_krawczyk_x64.o` = `6` `leanqbe_slvs2_*` symbols -> **`335` verified symbols**,
>    audited fail-closed by `../../scripts/check_strict_verified_only.sh --expect-v5d`):
>    `NativeBRep{ProfileProd,XformProd,MinkowskiProd,Bsp3D,PolyBoolTotal,Dcel2D,VKernelPoly,VKernelAlg,VKernelCurvedSsi,QuadricCsgProd,AnalyticTotal,VKernelAnalyticBool,VKernelAnalyticXform,VKernelCurvedBool,VKernelCurvedEval,VKernelSsiTrace,VKernelCad3D,VKernelHlr,VKernelFillet,StepExport,StepExportV3,StepVerify,StepImport,NurbsSsi,FreeformProd,HelixSweep,ShellOffset}` + `NativeSlvs2Krawczyk`.
>    Only those `28` verified machine-code objects and their Lean theorems are inside the formal
>    soundness claim; Tracks A–E & Extensions 1–3 wire live verified ISO 10303-21 STEP import (`NativeBRepStepImport`,
>    replacing the `STEPImporter` stub and verified live on 19.8 MB `dune3d/samples/brd.step`), curved
>    countersink chamfers & toroidal/dihedral fillets (`NativeBRepVKernelFillet` v2), curved arrays &
>    mirrors (`NativeBRepVKernelAnalyticXform`), fail-closed 128-bit curved evaluation (`NativeBRepVKernelCurvedEval`)
>    & live pure-integer curved SSI curve tracing (`NativeBRepVKernelSsiTrace`), verified freeform Bézier extrude /
>    cubic NURBS loft / Bishop-frame pipe sweep (`NativeBRepFreeformProd` + `NativeBRepNurbsSsi`, plus Analytic-to-NURBS
>    & NURBS-to-NURBS Booleans in `vkernel_strict_v5d_nurbs_bool_{ssi,host}.hpp`), thin-wall shelling/offset/drafting &
>    helical sweeps (`vkernel_strict_v5d_shell_helix_host.hpp`), and curved analytic 2D HLR (`NativeBRepVKernelHlr` v2).
>    Unverified C++20 host marshaling, SSI tracing, and UI tessellation live in `vkernel_strict*.hpp` and `solid_model_vkernel_strict*.{hpp,cpp}`.
> 2. **Default Full-Feature Zero-OCCT (`SolidModelVerified`):**
>    Only the Lean-verified `NativeBRepPureGprFull` (43 fns), `NativeBRepExactRat` (47 fns / 21 exported),
>    `NativeBRepBezierCert` (5 fns), `NativeBRepStep{Export,Verify}`, and `NativeSlvs2Krawczyk` (`56` fns /
>    `6` exported symbols, `16,343 B`, `0` relocations) machine-code entrypoints, lifted soundness theorems
>    (`NativeBRepSoundness`, `NativeSlvs2KrawczykSoundness`), and pure mathematical proofs
>    (`Proofs/CayleyArcSnapMath.lean`, 22 `#assert_std3` theorems) are inside the formal soundness claim.
>    The C11/C++20 geometric producers, Dune 3D bridges, and `SLVS2` serializer
>    (`runtime/brep_{exact_core,profiles,minkowski,hlr,freeform}.{h,c}`,
>    `verified_brep/solid_model_verified*.{hpp,cpp}`, and shared `adapters/solvespace/slvs2_solve_cert.{hpp,cpp}`)
>    are unverified producers/serializers checked fail-closed at runtime by the verified x86-64 checkers.
> External STEP validity in both modes is cross-checked out-of-process with FreeCAD 1.1.3
> (`BRepCheck=OK` + `BOPCheck=OK`). See [`../../README.md`](../../README.md) §1.

---

## 1. Directory Layout

| Path | License | Purpose |
|------|---------|---------|
| `verified_brep/brep_adapter_common.hpp` | Apache-2.0 | Shared C++20 helpers for arbitrary `BrepNumField` lifecycle, ISO 10303-214 AP214 STEP root product-structure verification, and `TopoName`-stabilized `m_edges` (TNP R02). |
| `verified_brep/solid_model_verified.{hpp,cpp}`, `verified_brep/solid_model_verified_internal.hpp`, `verified_brep/solid_model_verified_profiles.cpp`, `verified_brep/solid_model_verified_freeform.cpp`, `verified_brep/solid_model_verified_topo.cpp` | Apache-2.0 | Sole, 100% OCCT-free `SolidModelVerified : public SolidModel` backend implementing all 12 `SolidModel::create(...)` dispatchers (`GroupExtrude` incl. `EntityArc2D` + `EntityBezier2D`, `GroupLathe`, `GroupRevolve`, `GroupLinearArray`, `GroupPolarArray`, `GroupMirrorHV`, `GroupSolidModelOperation`, `GroupChamfer`, `GroupFillet`, `GroupPipe`, `GroupLoft`, `GroupSketch`), native `brep_hlr` 2D SVG/DXF projection export, binary STL, single- & multi-body AP214 STEP (`STEPExporter`), and honest fail-closed `STEPImporter`. |
| `verified_brep/dune3d_verified_doc_test.cpp`, `verified_brep/dune3d_verified_doc_test_freeform.inc` | Apache-2.0 | Zero-OCCT end-to-end real `.d3ddoc` verification suite (Tests `1–20`, `97/97` checks under both `LC_ALL=C` and `LC_ALL=de_DE.utf8` + `LEANQBE_SLVS2_STRICT=1`, including live `SLVS2` `System::solve()` certification on algebraic, angular `ConstraintLinesAngle` crank-slider, & cyclic-coincident P0-1 regression sketches + `27/27` FreeCAD 1.1.3 strict STEP manifest) built inside Dune 3D's Meson graph. |
| `verified_brep/vkernel_strict_host.hpp`, `verified_brep/vkernel_strict_pbt_nesting.hpp`, `verified_brep/vkernel_strict_v5c_host.hpp`, `verified_brep/vkernel_strict_step_import_host.hpp`, `verified_brep/vkernel_strict_step_roundtrip_host.hpp`, `verified_brep/vkernel_strict_v5d_{geom_checks,analytic_host,gc_geom,gc_ssi,gc_arrange,curved_eval_bridge,xform_host,bool_host,curved_ops,general_curved,fillet_host,freeform_hlr_host,shell_helix_host,nurbs_bool_ssi,nurbs_bool_host}.hpp`, `verified_brep/solid_model_vkernel_strict{,_v5d}.{hpp,cpp}` | Apache-2.0 | **Full Zero-OCCT Strict Verified-Only** (`-DBREP_STRICT_VERIFIED_ONLY`) modular C++20 host adapter + `SolidModelStrictVerified` backend driving **100% kernel-verified x86-64 machine code** (`28` `.o` images via `libvbrep.a` [27 B-Rep] + `verified_slvs2_krawczyk_x64.o`, **`335`** verified symbols, ZERO OCCT, ZERO unverified C11 B-Rep producers): covers ALL 12 `SolidModel::create(...)` dispatchers (polyhedral + curved analytic extrude/lathe/revolve/arrays/mirrors/Booleans, `VKernelFillet` v2 countersink chamfers + toroidal/dihedral fillets, `FreeformProd` Bézier extrude + cubic NURBS loft + Bishop-frame pipe sweep, Extension 1 `HelixSweep` helical rails/threads/twist & `ShellOffset` thin-wall shelling/offset/drafting, Extension 2 Analytic-to-NURBS & NURBS-to-NURBS Booleans, and Extension 3 `VKernelSsiTrace` live pure-integer curved SSI tracing), live `NativeBRepStepImport` (`STEPImporter::import` / `import_shapes`), live `NativeBRepVKernelCurvedEval` inside general curved Booleans (`2,178/2,178` multi-CAD conformance + `2,070/2,070` FreeCAD 1.1.3 STEP `isValid()` & full vol+area+bbox), `StepExportV3` gated by `StepVerify --strict`, and `NativeBRepVKernelHlr` v2 curved SVG/DXF projection. |
| `verified_brep/dune3d_strict_verified_doc_test.cpp`, `verified_brep/strict_vkernel_standalone_test.cpp`, `verified_brep/strict_vkernel_tracks_ad_tests.inc` | Apache-2.0 | Strict real `.d3ddoc` E2E suite (**`105/105`** PASS including live upstream `dune3d/samples/case.d3ddoc` + 19.8 MB `brd.step` + 8 OSS `.d3ddoc` models) and standalone zero-GTK4 `make strict_test` / `strict_test_asan` harness (**`123/123`** PASS at `-O3` & `ASan+UBSan+LSan`, `0` sanitizer findings). |
| `dune3d_verified_brep.patch` | GPL-3.0-or-later | Minimal 10-file diff against pinned upstream Dune 3D commit `8f740a5e87e36f5bf8fe68d38216506c0feec7f1` removing `OpenCASCADE` and all 13 OCCT `.cpp` units, adding `-Dstrict_verified_only=true|false` (`meson_options.txt`), and hooking live verified `SLVS2` certification into `3rd_party/solvespace`. |
| `build_dune3d.sh` | Apache-2.0 | Reproducible staging + Meson/Ninja builder for default zero-OCCT `dune3d` and Stage V5d `--strict-verified-only` (`dune3d` + `dune3d_strict_verified_doc_test` linking `libvbrep.a` + `verified_slvs2_krawczyk_x64.o` + automatic `BRep/scripts/check_strict_verified_only.sh --expect-v5d` binary audit). |
| `solid_model_verified.{hpp,cpp}`, `Makefile` | Apache-2.0 | Standalone headless benchmark adapter for `BRep/test/dune3d_verified_bench.cpp` (only needs `$DUNE3D_DIR/src/canvas/face.hpp`; invoked automatically by `BRep/test/run_tests.sh`). |
| `LICENSE` | Dual notice | Per-file Apache-2.0 vs GPL-3.0-or-later licensing details. |

---

## 2. Build Prerequisites (Zero OpenCASCADE Required!)

### System Libraries (Debian / Ubuntu / Debian `rodete`)
- **Tooling:** `g++` (C++20), `gcc` (C11), `ninja-build`, `pkg-config`, `python3`, `git`
- **GUI & Graphics:** `libgtkmm-4.0-dev` (GTK4 >= 4.10), `libepoxy-dev`, `libcairo2-dev`, `libharfbuzz-dev`, `libfreetype-dev`, `libpng-dev`
- **Math:** `libeigen3-dev`, `libglm-dev`, `uuid-dev`
- **OpenCASCADE (`libocct-*` / `libTK*`):** **NOT REQUIRED!** Zero OCCT headers or shared libraries are queried, compiled, or linked.
- **Optional:** `libspnav-dev` (3Dconnexion SpaceMouse support)

### Meson (`>= 1.3.0`) on Debian `rodete`
Upstream Dune 3D requires `meson >= 1.3.0`. On systems where distro Meson is absent or older than `1.3.0`, install via either:

1. **Isolated Python venv (auto-detected by `build_dune3d.sh`):**
   ```bash
   python3 -m venv ~/.local/share/meson-venv
   ~/.local/share/meson-venv/bin/pip install 'meson>=1.3.0'
   ```
2. **Pure-Python upstream clone (zero `pip` required):**
   ```bash
   git clone --depth 1 --branch 1.7.2 https://github.com/mesonbuild/meson.git /tmp/meson_tool
   MESON_CMD="python3 /tmp/meson_tool/meson.py" bash LeanQbe/T/Examples/BRep/adapters/dune3d/build_dune3d.sh
   ```

---

## 3. Building Zero-OCCT Dune 3D (`build_dune3d.sh`)

- **Pinned upstream Dune 3D commit:** `8f740a5e87e36f5bf8fe68d38216506c0feec7f1`
  (`https://github.com/dune3d/dune3d.git`)

### Stage V5d / Wave G5 / Tracks A–G / Extensions 1–3 Strict Verified-Only Build (`--strict-verified-only`: 0 OCCT + 0 Unverified C11 B-Rep, 28 `.o` Images via `libvbrep.a` [27 B-Rep] + SLVS2 / 335 Verified Symbols!)
```bash
VERIFIED_X64_OBJ_DIR=/path/to/v5d_x64_objs \
  bash LeanQbe/T/Examples/BRep/adapters/dune3d/build_dune3d.sh --strict-verified-only
# Automatically runs BRep/scripts/check_strict_verified_only.sh --expect-v5d on BOTH:
#   $BUILD_DIR/dune3d_src/build_strict/dune3d
#   $BUILD_DIR/dune3d_src/build_strict/dune3d_strict_verified_doc_test
# (OCCT_LIBS=0, UNVERIFIED_BREP_SYMS=0, VERIFIED_LEANQBE_BREP_SYMS=329,
#  VERIFIED_LEANQBE_SLVS2_SYMS=6, VERIFIED_LEANQBE_SYMS=335, STRICT_VERIFIED_ONLY_AUDIT: PASS)

# Run strict real .d3ddoc E2E suite (LC_ALL=C & LC_ALL=de_DE.utf8, 105/105 PASS, 38/38 FreeCAD STEP):
BUILD_DIR="${BUILD_DIR:-/tmp/leanqbe_dune3d_build}"
LC_ALL=C "$BUILD_DIR/dune3d_src/build_strict/dune3d_strict_verified_doc_test" "$BUILD_DIR/strict_out_c"
LC_ALL=de_DE.utf8 "$BUILD_DIR/dune3d_src/build_strict/dune3d_strict_verified_doc_test" "$BUILD_DIR/strict_out_de"
PYTHONDONTWRITEBYTECODE=1 python3 -B \
  LeanQbe/T/Examples/BRep/test/verify_minkowski_freecad.py \
  "$BUILD_DIR/strict_out_c/manifest.json"

# Standalone headless CI check (no GTK4 or DUNE3D_DIR needed; 123/123 PASS + ASan/UBSan/LSan 0 findings):
make -C LeanQbe/T/Examples/BRep/adapters/dune3d \
  VERIFIED_X64_OBJ_DIR=/path/to/v5d_x64_objs strict_test strict_test_asan
```

### Quick Build (default full-feature zero-OCCT mode)
```bash
bash LeanQbe/T/Examples/BRep/adapters/dune3d/build_dune3d.sh
```

### Build with Existing Local Checkout, Pre-Emitted `.o` Dir, or Custom Meson
```bash
DUNE3D_DIR=/path/to/dune3d \
X64_OBJ_DIR=/path/to/verified_x64_obj \
MESON_CMD="python3 /path/to/meson_tool/meson.py" \
BUILD_DIR=/tmp/leanqbe_dune3d_build \
JOBS=4 \
  bash LeanQbe/T/Examples/BRep/adapters/dune3d/build_dune3d.sh --clean
```

`build_dune3d.sh` never mutates `DUNE3D_DIR` in place: it stages a clean copy under
`$BUILD_DIR/dune3d_src`, applies `dune3d_verified_brep.patch`, copies the pure-C11 runtime
(`brep_exact_core`, `brep_profiles`, `brep_minkowski`, `brep_hlr`, `brep_freeform`),
clean-room `verified_brep/*` sources, shared `adapters/solvespace/slvs2_solve_cert.{hpp,cpp}`
+ `SLVS2` ABI headers into `3rd_party/solvespace/src/verified_slvs2/`, and all four
kernel-verified SysV x86-64 objects (`verified_brep_pure_gpr_full_x64.o`,
`verified_brep_exact_rat_x64.o`, `verified_brep_bezier_cert_x64.o`, and
`verified_slvs2_krawczyk_x64.o`, compiled with `-DBREP_LINK_VERIFIED_X64
-DBREP_LINK_VERIFIED_X64_CERTS -DENABLE_VERIFIED_SLVS2=1`), and builds `dune3d` and
`dune3d_verified_doc_test` via Meson + Ninja (`55` `leanqbe_brep_*` + `6`
`leanqbe_slvs2_*` = `61` live verified SysV x86-64 symbols).

### Verifying Zero OpenCASCADE Linkage & Live Verified Symbols
```bash
BUILD_DIR="${BUILD_DIR:-/tmp/leanqbe_dune3d_build}"
for bin in "$BUILD_DIR/dune3d_src/build/dune3d" \
           "$BUILD_DIR/dune3d_src/build/dune3d_verified_doc_test"; do
  ldd "$bin"      | grep -iE 'libTK|occt|opencascade' | wc -l  # 0
  readelf -d "$bin" | grep -iE 'libTK|occt|opencascade' | wc -l  # 0
  nm "$bin" | grep ' T leanqbe_brep_'  | wc -l                 # 55
  nm "$bin" | grep ' T leanqbe_slvs2_' | wc -l                 # 6
done
```

---

## 4. Feature Coverage & Honest Fail-Closed Scope

`SolidModelVerified` is Dune 3D's **sole** `SolidModel` implementation (no `SolidModelOcc`
or OCCT fallback paths exist):

| Dune 3D Feature | Native Zero-OCCT Engine | Verification / Notes |
|-----------------|-------------------------|----------------------|
| `GroupExtrude` (Line, Circle, `EntityArc2D`) | `brep_make_extrude_general_rat` & `brep_make_extrude_profile_rat` | Multi-loop Even-Odd nesting, exact shared parent-face algebraic frames ($\mathbb{Q}$, $\mathbb{Q}(\sqrt{2})$, etc.), certified Booleans. |
| `GroupExtrude` (`EntityBezier2D` mixed contours) | `brep_extrude_bezier2d_freeform` & `brep_extrude_bezier2d_shell` | Standalone produces exact deg-(3,1) NURBS `BrepFreeformSolid` (verified live by `NativeBRepBezierCert`) + companion `BrepShell` for downstream Booleans & HLR. |
| `GroupLathe` & `GroupRevolve` | Exact torus/sphere/cyl/cone + `brep_make_revolve_profile_rat` | Full 360° & partial (`SINGLE`, `OFFSET`, `OFFSET_SYMMETRIC`) multi-loop polygon+arc profiles. |
| `GroupLinearArray`, `GroupPolarArray`, `GroupMirrorHV` | `brep_make_linear_array_rat`, `brep_make_polar_array_{rat,nf}`, `brep_make_mirror_plane_rat` | Overlapping certified UNION, arbitrary-$n$ cyclotomic `BREP_NF_PRIMITIVE` deg $\le 16$, exact `det = -1` mirror. |
| `GroupSolidModelOperation` | `brep_boolean_exec` + 5-part `brep_cert_check` | Exact `UNION`, `DIFFERENCE`, `INTERSECTION` across bodies. |
| `GroupChamfer` | `brep_chamfer_edges` | Symmetric & asymmetric planar edge chamfers, connected chains, exact 3-edge corner bevel triangles; fails closed on invalid/excessive distances. |
| `GroupFillet` | `brep_fillet_edges` & `brep_fillet_nonconvex_notch` | Constant-radius rolling-ball edge fillets, 3-edge orthogonal spherical corner blends, all-12 box rounding, and concave rectilinear notches (M14d); fails closed on excessive radii or unsupported non-planar edges. |
| `GroupPipe` | `brep_pipe_sweep_mitered` & `brep_pipe_sweep_cubic_rail` | Planar & non-planar 3D peaked-roof mitered sweeps, closed genus-1 loops, and 3D cubic-rail Bishop RMF (`EntityBezier2D`/`EntityBezier3D` -> `BrepFreeformSolid` + `NativeBRepBezierCert`); fails closed on foldback/hairpins. |
| `GroupLoft` | `brep_loft_profiles_shell` & `brep_loft_profiles_smooth` | Ruled (`m_ruled=true`) Boolean-ready `BrepShell` lofts and smooth $C^2$ (`m_ruled=false`) rational Bézier `BrepFreeformSolid` lofts + companion `BrepShell`. |
| `SolidModel::export_projections` (2D HLR) | `brep_hlr_project_shells` | Exact analytical 2D HLR & silhouettes (visible + hidden lines, arcs, ellipses, polylines) exported natively to `.svg` and `.dxf`. |
| `export_stl`, `export_step`, `STEPExporter` | Native binary STL, `brep_minkowski_export_step_ap214`, `brep_freeform_solid_export_step_ap214` | Single-body & multi-body assembly AP214 STEP (`27/27` FreeCAD 1.1.3 `BRepCheck=OK` + `BOPCheck=OK` at `1e-7` tol). |
| `EntitySTEP` / `STEPImporter` (STEP file import) | Honest fail-closed diagnostic | Upstream Dune 3D relies on OCCT `STEPCAFControl_Reader` for arbitrary external STEP import (`EntitySTEP` / `GroupSketch` STEP inclusion). In zero-OCCT mode, `STEPImporter::import` and `STEPImporter::import_shapes` log a clear warning (`"STEP import is not yet supported in zero-OCCT mode"`) and return empty cleanly with zero OCCT headers or libraries linked. |

---

## 5. Running `dune3d_verified_doc_test` & FreeCAD STEP Cross-Validation

```bash
# Run real .d3ddoc E2E suite (Tests 1–20, 97/97 checks, 0 OCCT, live SLVS2 solver hook)
BUILD_DIR="${BUILD_DIR:-/tmp/leanqbe_dune3d_build}"
"$BUILD_DIR/dune3d_src/build/dune3d_verified_doc_test" "$BUILD_DIR/test_out"

# Cross-validate all 27 exported AP214 STEP models in FreeCAD 1.1.3 (BRepCheck=OK + BOPCheck=OK)
PYTHONDONTWRITEBYTECODE=1 python3 -B \
  LeanQbe/T/Examples/BRep/test/verify_minkowski_freecad.py \
  "$BUILD_DIR/test_out/manifest.json"
```

---

## 6. Standalone Headless Benchmark (`Makefile`)

For CI and headless benchmarking without GTK4 or OpenCASCADE, `Makefile` builds
`BRep/test/dune3d_verified_bench.cpp` against the standalone lightweight
`solid_model_verified.{hpp,cpp}` (requiring only `$DUNE3D_DIR/src/canvas/face.hpp`):

```bash
make -C LeanQbe/T/Examples/BRep/adapters/dune3d \
  DUNE3D_DIR=/path/to/dune3d \
  X64_OBJ=/tmp/leanqbe_brep_build/verified_brep_pure_gpr_full_x64.o
/tmp/leanqbe_brep_build/dune3d_verified_bench
```

This target is also invoked automatically by `LeanQbe/T/Examples/BRep/test/run_tests.sh`
whenever `DUNE3D_DIR` is set.

---

## 7. License Summary

See [`LICENSE`](LICENSE) in this directory:
- **Apache-2.0:** All clean-room files (`solid_model_verified.{hpp,cpp}`,
  `verified_brep/brep_adapter_common.hpp`,
  `verified_brep/solid_model_verified.{hpp,cpp}`,
  `verified_brep/solid_model_verified_internal.hpp`,
  `verified_brep/solid_model_verified_profiles.cpp`,
  `verified_brep/solid_model_verified_freeform.cpp`,
  `verified_brep/solid_model_verified_topo.cpp`,
  `verified_brep/dune3d_verified_doc_test.cpp`,
  `verified_brep/dune3d_verified_doc_test_freeform.inc`,
  `verified_brep/vkernel_strict_host.hpp`,
  `verified_brep/vkernel_strict_v5c_host.hpp`,
  `verified_brep/vkernel_strict_v5d_geom_checks.hpp`,
  `verified_brep/vkernel_strict_v5d_analytic_host.hpp`,
  `verified_brep/vkernel_strict_v5d_bool_host.hpp`,
  `verified_brep/vkernel_strict_v5d_curved_ops.hpp`,
  `verified_brep/solid_model_vkernel_strict.{hpp,cpp}`,
  `verified_brep/solid_model_vkernel_strict_v5d.{hpp,cpp}`,
  `verified_brep/strict_vkernel_standalone_test.cpp`,
  `verified_brep/dune3d_strict_verified_doc_test.cpp`, `build_dune3d.sh`,
  `Makefile`, `README.md`).
- **GPL-3.0-or-later:** `dune3d_verified_brep.patch` (10-file diff against upstream
  GPL-3.0-or-later Dune 3D) and any combined binary linked with upstream Dune 3D
  (including `dune3d`, `dune3d_verified_doc_test`, `dune3d_strict_verified_doc_test`,
  and `dune3d_py`).
