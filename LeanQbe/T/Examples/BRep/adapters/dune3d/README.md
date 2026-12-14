# Dune 3D Verified Exact B-Rep Integration (`adapters/dune3d/`)

Full live integration connecting the unverified exact algebraic C11 B-Rep engine
(`runtime/brep_exact_core.{h,c}`) and LeanQbe's formally verified SysV x86-64 machine-code
checkers & exact-rational primitives (`NativeBRepPureGprFull` + `NativeBRepExactRat`)
into **Dune 3D** (GTK4 + OpenCASCADE 7.9.2), plus a lightweight standalone headless
benchmark adapter requiring no GTK4 or OpenCASCADE dependencies.

> **Trust Boundary:** Only the Lean-verified `NativeBRepPureGprFull` (43 fns) and
> `NativeBRepExactRat` (47 fns) machine-code entrypoints, lifted `NativeBRepSoundness`
> theorems, and pure mathematical soundness proofs (`Proofs/CayleyArcSnapMath.lean`, 22
> `#assert_std3` theorems) are inside the formal soundness claim; `runtime/brep_exact_core.{h,c}`,
> `runtime/brep_profiles.{h,c}`, `runtime/brep_minkowski.{h,c}`, `solid_model_verified.{hpp,cpp}`,
> and the Tier 2/3 OCCT fallback-isolation bridge (conservative AABB disjointness, deferred OCCT
> replay, and analytical `TopoDS_Shape` re-ingestion) are unverified C/C++ geometric
> producers/bridges checked fail-closed by the verified checkers and OCCT `BRepCheck_Analyzer`.
> See [`../../README.md`](../../README.md) §1.

---

## 1. Directory Layout

| Path | License | Purpose |
|------|---------|---------|
| `verified_brep/brep_adapter_common.hpp` | Apache-2.0 | Shared C++20 helpers for arbitrary `BrepNumField` lifecycle, ISO 10303-214 AP214 STEP root product-structure export, and `TopoName`-stabilized `m_edges` (TNP R02). |
| `verified_brep/solid_model_verified.{hpp,cpp}`, `verified_brep/solid_model_verified_internal.hpp`, `verified_brep/solid_model_verified_profiles.cpp`, `verified_brep/solid_model_verified_topo.cpp`, `verified_brep/solid_model_verified_occ.cpp` | Apache-2.0 | Modularized live `SolidModelVerified : public SolidModel` backend for full Dune 3D (single-shot multi-loop `brep_make_extrude_general_rat`, mixed Line+`EntityArc2D` extrusion, general polygon+arc `GroupLathe` & partial `GroupRevolve`, native `GroupLinearArray`, arbitrary-$n$ `GroupPolarArray` via `BREP_NF_PRIMITIVE` deg <= 16, native `GroupMirrorHV` (`det = -1`), shared face-workplane exact algebraic frames, Booleans, STL, complete AP214 STEP, `TopoName`-stabilized `m_edges`, and lazy analytical `BrepShell -> TopoDS_Shape` OCCT interop bridge). |
| `verified_brep/dune3d_verified_doc_test.cpp` | Apache-2.0 | End-to-end real `.d3ddoc` verification & head-to-head (`DUNE3D_VERIFIED_BREP=1` vs `0`) test harness built inside Dune 3D's Meson graph. |
| `dune3d_verified_brep.patch` | GPL-3.0-or-later | Minimal 12-file diff against pinned upstream Dune 3D commit `8f740a5e87e36f5bf8fe68d38216506c0feec7f1`. |
| `build_dune3d.sh` | Apache-2.0 | Reproducible staging + Meson/Ninja builder for `dune3d` and `dune3d_verified_doc_test`. |
| `solid_model_verified.{hpp,cpp}`, `Makefile` | Apache-2.0 | Standalone headless benchmark adapter for `BRep/test/dune3d_verified_bench.cpp` (only needs `$DUNE3D_DIR/src/canvas/face.hpp`; invoked automatically by `BRep/test/run_tests.sh`). |
| `LICENSE` | Dual notice | Per-file Apache-2.0 vs GPL-3.0-or-later licensing details. |

---

## 2. Build Prerequisites (Full Interactive Dune 3D)

### System Libraries (Debian / Ubuntu / Debian `rodete`)
- **Tooling:** `g++` (C++20), `gcc` (C11), `ninja-build`, `cmake`, `pkg-config`, `python3`, `git`
- **GUI & Graphics:** `libgtkmm-4.0-dev` (GTK4 >= 4.10), `libepoxy-dev`, `libcairo2-dev`, `libharfbuzz-dev`, `libfreetype-dev`, `libpng-dev`
- **Math & CAD:** **OpenCASCADE 7.9.2** (`libocct-foundation-dev`, `libocct-modeling-data-dev`, `libocct-modeling-algorithms-dev`, `libocct-data-exchange-dev`, `libocct-visualization-dev`, `libocct-ocaf-dev`), `libeigen3-dev`, `libglm-dev`, `uuid-dev`
- **Optional:** `libspnav-dev` (3Dconnexion SpaceMouse support)

### Meson (`>= 1.3.0`) on Debian `rodete`
Upstream Dune 3D requires `meson >= 1.3.0`. On Debian `rodete` (or systems where
`apt` Meson is absent or older than `1.3.0`), install Meson via either:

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

## 3. Building Full Dune 3D (`build_dune3d.sh`)

- **Pinned upstream Dune 3D commit:** `8f740a5e87e36f5bf8fe68d38216506c0feec7f1`
  (`https://github.com/dune3d/dune3d.git`)

### Quick Build (clones pinned upstream SHA & emits verified `.o` files on demand)
```bash
bash LeanQbe/T/Examples/BRep/adapters/dune3d/build_dune3d.sh
```

### Build with an Existing Local Checkout, Pre-Emitted `.o` Dir, or Custom Meson
```bash
DUNE3D_DIR=/path/to/dune3d \
X64_OBJ_DIR=/path/to/verified_x64_obj \
MESON_CMD="$HOME/.local/share/meson-venv/bin/meson" \
BUILD_DIR=/tmp/leanqbe_dune3d_build \
JOBS=8 \
  bash LeanQbe/T/Examples/BRep/adapters/dune3d/build_dune3d.sh
```

`build_dune3d.sh` never mutates `DUNE3D_DIR` in place: it stages a clean copy
under `$BUILD_DIR/dune3d_src`, applies `dune3d_verified_brep.patch`, copies
`runtime/brep_exact_core.{h,c}`, `runtime/brep_tier0_proto.h`,
`runtime/brep_profiles.{h,c}` + `runtime/brep_profiles_*.inc`,
`runtime/brep_minkowski.{h,c}` + `runtime/brep_minkowski_*.inc`,
`verified_brep/*`, and the two verified SysV x86-64 object files
(`verified_brep_pure_gpr_full_x64.o` and `verified_brep_exact_rat_x64.o`), and
compiles both `dune3d` and `dune3d_verified_doc_test` via Meson + Ninja.
Pass `--clean` to reset `$BUILD_DIR/dune3d_src`.

---

## 4. Running `dune3d` and `dune3d_verified_doc_test`

### Interactive Dune 3D GUI (`DUNE3D_VERIFIED_BREP` Toggle)
```bash
# Default: kernel-verified exact B-Rep enabled for Extrude, Lathe, and Booleans
DUNE3D_VERIFIED_BREP=1 /tmp/leanqbe_dune3d_build/dune3d_src/build/dune3d

# Pure upstream OpenCASCADE mode (for A/B comparison)
DUNE3D_VERIFIED_BREP=0 /tmp/leanqbe_dune3d_build/dune3d_src/build/dune3d
```

When `DUNE3D_VERIFIED_BREP` is unset or non-zero (`1`), supported `GroupExtrude`
(polygons, circles, and `EntityArc2D` multi-loop sketches), `GroupLathe`,
`GroupRevolve`, `GroupLinearArray`, `GroupPolarArray` (exact arbitrary-$n$
cyclotomic fields via `BREP_NF_PRIMITIVE` up to degree 16), `GroupMirrorHV`, and
`GroupSolidModelOperation` features execute on `SolidModelVerified` with live
5-part `brep_cert_check` certification and live kernel-verified x86-64 machine
code calls; unsupported features fall back transparently to `SolidModelOcc` with
an `OCC_FALLBACK (...)` document log entry. Setting `DUNE3D_VERIFIED_BREP=0` (or
`false`) forces upstream OCCT for every feature.

### Real `.d3ddoc` End-to-End Verification Suite
```bash
/tmp/leanqbe_dune3d_build/dune3d_src/build/dune3d_verified_doc_test /tmp/dune3d_verified_test_out
```

`dune3d_verified_doc_test` constructs, serializes, reloads (`Document::new_from_file`),
and verifies real `.d3ddoc` documents across:
1. **Test 1:** Extrude Box -> Extrude Circular Through-Hole + Polygonal Blind Pocket,
   binary STL export, and exact `GeomVert`-ID AP214 STEP export verified watertight
   by `brep_verify_step_watertight` (T31 zero-alias check).
2. **Test 1b:** Single-sketch Extrude with nested circular hole (Even-Odd nesting).
3. **Test 2:** Two-body `GroupSolidModelOperation` (`UNION`, `DIFFERENCE`, `INTERSECTION`).
4. **Test 3:** `GroupLathe` exact stereographic Torus and Cylinder.
5. **Test 4:** OCCT interop bridge — verified Extrude+Bore feeding downstream OCCT
   `GroupFillet`, `GroupChamfer`, `GroupLinearArray`, and `SolidModel::export_projections`
   (HLR SVG), checking `BRepCheck_Analyzer::IsValid()` and analytical volumes.
6. **Test 5:** Head-to-head A/B reload of `.d3ddoc` fixtures under
   `DUNE3D_VERIFIED_BREP=1` vs `0` (verifying volume agreement `< 1e-4`, `0` naked
   edges, and `> 0` live verified x86-64 calls).
7. **Tests 6a/6b:** Shared face-workplane exact algebraic frames on axis-aligned
   and oblique 45° beveled faces in `Q(sqrt(2))` (`0` coplanar epsilon gap).
8. **Test 7:** Edge-level TNP R02 survival across upstream dimension edits and
   inserted holes/pockets, keeping downstream `GroupFillet` attached.
9. **Tests 8–12:** `EntityArc2D` multi-loop `GroupExtrude`, general polygon+arc
   `GroupLathe` & partial `GroupRevolve` (`SINGLE` + `OFFSET_SYMMETRIC`), native
   `GroupLinearArray`, native `GroupMirrorHV` (`det = -1`, single & flush
   `m_include_source = true`), and native arbitrary-$n$ `GroupPolarArray` ($n=5$
   pentagonal bolt circle, $n=7$ overlapping 7-spoke hub certified UNION, $n=9$
   nonagonal array via `BREP_NF_PRIMITIVE` deg 4–6), all verified against OCCT
   7.9.2 and AP214 STEP round-trip.
10. **Test 13 (3-Tier Non-Cascading Fallback Isolation & Hardening):** exercises live
    `SolidModelVerified` across:
    - **Tier 1:** Always builds & x86-64-certifies the current feature's `m_shell`
      individually even when an upstream feature fell back to `SolidModelOcc`.
    - **Tier 2 (Disjoint-Boolean Commutation):** Strictly restricted to `{UNION, DIFFERENCE}`
      for both every deferred/intervening OCCT delta and the current feature (blocking
      `INTERSECTION` fail-closed), checking conservative analytical curved-surface AABBs
      (`sh.bbox`/`bvh_nodes[0]`/`s.bbox`) against all deferred OCCT shapes, preserving
      `ISOLATED` status and viewport/mesh/volume/STEP fidelity via fail-closed combined
      OCCT replay, and propagating/auditing deferred ops across `try_create_boolean` and
      `extract_replicate_source_shell`.
    - **Tier 3 (Hardened Analytical Re-Ingestion):** Re-ingests valid single-solid
      OCCT shapes (`BRepCheck_Analyzer::IsValid()`) for convex planar polyhedra (with
      explicit half-space convexity & exact face-count bijection rejecting even `< 1e-6`
      vol non-convex notches) and right circular cylinders (verifying both cap normals
      parallel to cylinder axis), plus wrap-around `[ARC0, LINE1, ARC2]` Cayley arc loops.

---

## 5. Architecture: The 6 `SolidModelOcc` Bridge & OCCT Interop Sites

Upstream Dune 3D assumed every non-null `SolidModel` was a `SolidModelOcc` via
6 `dynamic_cast<const SolidModelOcc*>` / `dynamic_cast<const SolidModelOcc&>`
sites. `dune3d_verified_brep.patch` replaces all 6 downcasts with polymorphic
`SolidModel` virtual accessors (`has_valid_solid()`, `is_verified_brep()`,
`get_occ_shape()`, `get_occ_shape_acc()`) backed on `SolidModelVerified` by a
**lazy exact analytical `BrepShell -> TopoDS_Shape` converter**
(`SolidModelVerified::brep_shell_to_occ`), which runs *only* when an OCCT-only
downstream operation asks for a `TopoDS_Shape`:

1. **`src/document/solid_model/solid_model.cpp`** (`get_last_solid_model_group`):
   Uses `solid_model->has_valid_solid()` so feature-tree traversal recognizes
   both `SolidModelVerified` and `SolidModelOcc` predecessors.
2. **`src/document/solid_model/solid_model_occ.cpp`** (`SolidModelOcc::update_acc_finish`):
   Reads `last_solid_model->get_occ_shape_acc()` so downstream OCCT features
   (e.g., `GroupLoft`, `GroupPipe`, fallback `GroupExtrude`) seamlessly combine
   with a preceding `SolidModelVerified` body.
3. **`src/document/solid_model/solid_model_solid_model_operation.cpp`** (`GroupSolidModelOperation`):
   Runs `SolidModelVerified::try_create_boolean` when both operands are verified;
   otherwise falls back cleanly through `get_occ_shape_acc()` on both operands.
4. **`src/document/solid_model/solid_model_local_operation.cpp`** (`GroupFillet` & `GroupChamfer`):
   Obtains the lazily bridged `TopoDS_Shape` via `get_occ_shape_acc()` and matches
   the user's selected `SolidModelVerified::m_edges` polylines geometrically
   against the bridged OCCT `TopoDS_Edge`s (`occ_edge_matches_polyline`), enabling
   interactive OCCT fillets and chamfers directly on verified solids.
5. **`src/document/solid_model/solid_model_replicate.cpp`** (`GroupLinearArray`, `GroupPolarArray`, `GroupMirror`):
   Bridges both `Sources::SINGLE` (`get_occ_shape()`) and `Sources::BODY`
   (`get_occ_shape_acc()`).
6. **`src/document/solid_model/solid_model_export.cpp`** (`SolidModel::export_projections`):
   Feeds `model->get_occ_shape_acc()` into OCCT's `HLRBRep_Algo` for 2D hidden-line
   SVG projection export.

In addition:
- `solid_model_extrude.cpp` and `solid_model_circular_sweep.cpp` dispatch
  `GroupExtrude` and `GroupLathe` to `SolidModelVerified` when enabled.
- `src/editor/editor_export.cpp` routes single-body STEP export for verified
  models directly to `SolidModelVerified::export_step` (`brep_export_step`,
  canonical `GeomVert`-ID AP214 output), while multi-body `add_to_step_exporter`
  uses the lazy `TopoDS_Shape` bridge.
- `SolidModelVerified::brep_shell_to_occ` converts canonical `GeomVert`s to
  shared `TopoDS_Vertex`es, `GeomCurve`s to exact lines / 3-point circular arcs /
  C2 B-splines, and exact rational planes/cylinders/cones/spheres/tori to
  analytical OCCT `TopoDS_Face`s sewn into a valid `TopoDS_Solid`.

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
  `verified_brep/solid_model_verified_topo.cpp`,
  `verified_brep/solid_model_verified_occ.cpp`,
  `verified_brep/dune3d_verified_doc_test.cpp`, `build_dune3d.sh`, `Makefile`,
  `README.md`).
- **GPL-3.0-or-later:** `dune3d_verified_brep.patch` (diff against upstream
  GPL-3.0-or-later Dune 3D) and any combined binary linked with upstream Dune 3D.
