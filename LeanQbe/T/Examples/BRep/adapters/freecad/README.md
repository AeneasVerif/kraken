# FreeCAD 1.1.3 Workbench & OpenCASCADE 7.9.2 Head-to-Head A/B Suite

Clean-room **Apache-2.0** integration connecting the LeanQbe kernel-verified exact algebraic B-Rep
engine (`PureGprFull` 43 fns + `ExactRat` 47 fns / 21 exports = **64** exported `leanqbe_*` SysV
x86-64 symbols) to **FreeCAD 1.1.3** and **OpenCASCADE 7.9.2** (`libTKBO`), with live 5-part
proof-carrying Boolean certification (`brep_cert_check`), verified x86-64 watertight mesh checks,
and persistent algebraic `BrepTopoName` TNP immunity (`toponame_bsearch`).

See [LICENSE](LICENSE) — all files in this directory are Apache-2.0 (compatible with LGPL-2.1+
used by FreeCAD and OpenCASCADE; zero upstream source files are vendored).

> **Trust Boundary:** Only the Lean-verified `NativeBRepPureGprFull` (43 fns) and
> `NativeBRepExactRat` (47 fns) machine-code entrypoints and lifted `NativeBRepSoundness`
> theorems are inside the formal soundness claim; `runtime/brep_exact_core.{h,c}`,
> `fc_c_api.{hpp,cpp}`, and `Mod/VerifiedBRep/` are unverified C/C++/Python producers and
> adapters checked fail-closed by the verified checkers. See [`../../README.md`](../../README.md) §1.

---

## 1. Contents

- `freecad_verified_brep.{hpp,cpp}`, `Makefile`: Host-independent FreeCAD `TopoShape`/`ElementMap`
  C++17 adapter used by `../../test/freecad_adapter_test.cpp` and `../../test/run_tests.sh`.
- `fc_c_api.{hpp,cpp}`: Shared-library `extern "C"` ABI (`libverified_brep_fc.so`) + C++ OCCT 7.9.2
  `TopoDS_Shape` bridge (`BRepCheck_Analyzer`-verified) + live `ExactRat` x86-64 self-test.
- `Mod/VerifiedBRep/`: FreeCAD 1.1.3 Workbench (`VerifiedBRepWorkbench`) exposing 8 parametric
  `Part::FeaturePython` objects (`VerifiedBox`, `VerifiedCylinder`, `VerifiedSphere`,
  `VerifiedCone`, `VerifiedTorus`, `VerifiedWedge`, `VerifiedTransformZ`, `VerifiedBoolean`),
  8 interactive GUI commands, `.FCStd` persistence/recompute, and TNP lineage inspection.
- `test_freecad_live.py`: Headless `freecadcmd` test suite exercising exact Booleans, upstream-edit
  TNP immunity (`toponame_bsearch`), native `Part.Shape.common` interop, STEP AP214/STL export,
  Russian-doll cavities (`T33b`), coplanar wedges (`T32`), `Q(sqrt(3))` dome pockets (`T42a`), and
  `.FCStd` save/reload/recompute.
- `test_freecad_gui_smoke.py`: Real Qt/Coin3D FreeCAD GUI smoke test (`xvfb-run -a /usr/bin/freecad`).
- `occt_ab_visual_bench.cpp` & `render_occt_visual_report.py`: 16-case head-to-head real
  OpenCASCADE 7.9.2 (`libTKBO`) vs. Verified Exact B-Rep benchmark (with 15 s `fork()` watchdog per
  OCCT case) and headless `numpy` + `pycairo` side-by-side PNG / contact-sheet / HTML gallery renderer.
- `build_freecad.sh`: One-command builder, test runner, visual renderer, and user workbench installer.

---

## 2. Prerequisites (Linux x86-64: Debian / Ubuntu / `rodete`)

Tested against **FreeCAD `1.1.3`** and **OpenCASCADE `7.9.2`**:

```bash
sudo apt-get install -y \
  gcc g++ make freecad \
  libocct-foundation-dev libocct-modeling-data-dev \
  libocct-modeling-algorithms-dev libocct-data-exchange-dev \
  python3-numpy python3-cairo xvfb
```

- `python3-numpy` and `python3-cairo` are required only for `render_occt_visual_report.py` (`--render`).
- `xvfb` is required only for headless GUI smoke tests (`--gui-smoke`).

---

## 3. Building & Testing with `build_freecad.sh`

Run from the repository root (or directly from `adapters/freecad/`):

```bash
# Build libverified_brep_fc.so + occt_ab_visual_bench into /tmp/leanqbe_brep_freecad_build
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh

# Build + run live freecadcmd parametric/TNP/.FCStd suite + 16-case OCCT 7.9.2 A/B benchmark
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh --test

# Also run the headless Qt/Coin3D FreeCAD GUI smoke test under Xvfb
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh --test --gui-smoke

# Reuse pre-emitted verified x86-64 .o files (skips EmitBRepAsm.lean)
X64_OBJ_DIR=/tmp/leanqbe_brep_build \
  bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh --test
```

Default build output directory is `BUILD_DIR=/tmp/leanqbe_brep_freecad_build`.
Zero binaries, `.so`, `.o`, `.S`, or `.FCStd` files are written inside the git tree.

---

## 4. Launching the FreeCAD GUI Workbench

### Option A: Install into Your FreeCAD User `Mod/` Directory
```bash
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh --install-user
/usr/bin/freecad
```
This copies `Mod/VerifiedBRep/*.py` and `libverified_brep_fc.so` into
`~/.local/share/FreeCAD/Mod/VerifiedBRep` (override via `FREECAD_USER_MOD_DIR=...`, e.g.,
`~/.local/share/FreeCAD/v1-1/Mod`). Switch to the **Verified B-Rep** workbench from the toolbar.

### Option B: Isolated Launch (Zero Changes to `~/.local/share/FreeCAD`)
Launch directly with `-M` (`--module-path`) or an isolated `FREECAD_USER_DATA` / `XDG_DATA_HOME`:

```bash
BUILD_DIR=/tmp/leanqbe_brep_freecad_build
VERIFIED_BREP_FC_LIB="$BUILD_DIR/libverified_brep_fc.so" \
  /usr/bin/freecad -M LeanQbe/T/Examples/BRep/adapters/freecad/Mod
```

Or with an isolated user data directory:

```bash
BUILD_DIR=/tmp/leanqbe_brep_freecad_build
mkdir -p "$BUILD_DIR/fc_user/FreeCAD/Mod"
ln -sfn "$(pwd)/LeanQbe/T/Examples/BRep/adapters/freecad/Mod/VerifiedBRep" \
  "$BUILD_DIR/fc_user/FreeCAD/Mod/VerifiedBRep"
FREECAD_USER_DATA="$BUILD_DIR/fc_user" \
XDG_DATA_HOME="$BUILD_DIR/fc_user" \
VERIFIED_BREP_FC_LIB="$BUILD_DIR/libverified_brep_fc.so" \
  /usr/bin/freecad
```

`verified_brep_api.py` automatically searches for `libverified_brep_fc.so` in:
1. `$VERIFIED_BREP_FC_LIB` (or `$VERIFIED_BREP_SO`),
2. `$BUILD_DIR/libverified_brep_fc.so`,
3. `<Mod/VerifiedBRep>/libverified_brep_fc.so`,
4. `<Mod/VerifiedBRep>/../../libverified_brep_fc.so`,
5. `/tmp/leanqbe_brep_freecad_build/libverified_brep_fc.so`.

---

## 5. Headless `freecadcmd` TNP & `.FCStd` Tests

```bash
BUILD_DIR=/tmp/leanqbe_brep_freecad_build
VERIFIED_BREP_FC_LIB="$BUILD_DIR/libverified_brep_fc.so" \
  /usr/bin/freecadcmd -M LeanQbe/T/Examples/BRep/adapters/freecad/Mod \
  LeanQbe/T/Examples/BRep/adapters/freecad/test_freecad_live.py
```

Set `VERIFIED_BREP_FCSTD_OUT=/tmp/verified_live_demo.FCStd` to keep the generated `.FCStd` demo
document (otherwise a temporary directory is used and cleaned up automatically).

---

## 6. Head-to-Head OCCT 7.9.2 A/B Benchmark & Visual Report

```bash
# Run benchmark + render 16 side-by-side PNGs, 4 contact sheets, and index.html
bash LeanQbe/T/Examples/BRep/adapters/freecad/build_freecad.sh \
  --render /tmp/leanqbe_brep_freecad_build/visual_report

# Or run the compiled binary and renderer manually:
BREP_RENDER_DIR=/tmp/occt_vis/json \
  /tmp/leanqbe_brep_freecad_build/occt_ab_visual_bench /tmp/leanqbe_brep_freecad_build
python3 LeanQbe/T/Examples/BRep/adapters/freecad/render_occt_visual_report.py \
  /tmp/occt_vis/json /tmp/occt_vis/report
```

### Real OpenCASCADE 7.9.2 (`libTKBO`) vs. Verified Exact B-Rep Summary (16 Torture Cases)

- **Overall Score:** **Verified Exact B-Rep `16 / 16 PASS` (`858.24 ms`, `9,202` live x86-64 calls)**
  vs. **OpenCASCADE 7.9.2 `13 / 16 PASS` (`1,717.57 ms`)** — **`2.00x` faster overall**.
- **Notable Speedups vs. OCCT 7.9.2:**
  - `T33a` (OCCT#1875 nested box + merged outer): `0.28 ms` vs `15.92 ms` (**`57.9x`**)
  - `T43` (OCCT#1879 zero-throat horn torus `R=r=5` pinch): `13.07 ms` vs `226.64 ms` (**`17.3x`**;
    OCCT also inflated vertex/edge tolerance `170x` to `1.7e-5`)
  - `T12+` (`+1e-8 mm` sub-epsilon gap union): `0.37 ms` vs `5.26 ms` (**`14.3x`**)
  - `T19` (Box minus inner sphere cavity, `S=2`): `0.58 ms` vs `5.85 ms` (**`10.1x`**)
  - `T13` (`1e-5 rad` micro-sliver wedge diff): `2.39 ms` vs `16.33 ms` (**`6.8x`**)
  - `T32` (FC#29373 4 slanted coplanar wedges + unify): `9.07 ms` vs `53.94 ms` (**`5.9x`**)
  - `T14` (10-step `45/30 deg` union chain): `291.49 ms` vs `749.09 ms` (**`2.6x`**, exact `F=34` vs OCCT `F=130`)
- **Real OpenCASCADE 7.9.2 Topological Failures Caught (`3 / 16`):**
  - **`T12+` (`WRONG_TOPO`):** `Precision::Confusion = 1e-7` falsely fused a `+1e-8 mm` disjoint gap
    into `S=1` instead of `S=2`.
  - **`T13` (`WRONG_TOPO`):** `5e-10 mm` corner neck `< 1e-7` pinched a single `1e-5 rad` sliver
    into `S=2` disconnected solids instead of `S=1`.
  - **`T40b` (`WRONG_TOPO`):** FreeCAD#26119 `+1e-14 mm` 3-box Draft Array collapsed `S=3` into `S=1`.
