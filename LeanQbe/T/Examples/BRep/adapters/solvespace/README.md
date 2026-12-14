# SolveSpace Verified Exact B-Rep Integration

Drop-in integration connecting the unverified exact algebraic C11 B-Rep engine
(`runtime/brep_exact_core.{h,c}`) and LeanQbe's formally verified x86-64 machine-code
checkers & exact-rational primitives (`NativeBRepPureGprFull` + `NativeBRepExactRat`)
into upstream **SolveSpace**, including:

> **Trust Boundary:** Only the Lean-verified `NativeBRepPureGprFull` (43 fns) and
> `NativeBRepExactRat` (47 fns) machine-code entrypoints and lifted `NativeBRepSoundness`
> theorems are inside the formal soundness claim; `runtime/brep_exact_core.{h,c}` and
> `cag_bridge.{h,cpp}` / `cag_sketch_builders.*` are unverified C/C++ geometric producers
> checked fail-closed by the verified checkers. See [`../../README.md`](../../README.md) §1.

- Live exact algebraic Booleans (`UNION`, `DIFFERENCE`, `INTERSECTION`, `ASSEMBLE`)
  certified by the 5-part proof-carrying `brep_cert_check` checker.
- Track 2 analytic sketch builders (`cag_sketch_builders.{h,cpp}`): general
  circular-arc + multi-hole extrusions, full 360-degree lathes & partial
  revolves, exact rigid transforms, and step-and-repeat patterns.
- Live GTK3 GUI & headless CLI integration with `[V]` / `[F]` group badges,
  configuration checkbox, per-face provenance (`STriangle.meta.face` +
  `SSurface.face`) for 3D face-picking, and exact GeomVert-ID STEP AP214 export.
- Localhost Interactive WebGL Studio (`studio/slvs_web_studio.py` +
  `slvs_studio_worker`) with live constraint-drag sliders, side-by-side
  Verified vs. Upstream A/B toggle, and `SKdNode` leak inspection.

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
reuse previously emitted `verified_brep_pure_gpr_full_x64.o` and
`verified_brep_exact_rat_x64.o`).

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
    `B-Rep: VERIFIED (CERT OK ...)` or `FALLBACK (...)` telemetry)
- In the group tree, solid groups display **`[V]`** when backed by a live
  certified exact B-Rep shell or **`[F]`** when gracefully falling back to
  upstream `SShell`.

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

---

## License Summary

See [`./LICENSE`](./LICENSE) for full details:

- **Apache-2.0** (matching the repository root `LICENSE`): applies to all
  clean-room files in this directory (`cag_bridge.{h,cpp}`,
  `cag_sketch_builders.{h,cpp}`, `cag_sketch_internal.h`, `cag_sketch_*.inc`,
  `verified_interactive_test.cpp`, `include/`, `studio/`, `build_solvespace.sh`,
  `Makefile`, `README.md`).
- **GPL-3.0-or-later**: applies to `solvespace_verified_brep.patch` (derivative
  diff against upstream SolveSpace, which is GPL-3.0-or-later) and any binary
  built by linking against upstream SolveSpace.
