# Multi-CAD 2,178-Test B-Rep Conformance Harness (`test/cad_conformance/`)

Clean-room, reproducible 3D B-Rep conformance benchmark exercising LeanQbe's unified
strict verified-only B-Rep kernel (`libvbrep.a`: **20** kernel-verified SysV x86-64
`.o` objects, **281** exported `leanqbe_brep_*` symbols, **0** relocations, **0**
OpenCASCADE libraries, **0** unverified C11 B-Rep symbols) against **2,178** genuine
upstream 3D B-Rep tests harvested from **8** open-source CAD test suites and verified
against independent OpenCASCADE / FreeCAD 1.1.3 (`freecadcmd`) exact ground truth.

## Repository Hygiene Policy

Mirroring `test/oss_corpus/`:
- **ZERO** third-party repositories, upstream test fixtures, `.jsonl` dumps, or binary
  STEP blobs are checked into git.
- Only Apache-2.0 harvester scripts, oracle driver, strict verified C++20 runner,
  STEP round-trip verifier, and pinned upstream commit SHAs are tracked here.

## Pinned Upstream CAD Commits (8 Suites, 2,178 Tests)

| CAD Suite | Repository | Pinned Commit / Version | Tests |
|-----------|------------|-------------------------|------:|
| **OCCT** | `https://github.com/Open-Cascade-SAS/OCCT.git` | `bac8398664193b20ae1c9d19f9fa7807b725ce0f` | 1,639 |
| **build123d** | `https://github.com/gumyr/build123d.git` | `a57e0e9de57b6760ffa71b47b57fbf4bb48a6002` | 372 |
| **CadQuery** | `https://github.com/CadQuery/cadquery.git` | `5d71e5f8fefd399a12443bba4a87f6506992d7a0` | 61 |
| **OpenSCAD** | `https://github.com/openscad/openscad.git` | `b668247d849a115c11e488eca402a65fe0e202c1` | 60 |
| **JSCAD** | `https://github.com/jscad/OpenJSCAD.org.git` | `9aa6109a6c15802493a4058f1cf82847b3a42c11` | 19 |
| **Manifold** | `https://github.com/elalish/manifold.git` | `48cd5251f7b718e847e5adbf19a284b8f815d1c5` | 11 |
| **Truck** | `https://github.com/ricosjp/truck.git` | `bb625a73476894b9df8b988f4bb495b41f9d677a` | 9 |
| **FreeCAD** | `FreeCAD/FreeCAD` (`/usr/lib/freecad/Mod/{Part,PartDesign}`) | `FreeCAD 1.1.3 (Rev 20260725)` | 7 |
| **Total** | | | **2,178** |

## Verified Results (Stage P4 / P5 / Wave G6 Cutover)

- **Conformance:** **`2,178 / 2,178 PASS (100.00%)`**, **`0 MISMATCH`**, **`0 FAIL-CLOSED`**
  - Polyhedral: **`1,098 / 1,098 (100.00%)`**
  - Curved Analytic: **`1,080 / 1,080 (100.00%)`** (`Plane`, `Cylinder`, `Cone`, `Sphere`, `Torus`, rigid/mirror transforms, polyhedral-to-analytic promotion, live fail-closed `leanqbe_brep_vkcb_{classify_csg_q,lift_uv_and_classify_cells}` witness cross-verification, arbitrary chained CSG incl. 26-sphere `bug24359`, 22-cylinder `bug25968`, 3-torus `ZP6`)
- **Strict Binary Audit (`scripts/check_strict_verified_only.sh --expect-v5d --allow-no-slvs2`):**
  `OCCT_LIBS=0`, `UNVERIFIED_BREP_SYMS=0`, `VERIFIED_LEANQBE_BREP_SYMS=281`, `STRICT_VERIFIED_ONLY_AUDIT: PASS`
- **Performance (no-STEP evaluation of all 2,178 tests):**
  `3.06s` total (`680,208` live verified x86-64 calls; `~717K` with `--export-steps`; `0` ASan/UBSan/LSan findings across all `2,178` tests)
- **STEP Export + `StepVerify --strict`:** **`2,070 / 2,070 (100.00%)`** non-empty solids (`108` exact empty solids; polyhedral cavity/nested-island solids export via Stage P1b `leanqbe_brep_pbt_build_nesting_tree` + `NativeBRepStepExportV3` `BREP_WITH_VOIDS` + AIC 514 `WR5` `ORIENTED_CLOSED_SHELL`)
- **FreeCAD 1.1.3 (`freecadcmd`) STEP Round-Trip Validity (`verify_step_roundtrip_freecad.py --workers 8 --require-full`):**
  - **`2,070 / 2,070 (100.00%)`** `Part.Shape.isValid() == True` (`1,040 / 1,040` polyhedral + `1,030 / 1,030` curved analytic)
  - **`2,070 / 2,070 (100.00%)`** full `isValid()` + exact `optimalBoundingBox()` + volume + surface area round-trip agreement (`1,040 / 1,040` polyhedral + `1,030 / 1,030` curved analytic!)

## Reproducing Locally

```bash
export CAD_CONFORMANCE_DIR=/tmp/leanqbe_cad_conformance
mkdir -p "$CAD_CONFORMANCE_DIR/repos" "$CAD_CONFORMANCE_DIR/bin"

# 1. Build unified libvbrep.a (20 verified .o objects, 281 symbols)
make -C LeanQbe/T/Examples/BRep/runtime BUILD_DIR="$CAD_CONFORMANCE_DIR/objs" libvbrep.a

# 2. Build and ELF-audit strict_brep_suite_runner (-DBREP_STRICT_VERIFIED_ONLY)
g++ -std=c++20 -O3 -Wall -Wextra -Werror -DBREP_STRICT_VERIFIED_ONLY \
  -ILeanQbe/T/Examples/BRep/runtime \
  -ILeanQbe/T/Examples/BRep/adapters/dune3d \
  LeanQbe/T/Examples/BRep/test/cad_conformance/strict_brep_suite_runner.cpp \
  -Wl,--whole-archive "$CAD_CONFORMANCE_DIR/objs/libvbrep.a" -Wl,--no-whole-archive \
  -o "$CAD_CONFORMANCE_DIR/bin/strict_brep_suite_runner" -lm
bash LeanQbe/T/Examples/BRep/scripts/check_strict_verified_only.sh --expect-v5d --allow-no-slvs2 \
  "$CAD_CONFORMANCE_DIR/bin/strict_brep_suite_runner"

# 3. Clone pinned upstream repos into $CAD_CONFORMANCE_DIR/repos/, harvest, build FreeCAD 1.1.3 oracle:
python3 LeanQbe/T/Examples/BRep/test/cad_conformance/harvest_occt.py
python3 LeanQbe/T/Examples/BRep/test/cad_conformance/harvest_multi_cad.py
cat "$CAD_CONFORMANCE_DIR/harvest_occt.jsonl" "$CAD_CONFORMANCE_DIR/harvest_other_cads.jsonl" \
  > "$CAD_CONFORMANCE_DIR/harvest_all.jsonl"
freecadcmd LeanQbe/T/Examples/BRep/test/cad_conformance/run_occt_oracle.py

# 4. Run verified conformance suite + 8-way FreeCAD 1.1.3 STEP round-trip audit:
python3 LeanQbe/T/Examples/BRep/test/cad_conformance/run_verified_suite.py --export-steps
python3 LeanQbe/T/Examples/BRep/test/cad_conformance/verify_step_roundtrip_freecad.py --workers 8 --require-full
```
