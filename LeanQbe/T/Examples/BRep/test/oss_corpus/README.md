# Open-Source Real-World CAD Corpus & Streamlined Onboarding Harness

Curated, reproducible test corpus of **25 modest-sized real-world open-source CAD models**
(**8 SolveSpace `.slvs`**, **8 Dune 3D `.d3ddoc`**, **9 FreeCAD `.FCStd`**) scavenged from
**17 public GitHub repositories** with explicit open-source licenses — larger than our
small synthetic unit demos (`8–63` groups/features, `30 KiB – 3.6 MiB`, real enclosures,
brackets, robotics joints, CNC mounts, stepper motors, PCB test jigs, and optical adapters),
yet compact enough for fast local & CI iteration (`< 5 MiB` each).

> **Git Hygiene & Licensing Guarantee:** ZERO third-party CAD binaries or `.slvs`/`.d3ddoc`/`.FCStd`
> archives are checked into git. Every model is pinned in [`oss_cad_corpus.json`](./oss_cad_corpus.json)
> by exact 40-hex commit SHA, exact repo-relative path, explicit SPDX license + license source,
> and verified 64-hex SHA-256 digest, and is downloaded on demand into `/tmp/leanqbe_oss_cad_corpus/`.

---

## 1. Streamlined 1-Command Onboarding Workflow

Adding any new open-source `.slvs`, `.d3ddoc`, or `.FCStd` model from GitHub or GitLab takes
**one command**:

```bash
# 1. Onboard a new model directly from any GitHub/GitLab blob or raw URL:
#    - Resolves branch/tag ref -> exact 40-hex commit SHA (via `git ls-remote`, zero API quota)
#    - Downloads into /tmp/leanqbe_oss_cad_corpus/cache/ and computes SHA-256
#    - Runs cad_inspect.py to auto-populate feature counts, op histogram, tier, and adapter gaps
#    - Enforces size (<= 5 MiB) and modest complexity bounds
#    - Optionally runs `--probe` live through the matching CAD adapter
#    - Atomically writes the validated entry into oss_cad_corpus.json
PYTHONDONTWRITEBYTECODE=1 python3 -B LeanQbe/T/Examples/BRep/test/oss_corpus/oss_corpus.py \
  add https://github.com/<owner>/<repo>/blob/<branch>/<path/to/model.slvs> \
  --license MIT --category bracket --probe

# Preview without editing oss_cad_corpus.json:
PYTHONDONTWRITEBYTECODE=1 python3 -B LeanQbe/T/Examples/BRep/test/oss_corpus/oss_corpus.py \
  add https://github.com/<owner>/<repo>/blob/<branch>/<path/to/model.d3ddoc> \
  --license CERN-OHL-P-2.0 --dry-run
```

---

## 2. Everyday CLI Commands

All tools live in `LeanQbe/T/Examples/BRep/test/oss_corpus/` with zero external Python dependencies:

```bash
CLI="LeanQbe/T/Examples/BRep/test/oss_corpus/oss_corpus.py"

# List the curated corpus (filter by --app, --license, --tier, or --json)
PYTHONDONTWRITEBYTECODE=1 python3 -B "$CLI" list
PYTHONDONTWRITEBYTECODE=1 python3 -B "$CLI" list --app dune3d --license CERN-OHL

# Fetch & SHA-256-verify pinned models into /tmp/leanqbe_oss_cad_corpus/cache/
PYTHONDONTWRITEBYTECODE=1 python3 -B "$CLI" fetch --app all

# Statically inspect any local CAD file or remote GitHub/GitLab URL
PYTHONDONTWRITEBYTECODE=1 python3 -B "$CLI" inspect /path/to/part.FCStd
PYTHONDONTWRITEBYTECODE=1 python3 -B "$CLI" inspect https://github.com/carrotIndustries/usbkvm/blob/main/mech/case.d3ddoc

# Run live verification across SolveSpace, Zero-OCCT Dune 3D, and FreeCAD 1.1.3
PYTHONDONTWRITEBYTECODE=1 python3 -B "$CLI" run --app all --timeout 60 \
  --report /tmp/leanqbe_oss_cad_corpus/report.json \
  --md-report /tmp/leanqbe_oss_cad_corpus/report.md

# Run offline CI validation + unit tests (zero network required)
PYTHONDONTWRITEBYTECODE=1 python3 -B "$CLI" validate
PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover \
  -s LeanQbe/T/Examples/BRep/test/oss_corpus -v
```

### Runtime Binary Discovery (`run` subcommand)

| CAD App | Auto-Discovered Binaries / Libraries | Environment Overrides |
|---|---|---|
| **SolveSpace** | `slvs_studio_worker` + `solvespace-cli` (built by `adapters/solvespace/build_solvespace.sh`) | `SOLVESPACE_BIN_DIR` |
| **Dune 3D (Zero-OCCT)** | Compiles [`dune3d_corpus_runner.cpp`](./dune3d_corpus_runner.cpp) on demand into `/tmp/leanqbe_oss_cad_corpus/bin/` linking prebuilt Zero-OCCT objects from `adapters/dune3d/build_dune3d.sh` | `DUNE3D_BUILD_DIR` |
| **FreeCAD 1.1.3** | `freecadcmd` + `libverified_brep_fc.so` (built by `adapters/freecad/build_freecad.sh`) via [`freecad_corpus_probe.py`](./freecad_corpus_probe.py) | `FREECAD_CMD`, `VERIFIED_BREP_FC_LIB` |

Pass `--strict-slvs2` to enable `LEANQBE_SLVS2_STRICT=1` during SolveSpace and Dune 3D runs.

---

## 3. Curated 25-Model Corpus Catalog

All 25 models are verified downloadable via exact commit-pinned HTTPS raw URLs and are strictly
larger than our existing synthetic studio/unit fixtures (`3–9` groups):

| ID | App | Upstream Repository | License | Commit (12) | Feat | Size | Primary Ops |
|---|---|---|---|---|---:|---:|---|
| `slvs_rwpeterson_phasefreq_enclosure` | solvespace | `rwpeterson/phasefreq` | `MIT` | `0e1f88e73f20` | 11 | 487.7K | 5 SKETCH, 5 EXTRUDE |
| `slvs_tomsci_esp32_feather` | solvespace | `tomsci/feather-tft-case` | `MIT` | `00fd64bafe9e` | 15 | 467.9K | 7 SKETCH, 7 EXTRUDE |
| `slvs_tomsci_inky_statuspanel` | solvespace | `tomsci/inky-statuspanel-case` | `MIT` | `c988e1ce2718` | 27 | 1710.4K | 13 SKETCH, 13 EXTRUDE |
| `slvs_jensse_chaindisk_fixture` | solvespace | `jensse/chaindisk` | `CC0-1.0` | `e475644fd8f3` | 12 | 939.5K | 3 EXTRUDE, 2 REVOLVE, 1 ROTATE |
| `slvs_bonnee_drip_catcher` | solvespace | `bonnee/3d-models` | `CC-BY-4.0` | `178eb108366f` | 18 | 2049.1K | 6 EXTRUDE, 2 REVOLVE |
| `slvs_bonnee_screwdriver_bit_storage` | solvespace | `bonnee/3d-models` | `CC-BY-4.0` | `178eb108366f` | 23 | 1679.8K | 7 EXTRUDE, 2 LATHE, 3 ROTATE |
| `slvs_flowwie_cad_challenge_block` | solvespace | `Flowwie/SolveSpace-Daily-Engineering` | `CC-BY-SA-4.0` | `35803a16db84` | 22 | 968.4K | 10 SKETCH, 10 EXTRUDE |
| `slvs_kuroidoruido_k7_gbc_insert` | solvespace | `kuroidoruido/3d-print` | `GPL-3.0-or-later` | `aaeb51fbf0f9` | 22 | 993.8K | 10 EXTRUDE, 1 TRANSLATE |
| `d3d_carrot_macro_lens_adapter` | dune3d | `carrotIndustries/seek-shot-pro-macro-lens` | `CERN-OHL-1.2` | `7d8610a36e3f` | 8 | 30.2K | 2 extrude, 1 lathe, 1 polar_array |
| `d3d_williamd1k0_cyclecam_mount` | dune3d | `williamd1k0/cyclecam` | `LicenseRef-Do-License` | `40df8e9e52b6` | 11 | 147.0K | 4 extrude, 2 fillet |
| `d3d_carrot_smartcard_cover` | dune3d | `carrotIndustries/smartcard-breakout` | `CERN-OHL-1.2` | `760d7f16bec7` | 11 | 91.2K | 4 extrude, 1 chamfer (+STEP ref) |
| `d3d_carrot_sd_jig_toggle` | dune3d | `carrotIndustries/sd-card-reader-ex` | `CERN-OHL-P-2.0` | `b6ada13d1c9d` | 22 | 138.3K | 9 extrude, 1 fillet (+STEP ref) |
| `d3d_carrot_sd_jig` | dune3d | `carrotIndustries/sd-card-reader-ex` | `CERN-OHL-P-2.0` | `b6ada13d1c9d` | 26 | 166.5K | 10 extrude, 1 chamfer, 2 fillet |
| `d3d_carrot_usbkvm_case` | dune3d | `carrotIndustries/usbkvm` | `CERN-OHL-P-2.0` | `b945d3ee934a` | 22 | 248.2K | 6 extrude, 7 chamfer (+STEP ref) |
| `d3d_carrot_usbkvm_case_pro` | dune3d | `carrotIndustries/usbkvm` | `CERN-OHL-P-2.0` | `b945d3ee934a` | 22 | 322.9K | 8 extrude, 3 chamfer (+STEP ref) |
| `d3d_carrot_cyclotron_case` | dune3d | `carrotIndustries/cyclotron-smart` | `CERN-OHL-1.2` | `18843272724a` | 63 | 554.8K | 25 extrude, 7 chamfer, 2 lathe, 1 clone |
| `fc_freecad_engine_block` | freecad | `FreeCAD/FreeCAD` | `LGPL-2.1-or-later` | `a0659e0f9d7b` | 27 | 84.7K | Box, Cylinder, Extrusion, MultiFuse, Cut, Mirroring |
| `fc_freecad_partdesign_example` | freecad | `FreeCAD/FreeCAD` | `LGPL-2.1-or-later` | `a0659e0f9d7b` | 19 | 238.3K | Pad, Pocket, Revolution, Groove, Mirrored, PolarPattern |
| `fc_library_stepper_28byj48` | freecad | `FreeCAD/FreeCAD-library` | `CC-BY-3.0` | `abe9eaf52431` | 30 | 128.5K | 7 Box, 4 Cylinder, 6 Fuse, 5 Cut, 2 Pad, 1 Pocket |
| `fc_library_nema17_bracket` | freecad | `FreeCAD/FreeCAD-library` | `CC-BY-3.0` | `abe9eaf52431` | 18 | 65.9K | Box, Wedge, Cylinder, MultiFuse, Cut, Pocket, Chamfer, Fillet |
| `fc_library_ball_bearing` | freecad | `FreeCAD/FreeCAD-library` | `CC-BY-3.0` | `abe9eaf52431` | 15 | 66.6K | 6 Cylinder, 3 Cut, 1 MultiFuse, 1 Chamfer, 2 Fillet |
| `fc_library_nema17_motor` | freecad | `FreeCAD/FreeCAD-library` | `CC-BY-3.0` | `abe9eaf52431` | 54 | 556.9K | 7 Body, 9 Pad, 11 Pocket, 4 Chamfer, 2 Fillet, Hole, LinearPattern |
| `fc_humphrey2_blackbox_mount` | freecad | `Fabricatable-Machines/Humphrey2` | `CC-BY-SA-4.0` | `7c8daae72a08` | 11 | 76.1K | Pad, 3 Pocket, Fillet, Chamfer, Mirroring |
| `fc_thor_art1_top` | freecad | `AngelLM/Thor` | `CC-BY-SA-4.0` | `286b081fe6f0` | 27 | 278.9K | Revolution, 2 Pad, 7 Pocket, 4 Mirrored, PolarPattern, MultiTransform |
| `fc_thor_art1_body` | freecad | `AngelLM/Thor` | `CC-BY-SA-4.0` | `286b081fe6f0` | 53 | 3614.1K | 3 Pad, 19 Pocket, Revolution, Groove, Thickness, Fillet, Mirrored |

---

## 4. Live Baseline Test Matrix & Engineering Gaps Discovered

Executed live with `oss_corpus.py run --app all --timeout 60` against our verified SolveSpace
(`slvs_studio_worker` + `solvespace-cli`), 100% Zero-OCCT Dune 3D (`SolidModelVerified` + live
`SLVS2` Krawczyk certifier), and FreeCAD 1.1.3 + `libverified_brep_fc.so`:

### SolveSpace (8 models: 2 `PARTIAL_VERIFIED`, 6 `PARTIAL_FALLBACK`)

| ID | Status | Verified Groups | Exact Faces | Tris | Leaks | STEP BRepCheck | Time (ms) | Notes / Gap |
|---|---|---:|---:|---:|---:|---|---:|---|
| `slvs_tomsci_inky_statuspanel` | **PARTIAL_VERIFIED** | **13 / 13** | **189** | 3,542 | **0** | `None` (root gap) | 2,422.9 | All 13 solid groups certified (`CERT OK · 12 x64`); verified STEP writer omitted AP214 root product entities |
| `slvs_flowwie_cad_challenge_block` | **PARTIAL_VERIFIED** | **10 / 10** | **176** | 9,186 | 10 | `None` (root gap) | 12,450.3 | All 10 solid groups certified (`CERT OK · 15 x64`); same verified STEP AP214 root entity omission |
| `slvs_rwpeterson_phasefreq_enclosure` | **PARTIAL_FALLBACK** | 3 / 5 | 0 | 396 | 0 | `True` (1 solid) | 2,339.7 | Fail-closed `Cond4: naked half-edge 169 on face 31 (no twin)` on group 4 -> graceful `SShell` fallback |
| `slvs_tomsci_esp32_feather` | **PARTIAL_FALLBACK** | 4 / 7 | 0 | 646 | 0 | `True` (62 faces) | 3,842.0 | Fail-closed `Cond4: naked half-edge 304 on face 27 (no twin)` on group 5 -> graceful `SShell` fallback |
| `slvs_kuroidoruido_k7_gbc_insert` | **PARTIAL_FALLBACK** | 4 / 11 | 0 | 2,026 | 0 | `None` | 988.6 | Upstream `.slvs` sets `forceToMesh=1` (triangle-mesh-only) on later groups |
| `slvs_bonnee_screwdriver_bit_storage` | **PARTIAL_FALLBACK** | 2 / 12 | 0 | 4,321 | 36 | `None` | 2,213.4 | Upstream `.slvs` sets `forceToMesh=1` on later lathe/rotate groups |
| `slvs_bonnee_drip_catcher` | **PARTIAL_FALLBACK** | 1 / 8 | 0 | 5,571 | 12 | `None` | 1,929.2 | Upstream `.slvs` sets `forceToMesh=1` on revolve groups |
| `slvs_jensse_chaindisk_fixture` | **PARTIAL_FALLBACK** | 1 / 6 | 0 | 5,028 | 104 | `None` | 1,319.1 | Upstream `.slvs` sets `forceToMesh=1` on revolve/rotate groups |

### Dune 3D — 100% Zero-OpenCASCADE (8 models: 7 `PARTIAL_VERIFIED`, 1 `TIMEOUT`)

Every built final solid (`7 / 7`) exported valid AP214 STEP that passed **BOTH `BRepCheck=OK`
AND `BOPCheck=OK` (`100%`) in FreeCAD 1.1.3**, executing **`124,427` live verified x86-64 B-Rep
calls** and certifying **`96 / 98` sketch solves** via live verified `SLVS2` Krawczyk:

| ID | Status | Solid Groups Built | Faces | Tris | Live x64 Calls | SLVS2 Cert | STEP BRep + BOP | Time (ms) | Primary Gap(s) |
|---|---|---:|---:|---:|---:|---|---|---:|---|
| `d3d_carrot_sd_jig` | **PARTIAL_VERIFIED** | **10 / 13** | 92 | 3,636 | 30,491 | 22 / 22 | **OK + OK** | 962.0 | Chamfer non-planar edge; excessive fillet radius |
| `d3d_carrot_sd_jig_toggle` | **PARTIAL_VERIFIED** | **8 / 10** | 30 | 100 | 15,537 | 20 / 20 | **OK + OK** | 1,058.7 | 1 extrude watertightness fail-closed; fillet edge ID mismatch |
| `d3d_carrot_usbkvm_case_pro` | **PARTIAL_VERIFIED** | **8 / 11** | **179** | 8,604 | **50,661** | 18 / 18 | **OK + OK** | 17,688.2 | 1 chamfer fail-closed; 1 extrude `Cond4` naked half-edge |
| `d3d_carrot_smartcard_cover` | **PARTIAL_VERIFIED** | **3 / 5** | 95 | 4,080 | 11,445 | 8 / 9 | **OK + OK** | 704.5 | 1 extrude `Cond4` naked half-edge; chamfer non-planar edge |
| `d3d_carrot_macro_lens_adapter` | **PARTIAL_VERIFIED** | **2 / 4** | 34 | 3,032 | 1,878 | 7 / 7 | **OK + OK** | 1,126.0 | Polar array on empty predecessor; 1 extrude `Cond4` |
| `d3d_carrot_usbkvm_case` | **PARTIAL_VERIFIED** | **5 / 13** | 99 | 5,176 | 14,400 | 14 / 14 | **OK + OK** | 8,291.2 | Chamfer on curved edges / unmatched edge IDs; 1 extrude `Cond4` |
| `d3d_williamd1k0_cyclecam_mount` | **PARTIAL_VERIFIED** | **1 / 6** | 20 | 308 | 15 | 7 / 8 | **OK + OK** | 338.2 | Downstream extrude after fillet lacks Boolean-ready `BrepShell` |
| `d3d_carrot_cyclotron_case` | **TIMEOUT** | 0 / 0 | 0 | 0 | 0 | — | — | >60,000 | 63-group / 25-extrude / 842-constraint scaling stress target |

### FreeCAD 1.1.3 + `libverified_brep_fc.so` (9 models: 4 `PARTIAL_VERIFIED`, 4 `STOCK_OK_ADAPTER_GAP`, 1 `ERROR`)

`libverified_brep_fc.so` loaded cleanly (`ExactRat` x86-64 self-test `7/7` on all 9 runs) and
replayed supported Part CSG subgraphs (`Box`, `Cylinder`, `Fuse`/`MultiFuse`, `Cut`, `Common`)
live through verified x86-64 checkers (`1,405` live x64 calls, `26 / 29` exact volume matches):

| ID | Status | Stock OCCT Valid | Solids | Faces | Verified Replay Nodes (Bools / Vol Match / x64) | Time (ms) | Adapter Gap(s) |
|---|---|---|---:|---:|---|---:|---|
| `fc_freecad_engine_block` | **PARTIAL_VERIFIED** | `True` | 2 | 37 | **11** (4 bools, 9/11 match, **692** x64) | 1,688.2 | Rotated cylinders, `Part::Extrusion`, `Part::Mirroring` |
| `fc_library_stepper_28byj48` | **PARTIAL_VERIFIED** | `True` | 10 | 201 | **9** (1 bool, **9/9** match, **75** x64) | 629.3 | Rotated primitives, `PartDesign::Pad`/`Pocket` |
| `fc_library_nema17_bracket` | **PARTIAL_VERIFIED** | `True` | 1 | 43 | **3** (1 bool, **3/3** match, **149** x64) | 1,861.0 | `Part::Wedge`, `PartDesign::Pocket`/`Fillet`/`Chamfer` |
| `fc_library_ball_bearing` | **PARTIAL_VERIFIED** | `True` | 11 | 102 | **6** (2 bools, 5/6 match, **489** x64) | 1,957.2 | Partial cylinders, `Part::Chamfer`, `PartDesign::Fillet` |
| `fc_freecad_partdesign_example` | **STOCK_OK_ADAPTER_GAP** | `True` | 1 | 46 | 0 | 527.7 | Pure `PartDesign` (`Pad`, `Pocket`, `Revolution`, `Groove`, `PolarPattern`) |
| `fc_humphrey2_blackbox_mount` | **STOCK_OK_ADAPTER_GAP** | `True` | 2 | 52 | 0 | 494.1 | Pure `PartDesign` (`Pad`, `Pocket`, `Fillet`, `Chamfer`) |
| `fc_thor_art1_top` | **STOCK_OK_ADAPTER_GAP** | `True` | 1 | 133 | 0 | 739.3 | Pure `PartDesign` (`Revolution`, `Pad`, `Pocket`, `MultiTransform`) |
| `fc_thor_art1_body` | **STOCK_OK_ADAPTER_GAP** | `True` | 1 | 280 | 0 | 1,995.9 | Pure `PartDesign` (`Pad`, 19 `Pocket`, `Groove`, `Thickness`) |
| `fc_library_nema17_motor` | **ERROR** | `False` | 16 | 1,302 | 0 | 4,546.1 | Upstream OCCT 7.9.2 validity failure on one of 7 bodies + `PartDesign` gap |

---

## 5. Top Actionable Engineering Priorities Revealed by the Corpus

1. **SolveSpace AP214 STEP root product structure (`adapters/solvespace/`):** Emit
   `ADVANCED_BREP_SHAPE_REPRESENTATION` / `PRODUCT_DEFINITION_SHAPE` roots in verified STEP
   export (matching `adapters/dune3d/verified_brep/brep_adapter_common.hpp`) so fully-verified
   multi-stage parts like `slvs_tomsci_inky_statuspanel` (`13/13` verified, `189` faces) load
   as `BRepCheck=OK` closed solids in FreeCAD/OCCT.
2. **Coplanar / tangent Boolean `Cond4: naked half-edge (no twin)` seams (`runtime/brep_exact_core.c`):**
   Reproducible on 5 real-world models across both SolveSpace (`phasefreq_enclosure`,
   `esp32_feather`) and Dune 3D (`macro_lens_adapter`, `smartcard_cover`, `usbkvm_case_pro`).
3. **Dune 3D chamfer/fillet on curved edges & Boolean-ready fillet shells (`adapters/dune3d/`):**
   Enables full rebuild of `usbkvm_case`, `sd_jig`, and `cyclecam_mount`.
4. **Dune 3D 60-group scaling performance (`d3d_carrot_cyclotron_case`):** Real 63-group /
   25-extrude benchmark for optimizing incremental Boolean & constraint-certifier cost.
5. **FreeCAD `PartDesign` + rotated-placement bridge (`adapters/freecad/`):** Extending
   `fc_c_api.cpp` from axis-aligned Part CSG to sketch-based `Pad`/`Pocket`/`Revolution` and
   general placements unlocks full verified replay on `EngineBlock`, `PartDesignExample`,
   `Thor`, and `Humphrey2`.

---

## 6. Stage V5d-3 Honest 25-Model Static Feature Triage & Synthetic Strict Proxy Checks (`strict-audit`)

The `strict-audit` subcommand separates two distinct checks against `-DBREP_STRICT_VERIFIED_ONLY`
`libpybrep_strict.so` (`245` verified x86-64 symbols, `0` unverified C11 B-Rep symbols, `0` OCCT libs):

1. **Part A — Static Manifest Feature Triage (`oss_cad_corpus.json`)**: Classifies every feature entry
   across all 25 curated models into **Direct (`STRICT_SUPPORTED_OPS`)**, **Subset-Restricted
   (`STRICT_SUBSET_RESTRICTED_OPS`)** — ops where `libpybrep_strict.so` supports only a restricted exact
   subset (e.g., polygonal Z-extrude, polyhedral-only CSG Booleans, integer Z-cylinder, box-edge
   chamfer/fillet, SLVS2 algebraic constraints, Cayley/cyclotomic frames) — and **Fail-Closed
   (`STRICT_FAIL_CLOSED_OPS`)** (`LATHE`, `REVOLVE`, `Revolution`, `Groove`, `Hole`, `Cone`,
   `FORCE_TO_MESH`, external STEP refs, `clone`, `Wedge`, `Compound`, `FeaturePython`,
   `Part2DObjectPython`, `Draft`, `Thickness`, `MultiTransform`). Static JSON triage **never** claims
   full verification of multi-thousand-entity real CAD files (e.g., `slvs_tomsci_inky_statuspanel`,
   3,088 entities).
2. **Part B — Synthetic Feature-Pattern Proxy Verification**: Exercises `libpybrep_strict.so` on
   **synthetic feature-pattern proxy solids** (explicitly **not** live `.slvs`/`.d3ddoc`/`.FCStd` file
   replay), verifying explicit `StrictUnsupportedError` fail-closed rejection on each model's
   fail-closed ops, `StepVerify --strict`, and per-case gated FreeCAD 1.1.3 `BRepCheck=OK + BOPCheck=OK`.
   For **real** strict `.slvs` and `.d3ddoc` file replays, run `oss_corpus.py run` via
   `adapters/solvespace/` and `adapters/dune3d/` (see Section 4 above).

```bash
PYTHONDONTWRITEBYTECODE=1 VERIFIED_X64_OBJ_DIR=/path/to/x64_objs \
  python3 -B LeanQbe/T/Examples/BRep/test/oss_corpus/oss_corpus.py strict-audit \
  --report /tmp/leanqbe_oss_cad_corpus/strict_report.json \
  --md-report /tmp/leanqbe_oss_cad_corpus/strict_report.md

# Run offline + live strict corpus unit test suite (17 tests)
PYTHONDONTWRITEBYTECODE=1 VERIFIED_X64_OBJ_DIR=/path/to/x64_objs \
  python3 -B -m unittest discover -s LeanQbe/T/Examples/BRep/test/oss_corpus -v
```

### Part A — Static Manifest Feature Triage (`25` Models, `591` Feature Entries)

| App | Models | `STATIC_DIRECT_ONLY` | `STATIC_SUBSET_RESTRICTED` | `STATIC_FAIL_CLOSED` | Feature Entries (Dir / Sub / FC) | Primary Fail-Closed Ops |
|---|---:|---:|---:|---:|---:|---|
| **SolveSpace** (`.slvs`) | 8 | 0 | 4 | 4 | 1 / 143 / 10 | `FORCE_TO_MESH` (4), `REVOLVE` (2), `LATHE` (1) |
| **Dune 3D** (`.d3ddoc`) | 8 | 0 | 1 | 7 | 0 / 181 / 10 | External STEP ref (6), `lathe` (2), `clone` (1) |
| **FreeCAD** (`.FCStd`) | 9 | 0 | 1 | 8 | 14 / 200 / 32 | `Revolution`/`Groove`/`Hole`, `FeaturePython`/`Part2DObjectPython`, `Compound`, `Wedge`, `Draft`, `Thickness`, `MultiTransform` |
| **Total** | **25** | **0** | **6** | **19** | **15 / 524 / 52 (`2.5%` / `88.7%` / `8.8%`)** | Static JSON triage only — real file replays live in `adapters/{solvespace,dune3d}/` |

### Part B — Synthetic Feature-Pattern Proxy Verification (`libpybrep_strict.so`)

| App | Synthetic Proxies | Fail-Closed Reject Checks | `StepVerify --strict` | FreeCAD 1.1.3 (`BRepCheck+BOPCheck`, Per-Case Gated) |
|---|---:|---|---|---|
| **SolveSpace** patterns | 8 | **8 / 8** | **8 / 8** | **8 / 8 OK + OK** |
| **Dune 3D** patterns | 8 | **8 / 8** | **8 / 8** | **8 / 8 OK + OK** |
| **FreeCAD** patterns | 9 | **9 / 9** | **9 / 9** | **9 / 9 OK + OK** |
| **Total** | **25** | **25 / 25** | **25 / 25** | **25 / 25 OK + OK** |
