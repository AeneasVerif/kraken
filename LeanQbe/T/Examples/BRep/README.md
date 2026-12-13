# Verified Exact B-Rep CAD Kernel (`LeanQbe/T/Examples/BRep/`)

An exact, proof-carrying, performance-competitive B-Rep CAD kernel built in LeanQbe Extended C0
(`<= std3`, `0 sorry`, `0 admit`, `0 native_decide`, `0 bv_decide`, `0` Mathlib, `0/18` strict
firewall) with clean-room Apache-2.0 integration adapters for **SolveSpace**, **Dune 3D**, and
**FreeCAD**.

---

## 1. Trust Boundary: Verified LeanQbe Machine Code vs. Unverified C11 Driver

This directory strictly separates the **formally verified kernel** from the **unverified C11
geometric producer/driver**:

### A. Formally Verified LeanQbe Core (Zero `sorry`, `<= std3` `#assert_std3` on Every Public Theorem)
- **78 / 78 verified Extended C0 functions across 11 modules** (`Ref/`, `Src/`, `Spec/`, `Proofs/`):
  1. `Tier0` (`18` fns, closed `brepTier0Unit`): IEEE-754 order-key bijection, `BrepIvBox3`, `14-DOP`,
     `BrepFb64` interval arithmetic + centered-form implicit disjointness, exact 128-bit `orient2d_i128`.
  2. `PoolTransfer` (`10` fns, `brepPoolTransferSegCert`): zero-leak cross-`BiPool` deep copy across
     `bi/br/arf/arb/acb/zpoly/qpoly/mpoly/qqbar` + $O(1)$ `brep_scr_reset`.
  3. `NumField` (`8` fns, `brepNumFieldSegCert`): exact $\mathbb{Q}(\alpha)$ arithmetic and sign.
  4. `CertCheck` (`3` fns, `brepCertCheckSegCert`): Cond 1 closed-2-manifold sheet topology
     ($V-E+F = 2-2g$, twin involution, per-edge degree-2 uniqueness) + L0/L1/L2 disjointness items.
  5. `CertCheckV2` (`5` fns, closed `brepCertCheckV2Unit`): regularized Boolean truth table, BVH
     cover-tree lift to `SetDisjoint3`, Cond 3 disjoint sheet bijection (with bounded-$\mathbb{R}^3$
     `any_outside != 0` supporting nested hollow shells), Cond 5 infinity-anchored ray parity,
     Cond 2/3 UV face cover.
  6. `PointInFace` (`3` fns, `brepPointInFaceSegCert`): exact 128-bit Dan Sunday UV winding
     (`|coord| < 2^60` guard), square-free ray-poly simplicity, exact `BigRat` moment-curve ray-plane hit.
  7. `QuadricSurf` (`4` fns, `brepQuadricSurfSegCert`): exact cross-zero 2-ULP Mode B fingerprint guard,
     stereographic `(1,1,2)` rational arc evaluation, rational plane eval, zero-sqrt rational torus pullback.
  8. `BivPoly` (`12` fns, `brepBivPolySegCert`): dynamic $\mathbb{Z}[s][t]$ bivariate polys, vertical
     content, Collins–Brown Subresultant PRS, certified BKS box-walls, exact Sylvester resultant.
  9. `UvArrange` (`8` fns, closed `brepUvArrangeUnit`): 4-ULP outward key clamp, full-`i64` 128-bit
     mul equality, arena-indirect DCEL twin/pole invariants, collinear `LINE` merge, CW hole probe,
     loop nesting, coplanar face merge `Set3` preservation.
  10. `ShellExport` (`3` fns, `brepShellExportSegCert`): SolveSpace `>= 2`-arc loop split rule,
      `triMeshWatertight_zero_naked_edges` (blocking degenerate tris, pancakes, 4-incident non-manifold
      edges, and $T \cup (-T)$ double-shells), exact 128-bit face-level Jacobian winding.
  11. `TopoName` (`4` fns, closed `brepTopoNameUnit`): total provenance order, collision-free
      sortedness, `toponame_bsearch_tnp_immune` (FreeCAD/SolveSpace/Dune 3D TNP immunity), and
      Boolean lineage parity.
- **Whole-Module Composed `QbeUnit`s (`Proofs/{PureGprFullUnit,ExactRatUnit,FullUnit,GroebnerSet3Bridge,MasterSoundness}.lean`):**
  - `brepPureGprFullUnit`: **43** pure-GPR functions (`0` externs, `0` exits, `0` malloc).
  - `brepExactRatUnit`: **47** arbitrary-precision functions (`40` `Std.BigNum` `BigInt`/`BigRat`/`QDelta`
    + `7` `BigRat` B-Rep geometry & pool-transfer functions; zero symbol overlap with `brepPureGprFullUnit`).
  - `brepSubsetAUnit`: **404** functions (`326` `flintQqbarRootsMod` + `78` B-Rep).
  - `brepFullUnit`: **580** functions (`491` `flintCalciumModule` + `11` `flintGroebner_fns` + `78` B-Rep).
  - `GroebnerSet3Bridge`: lifts `Flint.Proofs.GroebnerBRepBridge` L3 Nullstellensatz disjointness and
    surface coincidence directly into `BRep.Ref.Set3`.
  - `MasterSoundness`: composes Cond 1–5 + `Set3` `dense_agreement_uniqueness` + L3 Nullstellensatz +
    `triMeshWatertight_zero_naked_edges` + `toponame_bsearch_tnp_immune`.
- **Kernel-Verified Dual-Arch Machine Code (`Amd64/` + `Arm64/`, `Realization byteSem`, `<= std3`):**
  - `NativeBRepPureGprFull` (**43** exported functions, SysV x86-64 + AAPCS64).
  - `NativeBRepExactRat` (**47** functions, **21** exported `BigInt`/`BigRat` + B-Rep symbols, SysV x86-64 + AAPCS64).
  - `NativeBRepSoundness` (**18** SysV x86-64 + **18** AAPCS64 = **36** lifted `CodeImage.Spec byteSem`
    and end-to-end `Returns byteSem` -> `Set3` / watertightness / TNP-immunity theorems).
    *Scope note:* At the flat-buffer `NativeAbi` `byteSem` wrapper layer (`CallSpecs.lean`),
    `brepCheckBvhCoverTreeDom` (#2) and `brepTopoNameCheckLineageDom` (#11) specialize to
    leaf-only cover trees and `n_c = 0` empty-output lineage respectively; full multi-level BVH
    cover trees and arbitrary `n_c > 0` lineage are proved at the QBE-IR `ModuleOk` layer
    (`brepPureGprFullUnit`), and L3 Nullstellensatz algebraic disjointness/coincidence is proved
    in `GroebnerSet3Bridge` / `brepFullUnit`.

### B. Unverified C11 Geometric Producer & Driver (`runtime/brep_exact_core.{h,c}`)
- `runtime/brep_exact_core.c` is an **unverified** GMP-free C11 solid-modeling engine (exact $\mathbb{Q}(\theta)$
  SSI, UV arrangement, coplanar sub-face merging, triangulation, STEP AP214 export, and witness producer)
  that compiles cleanly under `-std=c11 -Wall -Wextra -Werror`.
- When linked with `-DBREP_LINK_VERIFIED_X64` against the kernel-verified `.S`/`.o` emitted on demand by
  `scripts/EmitBRepAsm.lean`, `runtime/brep_exact_core.c` and the CAD adapters invoke the **kernel-verified
  LeanQbe x86-64 machine code live** for Tier-0 filters, Mode B 2-ULP guards, Cond 1–5 proof-carrying
  Boolean certification, UV arrangement checks, mesh watertightness & export-loop checks, and TNP lineage/bsearch
  (`41/43` distinct verified `NativeBRepPureGprFull` symbols exercised live across the 3 CAD suites, plus
  `NativeBRepExactRat` arbitrary-precision `BigInt`/`BigRat` geometry verification).
- Only the Lean-verified certificate checkers and lifted `byteSem` entrypoints are in the formal soundness claim:
  any structural, combinatorial, topology, parity, watertightness, loop-split, or provenance violation in a
  candidate witness is rejected fail-closed (`BREP_ERR_CERT_FAIL`), whereas the geometric witness-bridge
  hypotheses tying C11 producer outputs to $\mathbb{R}^3$ (`RaySamplesCoverSolids`, `hBvhModels`, and the
  per-face `uv_loops_ok`/`no_cross_ok` geometric semantics) remain explicit assumptions on the unverified producer.

---

## 2. Directory Layout

- `Ref/`, `Src/`, `Spec/`, `Proofs/`: Formally verified LeanQbe Extended C0 kernel & proofs (`78/78` fns).
- `Build/`, `Amd64/`, `Arm64/`: Strategy-A co-located dual-arch `Realization byteSem` targets & lifted soundness.
- `Hub.lean`: Subsystem hub (auto-synced by `scripts/sync_hubs.py`).
- `runtime/`: Single-file C11 engine (`brep_exact_core.{h,c}`) + `Makefile`.
- `adapters/solvespace/`: Clean-room Apache-2.0 SolveSpace bridge (`cag_bridge.{h,cpp}`, `Makefile` taking `SOLVESPACE_DIR=`).
- `adapters/dune3d/`: Clean-room Apache-2.0 Dune 3D `SolidModelVerified` bridge (`solid_model_verified.{hpp,cpp}`, `Makefile` taking `DUNE3D_DIR=`).
- `adapters/freecad/`: Clean-room Apache-2.0 FreeCAD `TopoShape`/`ElementMap` adapter (`freecad_verified_brep.{hpp,cpp}`, `Makefile`).
- `test/`: Live silicon unit tests (`verified_pure_gpr_full_test.c`, `verified_exact_rat_test.c`),
  `t25_mt_stress.c`, `srf_ab_benchmark.cpp`, `dune3d_verified_bench.cpp`, `freecad_adapter_test.cpp`,
  and standalone `run_tests.sh`.

No `.S`, `.o`, binaries, or GPLv3 upstream CAD source files are checked into git.

---

## 3. Building & Running Tests

### Emit Verified x86-64 Assembly on Demand (from Repo Root)
```bash
lake env lean --run scripts/EmitBRepAsm.lean --target pure_gpr_full --out /tmp/verified_brep_pure_gpr_full_x64.S
lake env lean --run scripts/EmitBRepAsm.lean --target exact_rat --out /tmp/verified_brep_exact_rat_x64.S
```

### Run Standalone Verified Silicon + FreeCAD + `T25` Suite
```bash
bash LeanQbe/T/Examples/BRep/test/run_tests.sh
```

### Run with Optional Local SolveSpace & Dune 3D Checkouts (and Optional Visual Report)
```bash
SOLVESPACE_DIR=/path/to/solvespace DUNE3D_DIR=/path/to/dune3d \
  bash LeanQbe/T/Examples/BRep/test/run_tests.sh --render /tmp/brep_visual_report
```
When `SOLVESPACE_DIR` and/or `DUNE3D_DIR` are provided, `run_tests.sh` automatically compiles and runs
the head-to-head SolveSpace (`srf_ab_benchmark`) and Dune 3D (`dune3d_verified_bench`) suites linked
live against the kernel-verified x86-64 object files. Passing `--render [out_dir]` emits headless
Z-buffered Phong visual-inspection PNGs, contact sheets, and `index.html` across all 73 CAD tests
(`0` overhead when omitted).
