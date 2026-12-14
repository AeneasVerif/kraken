# Verified C0 Canonical `GeomVert`-ID STEP AP214 Serializer (`StepExport`)

100% pure-GPR, self-contained verified C0 serializer (`29` functions, `0` externs, `0` exits,
`0` rodata, `0` `malloc`, `0` recursion, `<= 5` args/fn) compiling to **dual-arch SysV x86-64
(`Amd64`) and AAPCS64 (`Arm64`) `Realization byteSem`** (`<= std3`, `0` `sorry`, FrameCalc V2.8
with `0` `bv_omega`/`sep_ac`, `100%` `#assert_std3` on every public theorem).

## Module Inventory

| Layer | Files | LOC | Verified Guarantees |
|---|---|---:|---|
| C0 Source & Spec | `BRep/Src/StepExport.lean`, `BRep/Spec/StepExport.lean` | 1,861 | 29 pure-GPR C0 fns, 6 LP64 `_Static_assert` structs, `[P-Spec]`-clean pure ISO-10303-21/AP214 byte-stream encoder (`stepExportBytes`) and `Spec.XFree` contracts |
| Math & Bijection | `BRep/Proofs/StepExportMath.lean` | 995 | Closed-form 6-tier disjoint entity-ID allocation (`cp_id(i)=10+2i`, `vp_id(i)=11+2i`), exact `GeomVert <-> CARTESIAN_POINT` bijection (`stepCpId_injective`, `geomVertOfCpId_{left,right}Inv`, zero vertex aliasing), ISO-10303-21/AP214 framing, sticky overflow-sentinel `StepBufState` algebra |
| FrameCalc V2.8 WP & `QbeUnit` | `BRep/Proofs/StepExport{Core,Validate,Emit1,Emit2}Wp.lean`, `StepExportWp.lean`, `StepExportUnit.lean` | 4,875 | Full memory safety (`[buf, buf + cap)` bounds, read-only input tables), exact output length + byte-for-byte `stepExportBytes` correspondence, complete `{0, 1, 6}` status characterization (`brep_step_export_canonical_complete`), 29-fn `brepStepExportSegCert`, closed `brepStepExportMod_ok` + `brepStepExportUnit : QbeUnit` |
| Dual-Arch Machine Code | `scripts/manifests/brep_step_export_native.json`, `BRep/Build/StepExport/Flat.lean`, `BRep/{Amd64,Arm64}/NativeBRepStepExport{/**,.lean}` | 1,651 | Strategy-A sharded `Amd64` (`9,030` bytes `.text`, `12` exports, `0` relocations) + `Arm64` `brepStepExportReal : Realization byteSem brepStepExportUnit` (`#assert_std3`) |
| Live x86-64 Silicon Smoke Test | `BRep/test/test_verified_step_export.c` | 791 | 5-suite C11 ASan+UBSan+LSan harness executing the LeanQbe-emitted x86-64 `.o`: canonical cube (`5,645` B, `138` unique `#id`s), T31 `1 um` zero-epsilon aliasing torture, quadric surfaces + inner `FACE_BOUND` hole + 2-arc loops, exhaustive `5,645`-capacity exact `malloc(cap)` OOB sweep `[0..5645]`, and `9/9` invalid-topology rejections |

## Verification Commands

```bash
scripts/build_bounded.sh --stop-beam -j 4 -m 32G -t 900 --wfail \
  LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport \
  LeanQbe.T.Examples.BRep.Arm64.NativeBRepStepExport
python3 scripts/gen_native_sharded.py --manifest scripts/manifests/brep_step_export_native.json --check
python3 scripts/check_firewall.py --require-isa --data-proof --purity-ref --purity-spec --modsys
```

## Trust Boundary

- **Proved End-to-End to Dual-Arch Machine Code (`<= std3`, `0` `sorry`, `byteSem`):**
  - Strict `[buf, buf + cap)` memory safety, zero heap allocation, read-only preservation of all 6 input scene arrays, termination, exact output byte length, and byte-for-byte equality with the pure Lean ISO-10303-21 / AP214 ASCII encoder `stepExportBytes`.
  - Complete mutually exclusive status characterization (`brep_step_export_canonical_complete`): `rc = 6#64` (`BREP_ERR_CERT_FAIL`) iff `cap <= stepMaxCap ∧ ¬ StepSceneValid sc` (ruling out vacuous validator refusal stubs), and for every `StepSceneValid sc ∧ cap <= stepMaxCap` (`BREP_STEP_MAX_CAP`), `rc ≠ 6#64`, `rc = 1#64` (`BREP_OK`) iff `(stepExportBytes sc).length <= cap` (with `*out_len = (stepExportBytes sc).length`), and `rc = 0#64` (`BREP_ERR_OOM`, `*out_len = 0`) iff `cap < (stepExportBytes sc).length`.
  - Strictly disjoint 6-tier `#entity_id` allocation and exact `GeomVert <-> CARTESIAN_POINT/VERTEX_POINT` bijection (eliminating epsilon-based vertex collapse / aliasing).
  - Runtime pre-validation rejecting non-canonical IDs, degenerate edges (`v_start = v_end` or `len_um = 0`), loops with `< 2` half-edges, and broken loop vertex chains (`BREP_ERR_CERT_FAIL`).
- **Explicit Scope Limits & Caller Preconditions (Outside `StepExport` Kernel):**
  1. **Multi-Sheet & Edge Curve Preconditions:** When `n_sheets > 1`, the caller guarantees every sheet `si < n_sheets` contains `>= 1` face (preventing ISO 10303-42 empty `CLOSED_SHELL('...', ())`), and `edges[e].curve_kind` is assumed `1 = LINE`.
  2. **Fixed-Point Micron Representation (`i64` scaled by `10^-6`):** Coordinates, direction vectors, lengths, and quadric radii are passed as `i64` integer micron counts formatted deterministically in pure GPR (`[-]<int>.<6 digits>`, removing libc `snprintf`/FP formatting from the TCB); quantization from exact algebraic `BrepShell` coordinates into `BrepStepDesc` happens in the caller adapter.
  3. **Analytic Edge/Surface Scope:** Emits straight `LINE` edge curves and analytic quadric surfaces (`PLANE`, `CYLINDRICAL_SURFACE`, `SPHERICAL_SURFACE`, `CONICAL_SURFACE`, `TOROIDAL_SURFACE`, fallback `SURFACE`); `POLYLINE` / rational B-spline (`B_SPLINE_CURVE_WITH_KNOTS`) curve emission remains in `brep_exact_core.c` (`brep_export_step`).
  4. **Global Manifoldness & File I/O:** Global orientable 2-manifold watertightness (`2`-incident edges / zero self-intersection) is certified upstream by `CertCheck`/`ShellExport`; flushing the serialized byte buffer to disk (`fopen`/`fwrite`) remains in the thin host I/O wrapper.
  5. **Lifted Native CallSpecs:** Both `Amd64` and `Arm64` close `@[native_realization] brepStepExportReal : Realization byteSem brepStepExportUnit`; per-function `CodeImage.Spec` ABI wrappers can be lifted directly via `brepStepExportReal.lift` when consumed by downstream native theorems.
