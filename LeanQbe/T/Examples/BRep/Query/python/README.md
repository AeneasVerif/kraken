<!--
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# `pybrep_query` — Exact Algebraic B-Rep Python API (v0.1 + v0.2) & A/B Benchmarks

A CadQuery-inspired Python frontend, opaque-pointer C11 `ctypes` bridge, parametric demo registry,
and FreeCAD/OpenCASCADE A/B benchmark suite built on top of `LeanQbe/T/Examples/BRep/Query/`.

Unlike floating-point CAD wrappers that suffer from epsilon vertex-merging (`10^-7` mm) or
catastrophic cancellation on coplanar/tangent configurations, `pybrep_query` passes exact rationals
(`int`, `Fraction`, `Decimal`, exact strings like `"10 + 1e-8"`) and exact algebraic coordinates in
real primitive number fields `Q(theta)` up to degree 16 (`BREP_NF_PRIMITIVE` + D5 dynamic splitting)
directly into the exact B-Rep kernel, solves coupled nonlinear 0-D semi-algebraic systems via
`flint_solve` (`the_solve` / `for_each_solve`) with independent proof-carrying RUR certificate checks
(`flint_solve_check_rur_cert`), and computes certified `#validRange` bifurcation intervals via
LeanQbe-verified FLINT `QqbarCert` + `Groebner`.

---

## 1. Architecture & Directory Layout

```text
  Python Caller / Browser CAD Studio (../studio/)
     │
     ▼
  pybrep_query.py + solve_v02.py + demos.py + demos_v02.py
     │  ctypes (opaque void* handles — ABI-stable across BrepNumField deg<=16 upgrades)
     ▼
  _build.py  ──► lazily compiles into <tmpdir>/pybrep_query_cache_<uid>/ (mode 0o700, -j4 cap)
     │
     ├──► pybrep_bridge.c + pybrep_bridge_v02.c + brep_exact_core.c + constraints_solve.c (-fPIC)
     └──► libflint_vr_pic_<hash>.a  (symbol-isolated -fPIC archive exporting strictly 10 symbols:
                                     4 flint_vr_* + 6 flint_solve_*/flint_nf_*)
```

| File | Purpose |
| --- | --- |
| `__init__.py` | Public package re-exports (`Workplane`, `Solid`, `solve_2d`, `valid_range_1d`, `the_solve`, `for_each_solve`, `AlgPool`, `PolySystem`, etc.). |
| `_build.py` | Content-hashed lazy compiler (`pybrep_bridge_v2`) targeting UID-scoped `0o700` `<tmpdir>/pybrep_query_cache_<uid>` (zero build artifacts in git, `-j4` cap, 10-symbol `ld -r` + `objcopy` archive verified via `nm`, atomic `.so` install, `PYBREP_NO_FLINT_VR=1` escape hatch). |
| `pybrep_bridge.c` | Core C11 `-std=c11 -O2 -fPIC -Wall -Wextra -Werror` opaque-pointer `ctypes` shim over `brep_exact_core.h`, `constraints_solve.h`, `query_runtime_helpers.h`, and `flint_valid_range.h`, exposing `pyb_capabilities()` (`15` when all v0.2 features are active) and `pyb_max_field_deg()` (`16`). |
| `pybrep_bridge_v02.c` | Wave-2 C11 `-std=c11 -O2 -fPIC -Wall -Wextra -Werror` bridge for `flint_solve_system` (with mandatory independent `flint_solve_check_rur_cert` per root), `flint_nf_join_primitive`, `flint_nf_eval_sign`, `BqAlgPool`, `BREP_NF_PRIMITIVE` (`deg <= 16`) primitives, and `pyb_shell_minpoly_str`. |
| `pybrep_query.py` | Exact rational parser (`as_rat`, no `eval`), `Solid`, CadQuery-compatible fluent `Workplane`, exact 2D constraint solver, 1D `#validRange`, direct `flint_isolate_factors` / `flint_buchberger_elim`, and v0.2 re-exports. |
| `solve_v02.py` | Wave-2 sparse multivariate `PolyExpr` / `PolySystem` DSL (`poly_var`, `dist_sq_2d`, `dist_sq_3d`, `tangent_circle_circle_eq`), fail-closed `flint_solve_system`, `the_solve`, `for_each_solve`, `flint_nf_join_primitive`, `flint_nf_eval_sign`, `flint_solve_check_rur_cert`, `AlgPool` / `AlgScalar`, and `shell_minpoly_str`. |
| `demos.py` | Shared parametric model registry merging all 5 v0.1 demos (`bracket`, `flange`, `kissing_pipes`, `tight_clearance`, `irrational_slot`) with the 4 v0.2 demos from `demos_v02.py`. |
| `demos_v02.py` | Flagship v0.2 parametric demos matching `DemosV02.lean` at their defaults: `truss_3radical` (deg 8), `apollonius_pocket` (deg 2), `pentagon_flange` (deg 4), and `tripod_boss` (deg 2). |
| `benchmarks.py` | Deterministic Exact-vs-IEEE754 degeneracy suite + live A/B benchmarks against installed FreeCAD / OpenCASCADE (`freecadcmd`). |
| `test_pybrep_query.py` | End-to-end verification suite covering v0.1 + v0.2 solvers, RUR tamper rejection, D5 subfield collapse, FFI bounds guards, all 9 parametric demos, and real FreeCAD 1.1.3 STEP AP214 round-trip checks. |

---

## 2. Quick Usage

All Python commands run with `PYTHONDONTWRITEBYTECODE=1 python3 -B` so no `__pycache__` is written
into the repository. The shared library compiles lazily on first import into
`<tmpdir>/pybrep_query_cache_<uid>/` and is cached by SHA-256 content hash.

```python
import sys
from pathlib import Path

sys.path.insert(0, str(Path("LeanQbe/T/Examples/BRep/Query/python").resolve()))
import pybrep_query as pq

# 1. CadQuery-compatible fluent API with exact rational coordinates
plate = pq.Workplane("XY").box(40, 20, 6, centered=False)
boss = pq.Workplane("XY").workplane(offset=6).center(30, 10).circle(6).extrude(6)
bore = pq.Workplane("XY").workplane(offset=-1).center(10, 10).circle(3).extrude(14)

part = plate.union(boss).cut(bore)
assert part.check_watertight()
part.export_step("/tmp/bracket_example.step")

# 2. Exact 1D #validRange with irrational quadratic barriers via FLINT QqbarCert
vr = pq.valid_range_1d(
    barriers=[[-2, 0, 1], [-5, 0, 1]],
    dom_lo=-3,
    dom_hi=3,
    pred=lambda p: 2 < p * p < 5,
)
print(vr.formatted)  # (-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))

# 3. Wave-2 General 0-D Semi-Algebraic Solver (`the_solve`) + Degree-4 Pentagon in Q(sin(2pi/5))
c_v, s_v = pq.poly_var(0), pq.poly_var(1)
pent_sys = pq.PolySystem(
    nvars=2,
    eqs=[4 * (c_v**2) + 2 * c_v - 1, s_v**2 + c_v**2 - 1],
    ineqs=[(c_v, pq.INEQ_GT), (s_v, pq.INEQ_GT)],
)
with pq.AlgPool() as pool:
    root, (c, s) = pool.the_solve(pent_sys)
    assert root.rur_certified and root.field.deg == 4
    c2, s2 = 2 * (c * c) - 1, 2 * (c * s)
    R = pool.rat(25)
    verts = [(R, 0), (R * c, R * s), (R * c2, R * s2), (R * c2, -(R * s2)), (R * c, -(R * s))]
    pent = pool.make_extrude_poly_z(verts, 0, 8)
    print(pent.stats().field.degree, pent.minpoly_str())  # 4, 16z^4 - 20z^2 + 5
```

### Flagship v0.2 Parametric Demos (`demos_v02.py`)

| Model ID | Exact Field & Minimal Polynomial | `#validRange` | Canonical Probes (`DemosV02.lean`) |
| --- | --- | --- | --- |
| `truss_3radical` | `Q(sqrt(2), sqrt(3), sqrt(5))` deg 8 (`z^8 - 40z^6 + 352z^4 - 960z^2 + 576`) | `(0, 7/2)` | in `(2,2,3)`, out `(10,12,3)` |
| `apollonius_pocket` | `Q(sqrt(2))` deg 2 (`34z^2 - 420z + 1225`) | `(0, 8)` | in `(18,18,4)`, out `(8,8,5)` |
| `pentagon_flange` | `Q(sin(2pi/5))` deg 4 (`16z^4 - 20z^2 + 5`) | `(8, 18)` | in `(10,0,6)`, out `(0,0,6)` |
| `tripod_boss` | `Q(sqrt(2))` deg 2 (`z^2 - 128`) | `(3, 7)` | in `(2,2,2)`, out `(12,13,2)` |

### Environment Variables

- `PYBREP_CACHE_DIR`: Override build cache directory (default: `<tmpdir>/pybrep_query_cache_<uid>`,
  mode `0o700`, UID-owned non-symlink; paths inside the repository tree are rejected).
- `PYBREP_BRIDGE_SO`: Optional path to a prebuilt `libpybrep_bridge_*.so` shared library to load
  directly, bypassing the lazy compiler cache.
- `PYBREP_NO_FLINT_VR=1`: Skip FLINT C0 extraction and link only `constraints_solve.c`'s built-in
  exact square-free Sturm isolator (disables `flint_vr` and `flint_solve`).
- `FREECADCMD`: Path to `freecadcmd` for Tier-4 STEP verification and OCCT A/B benchmarks (auto-detects
  `freecadcmd` on `PATH` or `/usr/bin/freecadcmd`).

---

## 3. Running Tests & A/B Benchmarks

```bash
# Syntax check (out-of-tree bytecode)
PYTHONDONTWRITEBYTECODE=1 python3 -B -c '
import py_compile, tempfile
from pathlib import Path
with tempfile.TemporaryDirectory() as td:
    for p in sorted(Path("LeanQbe/T/Examples/BRep/Query/python").glob("*.py")):
        py_compile.compile(str(p), cfile=f"{td}/{p.stem}.pyc", doraise=True)
'

# Full v0.1 + v0.2 suite (includes FLINT solve/RUR, D5 splitting, all 9 demos, and FreeCAD STEP check)
PYTHONDONTWRITEBYTECODE=1 python3 -B LeanQbe/T/Examples/BRep/Query/python/test_pybrep_query.py

# A/B benchmarks (Exact vs IEEE-754 + live FreeCAD 1.1.3 / OCCT 7.9.2 comparison)
PYTHONDONTWRITEBYTECODE=1 python3 -B LeanQbe/T/Examples/BRep/Query/python/benchmarks.py --quick
```

### Measured A/B Benchmark Summary (`benchmarks.py --quick`, FreeCAD 1.1.3 / OCCT 7.9.2)

- **Exact vs IEEE-754 Degeneracy Suite (4/4 exact PASS; IEEE-754 fails 4/4):**
  - `orient3d_i64` (`2^54 + 1` cancellation): `pybrep = -1` vs `ieee754 = 0` (`0.015 ms`).
  - `Q(sqrt(5))` Lucas-Fibonacci sign (`n = 75, 76`): `pybrep = (+1, -1)` vs `ieee754 = (0, 0)` (`0.033 ms`).
  - `10^-8` mm exact rational halfspace boundary: exact `1000000001/100000000` (`0.329 ms`).
  - FLINT `QqbarCert` `1e-6` close root separation: 6 roots, 7 interleaving exact samples (`1.386 ms`).
- **Live CAD Kernel A/B (`pybrep_query` vs FreeCAD 1.1.3 / OCCT 7.9.2):**
  - Box-Cut-Cylinder: `6.50 ms` vs `44.77 ms` (watertight, matching volume `4630.354`).
  - Kissing Tangent Pipes & Gusset: `57.50 ms` vs `143.91 ms` (watertight, matching volume `21653.879`).
  - Algebraic Bolt-Circle Flange (`Q(sqrt(2), sqrt(5))`): `582.75 ms` (`F = 42, S = 1`, exact deg-4 countersinks, matching volume `19851.142`) vs `214.09 ms`.
  - `10^-8` mm Tight-Clearance Union: `1.70 ms` (**exact `S = 2, F = 12, V = 16`**) vs `33.56 ms` (**OCCT collapses the `10^-8` mm gap into `S = 1, F = 10, V = 12`**).
- **Tier-4 FreeCAD 1.1.3 / OCCT 7.9.2 STEP AP214 Round-Trip:** **9/9 PASS** (`bracket`, `flange`,
  `kissing_pipes`, `tight_clearance`, `irrational_slot`, `truss_3radical`, `apollonius_pocket`,
  `pentagon_flange`, `tripod_boss` — all `Closed`, `Valid=True`, `BRepCheck=OK`).

---

## 4. Trust Boundary

This directory strictly separates formally verified Lean/C0 artifacts from unverified runtime and
wrapper code:

### Formally Verified Components (`<= std3`, `0 sorry`)
- **Verified FLINT C0 Core inside `libflint_vr_pic_<hash>.a`:** When `flint_vr_active=True` (the
  default), arbitrary-precision integer/rational/polynomial/ball/real-algebraic primitives and
  Groebner/root-isolation routines (`Flint.Src.{Mag,Arf,Arb,Acb,FmpzPoly,FmpqPoly,FmpqMat,
  FmpzMpoly,Groebner,Qqbar,QqbarRoots,QqbarCert}`) are extracted directly from LeanQbe-verified
  C0 sources and isolated behind strictly 10 exported symbols (`ld -r` + `objcopy`).

### Unverified Components (Checked Fail-Closed at Runtime)
- **C11 `flint_solve` RUR / NF Orchestration (`flint_solve{,_nf,_gb,_rur}.c`):** The 0-D
  Buchberger/Rouillier trace-RUR and primitive-element join orchestrator is unverified C11 code
  built on top of the verified FLINT C0 primitives. Every returned root in `pybrep_bridge_v02.c`
  is checked fail-closed by the independent `flint_solve_check_rur_cert` verifier (checking IVT
  enclosure, equation reduction mod `M(t)`, and exact D5/IVT/Arb inequality signs).
- **Python Frontend, Build Glue, & C11 Shims:** `pybrep_query.py`, `solve_v02.py`, `demos.py`,
  `demos_v02.py`, `_build.py`, `benchmarks.py`, `pybrep_bridge.c`, and `pybrep_bridge_v02.c` are
  unverified convenience/FFI layers with strict input bounds validation.
- **Standalone C11 B-Rep Kernel & Checkers:** `_build.py` compiles `BRep/runtime/brep_exact_core.c`
  and `Query/runtime/constraints_solve.c` as standalone C11 without `-DBREP_LINK_VERIFIED_X64`, so
  `brep_cert_check` and `brep_x64_verify_mesh_out_watertight` execute their C11 reference
  implementations rather than linked SysV x86-64 machine-code objects (for live linked verified
  x86-64 machine-code checking, run `../test/run_query_tests.sh --flint-vr`).
- **Fail-Closed Runtime Enforcement:** Every Boolean runs `brep_cert_check` (Cond 1–5) and raises
  `BooleanError` on violation; positive-dimensional or high-degree systems raise `PositiveDimError` /
  `DegreeExceededError`; invalid parameters raise `ParameterInvalidError`; exported meshes verify
  watertightness; and STEP AP214 exports are round-trip validated by `brep_verify_step_watertight`
  plus independent OpenCASCADE `BRepCheck` in `test_pybrep_query.py` when `freecadcmd` is present.

---

## 5. Stage V5d-3 / Wave G5 Strict Verified-Only Mode (`-DBREP_STRICT_VERIFIED_ONLY` / `libpybrep_strict.so`)

Set `BREP_STRICT_VERIFIED_ONLY=1` (and `VERIFIED_X64_OBJ_DIR=/path/to/verified_x64_objs`) to run
`pybrep_query` exclusively through `libpybrep_strict.so` (`pybrep_bridge_strict.c`, compiled with
`-std=c11 -DBREP_STRICT_VERIFIED_ONLY -fPIC -shared -O3 -Wall -Wextra -Werror`), linking **ONLY**
the 19 kernel-verified SysV x86-64 objects (`libvbrep.a` = 18 BRep verified `.o`s incl.
`NativeBRepVKernelCad3D` + `verified_slvs2_krawczyk_x64.o`) — **ZERO** `brep_exact_core.c`,
**ZERO** `brep_minkowski*`, **ZERO** `brep_hlr*`, **ZERO** `brep_freeform*`, **ZERO**
`verified_brep_bezier_cert_x64.o`, and **ZERO** OpenCASCADE libraries. Wave G5 delegates
`s_promote_shell_pbt`, holed-polygon 2D loop simplicity validation, and `BREP_WITH_VOIDS` convex
containment LIVE to kernel-verified `leanqbe_brep_vkcad3d_*` (exposing `vkcad3d_check_convex_containment`,
`vkcad3d_check_2d_loop_simple`, and `vkcad3d_run_tangent_cad_demo` in Python).

### Build, Binary Audit, & Strict Verification Commands

```bash
# 1. Build & nm-audit libpybrep_strict.so (fails closed if any unverified ^brep_, ^c11_, or OCCT leaks)
PYTHONDONTWRITEBYTECODE=1 VERIFIED_X64_OBJ_DIR=/path/to/x64_objs \
  python3 -B LeanQbe/T/Examples/BRep/Query/python/_build.py --strict-verified-only --json

# 2. Run strict verified-only suite (all 19 verified families + LC_ALL=C & LC_ALL=de_DE.utf8 + FreeCAD 1.1.3)
PYTHONDONTWRITEBYTECODE=1 VERIFIED_X64_OBJ_DIR=/path/to/x64_objs \
  python3 -B LeanQbe/T/Examples/BRep/Query/python/test_pybrep_strict.py -v
```

### Measured Wave G5 Strict Metrics

- **`nm` / ELF Binary Audit (`libpybrep_strict.so`):** **`261`** defined verified text symbols
  (`255` `leanqbe_brep_*` + `6` `leanqbe_slvs2_*` across all `19` families), **`0`** unverified
  `^brep_` symbols (excluding verified `*_img_base` labels), **`0`** `^c11_` symbols, **`0`** OCCT libs.
- **Live Strict Suite (`test_pybrep_strict.py`):** **5/5 PASS** (`> 0` live silicon calls in every
  one of the `19` verified families; legacy C11/freeform operations fail closed via `StrictUnsupportedError`
  without ever loading `libpybrep_bridge_*.so`).
- **Locale-Safe STEP & FreeCAD 1.1.3 Oracle:** **22/22 PASS** (`11` AP214/AP242 exports under `LC_ALL=C` +
  `11` under `LC_ALL=de_DE.utf8` covering polyhedral CSG, holed extrusions, Minkowski chamfers,
  VKernelFillet modes, Steinmetz bicylinders, `BREP_WITH_VOIDS` hollow cavities, torus-sphere,
  cone-cylinder, and oblique ellipses — all `StepVerify --strict err=0` and FreeCAD 1.1.3
  `BRepCheck=OK + BOPCheck=OK`).
- **600-Seed Verified VKernel CSG Fuzzer (`test/verified_vkernel_csg_fuzzer.c`):** Links exclusively
  against `libvbrep.a` (`255` verified BRep symbols, `0` unverified `^brep_`, `0` OCCT), exercising
  live `leanqbe_brep_vkcad3d_*` (`promote_poly_to_pbt`, `check_convex_containment`,
  `check_2d_loop_simple`, `build_and_regularize`, `cad3d_ops=600`):
  - `-O3 -Wall -Wextra -Werror`: **600/600 seeds, `22,907` checks (`--step-dir`; `22,883` without), `0` failures**, **32/32** dumped
    stratified STEP models **100% PASS** in FreeCAD 1.1.3 (`BRepCheck=OK + BOPCheck=OK`).
  - `-fsanitize=address,undefined,leak` (`detect_leaks=1`): **600/600 seeds, `22,883` checks, `0` findings**.
  - `-fsanitize=thread` (`--threads 4`): **600/600 seeds across 4 threads, `22,883` checks, `0` data races**.
