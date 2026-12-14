<!--
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# `pybrep_query` — Exact Algebraic B-Rep Python API & A/B Benchmarks

A CadQuery-inspired Python frontend, opaque-pointer C11 `ctypes` bridge, parametric demo registry,
and FreeCAD/OpenCASCADE A/B benchmark suite built on top of `LeanQbe/T/Examples/BRep/Query/`.

Unlike floating-point CAD wrappers that suffer from epsilon vertex-merging (`10^-7` mm) or
catastrophic cancellation on coplanar/tangent configurations, `pybrep_query` passes exact rationals
(`int`, `Fraction`, `Decimal`, exact strings like `"10 + 1e-8"`) and exact quadratic algebraic
points in `Q(sqrt(d))` directly into the exact B-Rep kernel and computes certified `#validRange`
bifurcation intervals via LeanQbe-verified FLINT `QqbarCert` + `Groebner`.

---

## 1. Architecture & Directory Layout

```text
  Python Caller / Browser CAD Studio (../studio/)
     │
     ▼
  pybrep_query.py + demos.py  (CadQuery-compatible Workplane / Solid / exact solvers)
     │  ctypes (opaque void* handles — ABI-stable across BrepNumField upgrades)
     ▼
  _build.py  ──► lazily compiles into /tmp/pybrep_query_cache/ (content-hashed, -j4 cap)
     │
     ├──► pybrep_bridge.c + brep_exact_core.c + constraints_solve.c (-fPIC -shared)
     └──► libflint_vr_pic_<hash>.a  (symbol-isolated -fPIC FLINT QqbarCert + Groebner,
                                     exposing only the 4 flint_vr_* entrypoints)
```

| File | Purpose |
| --- | --- |
| `__init__.py` | Public package re-exports (`Workplane`, `Solid`, `solve_2d`, `valid_range_1d`, etc.). |
| `_build.py` | Content-hashed lazy compiler targeting `tempfile.gettempdir()/pybrep_query_cache` (zero build artifacts in git, `-j4` cap, atomic `.so` install, `PYBREP_NO_FLINT_VR=1` escape hatch). |
| `pybrep_bridge.c` | Thin C11 `-std=c11 -O2 -fPIC -Wall -Wextra -Werror` opaque-pointer `ctypes` shim over `brep_exact_core.h`, `constraints_solve.h`, `query_runtime_helpers.h`, and `flint_valid_range.h` (with `#ifdef PYBREP_HAVE_FLINT_SOLVE` Wave-2 hook; compiles cleanly against both base `BREP_NF_MAX_DEG == 4` and extended `BREP_NF_PRIMITIVE`). |
| `pybrep_query.py` | Exact rational parser (`as_rat`, no `eval`), `Solid`, CadQuery-compatible fluent `Workplane`, exact 2D constraint solver, 1D `#validRange`, direct `flint_isolate_factors` / `flint_buchberger_elim`, and Wave-2 `solve_poly_system` hook. |
| `demos.py` | Shared parametric model registry implementing the 4 landed v0.1 `Demos.lean` models (`bracket`, `flange`, `kissing_pipes`, `tight_clearance`) plus `irrational_slot` (`(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))`). |
| `benchmarks.py` | Deterministic Exact-vs-IEEE754 degeneracy suite + live A/B benchmarks against installed FreeCAD / OpenCASCADE (`freecadcmd`). |
| `test_pybrep_query.py` | 14-test end-to-end verification suite including STEP AP214 structural + FreeCAD round-trip verification. |

---

## 2. Quick Usage

All Python commands run with `PYTHONDONTWRITEBYTECODE=1 python3 -B` so no `__pycache__` is written
into the repository. The shared library compiles lazily on first import into
`/tmp/pybrep_query_cache/` and is cached by SHA-256 content hash (`< 5 ms` on subsequent runs).

```python
import sys
from pathlib import Path

sys.path.insert(0, str(Path("LeanQbe/T/Examples/BRep/Query/python").resolve()))
import pybrep_query as pq

# CadQuery-compatible fluent API with exact rational coordinates
plate = pq.Workplane("XY").box(40, 20, 6, centered=False)
boss = pq.Workplane("XY").workplane(offset=6).center(30, 10).circle(6).extrude(6)
bore = pq.Workplane("XY").workplane(offset=-1).center(10, 10).circle(3).extrude(14)

part = plate.union(boss).cut(bore)
assert part.check_watertight()
stats = part.stats()
print(f"F={stats.n_faces} S={stats.n_sheets} chi={stats.euler_chi} vol={stats.exact_vol:.3f}")
part.export_step("/tmp/bracket_example.step")

# Exact 1D #validRange with irrational quadratic barriers via FLINT QqbarCert
vr = pq.valid_range_1d(
    barriers=[[-2, 0, 1], [-5, 0, 1]],
    dom_lo=-3,
    dom_hi=3,
    pred=lambda p: 2 < p * p < 5,
)
print(vr.formatted)  # (-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))
```

### Environment Variables

- `PYBREP_CACHE_DIR`: Override build cache directory (default: `<tmpdir>/pybrep_query_cache_<uid>`,
  mode `0o700`, UID-owned non-symlink; paths inside the repository tree are rejected).
- `PYBREP_BRIDGE_SO`: Optional path to a prebuilt `libpybrep_bridge_*.so` shared library to load
  directly, bypassing the lazy compiler cache.
- `PYBREP_NO_FLINT_VR=1`: Skip FLINT C0 extraction and link only `constraints_solve.c`'s built-in
  exact square-free Sturm isolator.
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

# Full 14-test suite (includes live FLINT #validRange, all 5 demos, and FreeCAD STEP check)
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

---

## 4. Trust Boundary

This directory strictly separates formally verified Lean artifacts from unverified runtime and
wrapper code:

### Formally Verified Components (`<= std3`, `0 sorry`)
- **Verified FLINT `#validRange` Archive (`libflint_vr_pic_<hash>.a`):** When `flint_vr_active=True`
  (the default), 1D barrier real-root isolation and Buchberger elimination execute LeanQbe-verified
  `Flint.Src.{QqbarCert,Groebner}` C0 sources compiled into a symbol-isolated `-fPIC` archive
  exposing strictly the 4 `flint_vr_*` entrypoints (`ld -r` + `objcopy --keep-global-symbols`).

### Unverified Components (Checked Fail-Closed at Runtime)
- **Python Frontend, Build Glue, & C11 Shim:** `pybrep_query.py`, `demos.py`, `_build.py`,
  `benchmarks.py`, and `pybrep_bridge.c` are unverified convenience/FFI layers.
- **C11 Solid Producer & Standalone C11 Checkers:** `_build.py` compiles `BRep/runtime/brep_exact_core.c`
  and `Query/runtime/constraints_solve.c` as standalone C11 without `-DBREP_LINK_VERIFIED_X64`, so
  `brep_cert_check` and `brep_x64_verify_mesh_out_watertight` execute their C11 reference
  implementations rather than linked SysV x86-64 machine-code objects (for live linked verified
  x86-64 machine-code checking, run `../test/run_query_tests.sh`).
- **Fail-Closed Runtime Enforcement:** Every Boolean call runs `brep_cert_check` (Cond 1–5) and
  raises `BooleanError` on violation; invalid parameters raise `ParameterInvalidError`; every
  exported mesh checks watertightness; and every STEP AP214 export is round-trip validated by
  `brep_verify_step_watertight` (`0` naked edges, `0` broken loops, `0` collapsed vertices) plus
  independent OpenCASCADE `BRepCheck` in `test_pybrep_query.py` when `freecadcmd` is present.
