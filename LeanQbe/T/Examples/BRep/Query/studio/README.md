<!--
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Localhost Browser CAD Studio (`LeanQbe/T/Examples/BRep/Query/studio/`)

A self-contained, zero-CDN, localhost-only (`127.0.0.1`) Browser CAD Studio for interactively
exploring parametric exact B-Rep models (v0.1 quadratic/contact demos and v0.2 general 0-D
semi-algebraic demos up to degree 8), scrubbing exact algebraic `#validRange` intervals and
bifurcation ticks, inspecting minimal polynomials `M(z) = 0`, RUR/D5 certification badges, and
topological invariants, and downloading watertight ISO-10303-21 STEP AP214 solids in one click.

---

## 1. Architecture & Directory Layout

```text
  Browser (http://127.0.0.1:8765/)
     │  index.html + style.css + app.js + renderer3d.js (100% offline, strict CSP)
     ▼
  server.py  (127.0.0.1-only ThreadingHTTPServer, bounded LRU cache, static allowlist)
     │  imports ../python/{demos,demos_v02,pybrep_query}
     ▼
  Exact B-Rep Kernel (BREP_NF_PRIMITIVE deg <= 16 + D5) + FLINT #validRange & flint_solve (RUR)
```

| File | Purpose |
| --- | --- |
| `server.py` | Localhost-only `ThreadingHTTPServer` (`127.0.0.1` enforced, 30s socket timeout), bounded mesh/STEP LRU caches, static allowlist, strict CSP & HTML-escaped responses, and JSON/STEP REST endpoints surfacing v0.2 `minpoly`, `rur_certified`, `d5_splitting`, and `flint_solve_active` metadata. |
| `index.html` | Dark-mode engineering studio layout (header bar with `FLINT Solve (deg <= 16)` capability chip, grouped v0.2/v0.1 model selector, minimal polynomial & RUR/D5 algebraic field inspector, topological invariants, 3D viewport toolbar, fail-closed degeneracy overlay, bottom `#validRange` scrubber dock). |
| `style.css` | Offline CAD Studio stylesheet (zero external fonts or CDNs) with distinct degree tier badges (`deg 1`, `deg 2`, `deg 4`, flagship `deg 8`). |
| `renderer3d.js` | Zero-dependency WebGL 1.0 Phong + CAD crease/wireframe + face-color + grid/axes renderer with orbit/pan/zoom/preset views, optional `window.THREE` adapter hook, and automatic Canvas 2D depth-sorted fallback. |
| `app.js` | Frontend controller using `textContent` / `createElement` + `escapeHtml`, `AbortController`-debounced live scrubbing, interactive `#validRange` SVG interval & bifurcation timeline, exact rational input (`1/100000000`, `7/4`), minimal polynomial & RUR/D5 badge display, and 1-click STEP download. |
| `test_studio.py` | End-to-end automated test suite verifying loopback binding enforcement, path-traversal blocking, XSS/HTML escaping (including untrusted `minpoly` strings), 405/501 security headers, schema compatibility, clean thread shutdown, and live real-kernel `/api/*` execution across all v0.1 and v0.2 models. |

---

## 2. Launching the Studio & Running Tests

Run with `PYTHONDONTWRITEBYTECODE=1 python3 -B` so no `__pycache__` directory is created in git:

```bash
# Start on default port 8765 (strictly bound to 127.0.0.1)
PYTHONDONTWRITEBYTECODE=1 python3 -B LeanQbe/T/Examples/BRep/Query/studio/server.py

# Start on an ephemeral port (prints the bound http://127.0.0.1:<port>/ URL)
PYTHONDONTWRITEBYTECODE=1 python3 -B LeanQbe/T/Examples/BRep/Query/studio/server.py --port 0

# Run full automated security + API + live real-kernel end-to-end test suite
PYTHONDONTWRITEBYTECODE=1 python3 -B LeanQbe/T/Examples/BRep/Query/studio/test_studio.py -v
```

### Supported Parametric Models (9 Models: 5 v0.1 + 4 Flagship v0.2)

Models are discovered dynamically from `../python/demos.py` (which integrates `demos_v02.py`):

#### v0.2 General 0-D Semi-Algebraic Demos (`Query/Ref/DemosV02.lean`, `flint_solve` + `BREP_NF_PRIMITIVE`)
1. `truss_3radical` — **3-Radical Truss** (`Q(sqrt(2), sqrt(3), sqrt(5))`, **deg 8**, `M(z) = z^8 - 40z^6 + 352z^4 - 960z^2 + 576`, `p` = Boss Elevation Offset, default `2`, `#validRange` `(0, 7/2)`).
2. `apollonius_pocket` — **Apollonius 3-Tangent Pocket** (`Q(sqrt(2))`, **deg 2**, 3-circle external tangency with `r > 0` branch guard, `p` = pocket floor thickness, default `3`, `#validRange` `(0, 8)`).
3. `pentagon_flange` — **Exact Regular Pentagon Flange** (`Q(sin(2*pi/5))`, **deg 4**, `M(z) = 16z^4 - 20z^2 + 5`, stepped regular 5-gon flange unioned with concentric 5-gon hub minus central bore, `p` = Hub Circumradius, default `14`, `#validRange` `(8, 18)`).
4. `tripod_boss` — **Coupled 3D Tripod Boss** (`Q(sqrt(2))`, **deg 2**, 3-sphere intersection `(12, 13, 8*sqrt(2))` driving pillar + spherical cap + coaxial bore, `p` = spherical cap radius, default `5`, `#validRange` `(3, 7)`).

#### v0.1 Quadratic / Contact Demos (`Query/Ref/Demos.lean`)
5. `bracket` — Parametric Countersink Bracket (`Q`, deg 1, `#validRange` `(0, 20)` over `[-5, 25]`).
6. `flange` — Algebraic Bolt-Circle Flange (`Q(sqrt(2), sqrt(5))`, `#validRange` `(25/2, 55/2)`).
7. `kissing_pipes` — Kissing Tangent Pipes & Gusset (`Q`, `#validRange` `(0, 10)` with live `touch_line` & `touch_face`).
8. `tight_clearance` — `10^-8` mm Tight-Clearance Blocks (`Q`, `[-5, 5]`, shell bifurcation at `p = 0`, exact `S = 2` at `p = 1/100000000`).
9. `irrational_slot` — Irrational Clearance Bridge (`(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))` with 4 certified quadratic irrational bifurcation ticks).

---

## 3. HTTP API Endpoints

| Route | Response |
| --- | --- |
| `GET /`, `/style.css`, `/renderer3d.js`, `/app.js` | Static Studio assets served from an explicit allowlist (`..` and unlisted paths return `404`). |
| `GET /api/health` | JSON `{status, host, port, backend}` including `brep_core`, `flint_vr_active`, `flint_solve_active`, `nf_primitive_active`, and `max_field_deg` (up to `16`). |
| `GET /api/models` | JSON catalog of available parametric models (v0.1 & v0.2), presets, domains, and normalized backend capabilities. |
| `GET /api/valid_range?model=<id>` | Certified valid intervals, exact bifurcation roots/brackets, and rational samples from `flint_valid_range`. |
| `GET /api/mesh?model=<id>&p=<val>&segs=<n>` | Triangulated mesh (`positions`, `normals`, `face_ids`, `bbox`) and topological + algebraic invariants (`category`, `V`, `E`, `F`, `S`, `V-E+F`, `chi`, `genus`, `exact_volume`, `watertight`, `cert_ok`, `field_badge`, `field_degree`, `field_kind`, `minpoly`, `rur_certified`, `d5_splitting`, `extra_invariants`). Returns HTTP `200` with `{"valid": false, "error": ...}` when `p` hits an invalid/degenerate parameter so scrubbing fails closed cleanly. |
| `GET /api/export.step?model=<id>&p=<val>` | Watertight ISO-10303-21 AP214 STEP file (`Content-Type: application/step`, `Content-Disposition: attachment`, `X-Watertight-Verified: true`), or HTTP `422` JSON on invalid parameters. |

---

## 4. Security & Trust Boundary

### Localhost & Web Security Controls
- **Loopback-Only Binding & Hardened HTTP Handler:** `validate_loopback_host()` accepts only
  `127.0.0.1` / `localhost` and always binds `ThreadingHTTPServer` to `"127.0.0.1"`; passing
  `--host 0.0.0.0` or any external address exits with an error. `StudioRequestHandler` sets a
  30s socket timeout (`timeout = 30.0`), closes connections cleanly on 405 (`Allow: GET`,
  `Connection: close`), and overrides `send_error()` so 501 / unhandled HTTP methods emit
  HTML-escaped bodies and all security headers.
- **Strict Content & XSS Hygiene:** Responses include `X-Content-Type-Options: nosniff`,
  `X-Frame-Options: DENY`, `Referrer-Policy: no-referrer`, and `Content-Security-Policy: default-src 'self'`.
  JSON payloads escape `<`, `>`, `&` as Unicode escapes (`\u003c`, `\u003e`, `\u0026`), including
  all error strings and `minpoly` strings; error pages are HTML-escaped; and `app.js` renders all
  dynamic text via `textContent` / `createElement` (no `innerHTML`, `eval`, or `new Function`).
- **No Shell Execution:** `server.py` never invokes a shell (`shell=True` is absent) and serves
  static assets exclusively from `STATIC_ALLOWLIST`.

### Verified vs. Unverified Trust Boundary
- **Formally Verified Components (`<= std3`, `0 sorry`):** When the backend reports
  `flint_vr_active: true` / `flint_solve_active: true`, the underlying arbitrary-precision
  polynomial, ball, real-algebraic, and Groebner primitives (`Flint.Src.{Mag,Arf,Arb,Acb,FmpzPoly,
  FmpqPoly,FmpqMat,FmpzMpoly,Groebner,Qqbar,QqbarRoots,QqbarCert}`) are extracted from
  LeanQbe-verified C0 sources inside the 10-symbol isolated FLINT archive.
- **Unverified Components (Fail-Closed Checked at Runtime):** The Studio server (`server.py`),
  browser UI/WebGL renderer (`index.html`, `style.css`, `renderer3d.js`, `app.js`), `pybrep_query`
  / `solve_v02` / `demos` / `demos_v02` Python wrappers, C11 `flint_solve{,_nf,_gb,_rur}.c`
  orchestration & `flint_solve_check_rur_cert` verifier, and standalone C11 B-Rep producer/checkers
  (`brep_exact_core.c` with `BREP_NF_PRIMITIVE` D5 splitting, `constraints_solve.c`) are unverified
  code. Every v0.2 solved root is checked fail-closed by the independent C11
  `flint_solve_check_rur_cert` routine (surfaced as `rur_certified` in `/api/mesh`), and as noted
  in `../python/README.md`, `pybrep_query` runs the C11 implementations of `brep_cert_check`,
  `brep_x64_verify_mesh_out_watertight`, and `brep_verify_step_watertight` fail-closed at runtime
  (blocking STEP downloads on invalid parameters or failed checks); for live linked kernel-verified
  x86-64 machine-code checking, run `../test/run_query_tests.sh --flint-vr`.

---

## 5. Stage V5d-3 Strict Verified-Only Mode (`--strict-verified-only`)

Launch CAD Studio with `--strict-verified-only` (or `BREP_STRICT_VERIFIED_ONLY=1` plus
`VERIFIED_X64_OBJ_DIR=/path/to/x64_objs`) to route all modeling, tessellation, and AP214/AP242
STEP exports exclusively through `libpybrep_strict.so` (`245` kernel-verified x86-64 symbols,
`0` unverified `^brep_` symbols, `0` OCCT libs), failing closed (`HTTP 422`) on legacy/freeform
authoring and KKT endpoints while keeping default non-strict mode 100% backwards-compatible.

```bash
# Start Studio in strict verified-only mode on an ephemeral port
PYTHONDONTWRITEBYTECODE=1 VERIFIED_X64_OBJ_DIR=/path/to/x64_objs \
  python3 -B LeanQbe/T/Examples/BRep/Query/studio/server.py --port 0 --strict-verified-only

# Run strict Studio API + locale (LC_ALL=C & de_DE.utf8) + FreeCAD 1.1.3 BRepCheck+BOPCheck tests
(cd LeanQbe/T/Examples/BRep/Query/studio && \
 PYTHONDONTWRITEBYTECODE=1 VERIFIED_X64_OBJ_DIR=/path/to/x64_objs \
 python3 -B -m unittest -v test_studio.TestStrictVerifiedStudio)
```

### Measured Strict Studio Results

- **`/api/health`:** Reports `strict_verified_only: true`, `verified_total_syms: 245`,
  `unverified_brep_syms: 0`, `occt_libs: 0`.
- **Strict Catalog (7 models):** `strict_csg_bracket`, `strict_filleted_block`, `strict_rounded_box`,
  `strict_chamfered_cube`, `strict_steinmetz`, `strict_sphere_in_box_void` (`BREP_WITH_VOIDS`),
  `strict_torus_sphere_diff`.
- **Fail-Closed Enforcement:** Legacy/freeform `POST /api/author/*`, `POST /api/drag/step`, and
  `POST /api/kkt/*` return `HTTP 422` JSON with `strict_verified_only: true`.
- **STEP Export + FreeCAD 1.1.3 Strict Oracle:** **7/7 PASS** (`6` under `LC_ALL=C` + `1` under
  `LC_ALL=de_DE.utf8`, both AP214 and AP242, `X-Step-Verified-X64: true`, FreeCAD 1.1.3
  `BRepCheck=OK + BOPCheck=OK` + exact volume verification).
