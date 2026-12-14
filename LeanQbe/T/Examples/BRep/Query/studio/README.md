<!--
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-->

# Localhost Browser CAD Studio (`LeanQbe/T/Examples/BRep/Query/studio/`)

A self-contained, zero-CDN, localhost-only (`127.0.0.1`) Browser CAD Studio for interactively
exploring parametric exact B-Rep models, scrubbing exact algebraic `#validRange` intervals and
bifurcation ticks, inspecting topological invariants and number-field degrees, and downloading
watertight ISO-10303-21 STEP AP214 solids in one click.

---

## 1. Architecture & Directory Layout

```text
  Browser (http://127.0.0.1:8765/)
     │  index.html + style.css + app.js + renderer3d.js (100% offline, strict CSP)
     ▼
  server.py  (127.0.0.1-only ThreadingHTTPServer, bounded LRU cache, static allowlist)
     │  imports ../python/{demos,pybrep_query}
     ▼
  Exact B-Rep Kernel + FLINT #validRange  (brep_exact_core + constraints_solve + flint_vr)
```

| File | Purpose |
| --- | --- |
| `server.py` | Localhost-only `ThreadingHTTPServer` (`127.0.0.1` enforced), bounded mesh/STEP LRU caches, static allowlist, strict CSP & HTML-escaped responses, and JSON/STEP REST endpoints. |
| `index.html` | Dark-mode engineering studio layout (header bar, model & invariant sidebar, 3D viewport toolbar, fail-closed degeneracy overlay, bottom `#validRange` scrubber dock). |
| `style.css` | Offline CAD Studio stylesheet (zero external fonts or CDNs). |
| `renderer3d.js` | Zero-dependency WebGL 1.0 Phong + CAD crease/wireframe + face-color + grid/axes renderer with orbit/pan/zoom/preset views, optional `window.THREE` adapter hook, and automatic Canvas 2D depth-sorted fallback. |
| `app.js` | Frontend controller using `textContent` / `createElement` + `escapeHtml`, `AbortController`-debounced live scrubbing, interactive `#validRange` SVG interval & bifurcation timeline, exact rational input (`1/100000000`, `7/4`), and 1-click STEP download. |
| `test_studio.py` | End-to-end automated test suite verifying loopback binding enforcement, path-traversal blocking, XSS/HTML escaping, schema compatibility, clean thread shutdown, and live real-kernel `/api/*` execution across all models. |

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

### Supported Parametric Models (v0.1 Landed + Wave-2 Extensible Registry)

Models are discovered dynamically from `../python/demos.py` (`list_models()`, `get_valid_range()`,
`build_model()`), so adding new models in `demos.py` automatically surfaces them in the Studio UI:

1. `bracket` — Parametric Countersink Bracket (`(0, 20)` over `[-5, 25]`).
2. `flange` — Algebraic Bolt-Circle Flange (`(25/2, 55/2)`, live `Q(sqrt(2))` & `Q(sqrt(5))` countersinks).
3. `kissing_pipes` — Kissing Tangent Pipes & Gusset (`(0, 10)` with live `touch_line` & `touch_face`).
4. `tight_clearance` — `10^-8` mm Tight-Clearance Blocks (`[-5, 5]`, shell bifurcation at `p = 0`, exact `S = 2` at `p = 1/100000000`).
5. `irrational_slot` — Irrational Clearance Bridge (`(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))` with 4 certified quadratic irrational bifurcation ticks).

---

## 3. HTTP API Endpoints

| Route | Response |
| --- | --- |
| `GET /`, `/style.css`, `/renderer3d.js`, `/app.js` | Static Studio assets served from an explicit allowlist (`..` and unlisted paths return `404`). |
| `GET /api/health` | JSON `{status, host, port, backend}` including `flint_vr_active` and `nf_primitive_active`. |
| `GET /api/models` | JSON catalog of available parametric models, presets, domains, and backend capabilities. |
| `GET /api/valid_range?model=<id>` | Certified valid intervals, exact bifurcation roots/brackets, and rational samples from `flint_valid_range`. |
| `GET /api/mesh?model=<id>&p=<val>&segs=<n>` | Triangulated mesh (`positions`, `normals`, `face_ids`, `bbox`) and topological invariants (`V`, `E`, `F`, `S`, `V-E+F`, `chi`, `genus`, `exact_volume`, `watertight`, `cert_ok`, algebraic field badge). Returns HTTP `200` with `{"valid": false, "error": ...}` when `p` hits an invalid/degenerate parameter so scrubbing fails closed cleanly. |
| `GET /api/export.step?model=<id>&p=<val>` | Watertight ISO-10303-21 AP214 STEP file (`Content-Type: application/step`, `Content-Disposition: attachment`, `X-Watertight-Verified: true`), or HTTP `422` JSON on invalid parameters. |

---

## 4. Security & Trust Boundary

### Localhost & Web Security Controls
- **Loopback-Only Binding:** `validate_loopback_host()` accepts only `127.0.0.1` / `localhost` and
  always binds `ThreadingHTTPServer` to `"127.0.0.1"`; passing `--host 0.0.0.0` or any external
  address exits with an error.
- **Strict Content & XSS Hygiene:** Responses include `X-Content-Type-Options: nosniff`,
  `X-Frame-Options: DENY`, `Referrer-Policy: no-referrer`, and `Content-Security-Policy: default-src 'self'`.
  JSON payloads escape `<`, `>`, `&` as Unicode escapes; error pages are HTML-escaped; and `app.js`
  renders all dynamic text via `textContent` / `createElement` (no `innerHTML`, `eval`, or `new Function`).
- **No Shell Execution:** `server.py` never invokes a shell (`shell=True` is absent) and serves
  static assets exclusively from `STATIC_ALLOWLIST`.

### Verified vs. Unverified Trust Boundary
- **Formally Verified Components (`<= std3`, `0 sorry`):** When the backend reports
  `flint_vr_active: true`, `/api/valid_range` isolates barrier roots using LeanQbe-verified
  `Flint.Src.{QqbarCert,Groebner}` C0 sources compiled into the symbol-isolated `flint_vr` archive.
- **Unverified Components (Fail-Closed Checked at Runtime):** The Studio server (`server.py`),
  browser UI/WebGL renderer (`index.html`, `style.css`, `renderer3d.js`, `app.js`), `pybrep_query`
  wrapper, and standalone C11 B-Rep producer/checkers (`brep_exact_core.c`, `constraints_solve.c`)
  are unverified code. As noted in `../python/README.md`, `pybrep_query` runs the C11 implementations
  of `brep_cert_check`, `brep_x64_verify_mesh_out_watertight`, and `brep_verify_step_watertight`
  fail-closed at runtime (blocking STEP downloads on invalid parameters or failed checks); for live
  linked kernel-verified x86-64 machine-code checking, run `../test/run_query_tests.sh`.
