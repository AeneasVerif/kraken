#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""End-to-end security and functional test suite for LeanQbe CAD Studio.

Runs against an injectable mock backend unconditionally (testing host-binding
restrictions, path-traversal guards, XSS/HTML escaping, headers, caching, and
clean shutdown), and automatically runs full end-to-end verification against
the real C11/FLINT kernel whenever ../python/demos.py is present.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import http.client
import json
import math
from pathlib import Path
import sys
import threading
import unittest
from typing import Any
from urllib.parse import quote

STUDIO_DIR = Path(__file__).resolve().parent
PYTHON_DIR = STUDIO_DIR.parent / "python"
if str(STUDIO_DIR) not in sys.path:
    sys.path.insert(0, str(STUDIO_DIR))

import server as studio_server  # noqa: E402


# ---------------------------------------------------------------------------
# Injectable mock backend mirroring the frozen ../python/{pybrep_query,demos}
# ---------------------------------------------------------------------------

class MockParameterInvalidError(ValueError):
    def __init__(self, reason: str, p_exact: str = "") -> None:
        super().__init__(reason)
        self.reason = reason
        self.p_exact = p_exact


@dataclass
class MockFieldInfo:
    kind: str
    degree: int
    label: str
    quad_d: int = 1
    quad_d2: int = 1


@dataclass
class MockTopologyStats:
    vertices: int
    edges: int
    faces: int
    sheets: int
    half_edges: int
    hole_rings: int
    v_minus_e_plus_f: int
    euler_chi: int
    genus: int
    exact_volume: str
    watertight: bool
    cert_ok: bool
    bbox: tuple[float, float, float, float, float, float]
    field: MockFieldInfo


@dataclass
class MockMeshData:
    positions: list[float]
    normals: list[float]
    face_ids: list[int]
    n_tris: int
    bbox: list[float]
    watertight: bool


@dataclass
class MockStepReport:
    ok: bool
    watertight: bool
    size_bytes: int
    ap214_valid: bool
    error: str = ""


def _make_unit_box_mesh(xmin: float, xmax: float, ymax: float = 10.0, zmax: float = 6.0) -> MockMeshData:
    # 12 triangles of an axis-aligned box [xmin, xmax] x [0, ymax] x [0, zmax]
    x0, x1 = xmin, xmax
    y0, y1 = 0.0, ymax
    z0, z1 = 0.0, zmax
    quads = [
        ((x0, y0, z1), (x1, y0, z1), (x1, y1, z1), (x0, y1, z1), (0.0, 0.0, 1.0), 0),
        ((x0, y0, z0), (x0, y1, z0), (x1, y1, z0), (x1, y0, z0), (0.0, 0.0, -1.0), 1),
        ((x0, y0, z0), (x1, y0, z0), (x1, y0, z1), (x0, y0, z1), (0.0, -1.0, 0.0), 2),
        ((x1, y1, z0), (x0, y1, z0), (x0, y1, z1), (x1, y1, z1), (0.0, 1.0, 0.0), 3),
        ((x1, y0, z0), (x1, y1, z0), (x1, y1, z1), (x1, y0, z1), (1.0, 0.0, 0.0), 4),
        ((x0, y1, z0), (x0, y0, z0), (x0, y0, z1), (x0, y1, z1), (-1.0, 0.0, 0.0), 5),
    ]
    positions: list[float] = []
    normals: list[float] = []
    face_ids: list[int] = []
    for a, b, c, d, n, fid in quads:
        for tri in ((a, b, c), (a, c, d)):
            for v in tri:
                positions.extend(v)
                normals.extend(n)
            face_ids.append(fid)
    return MockMeshData(
        positions=positions,
        normals=normals,
        face_ids=face_ids,
        n_tris=len(face_ids),
        bbox=[x0, y0, z0, x1, y1, z1],
        watertight=True,
    )


class MockSolid:
    def __init__(self, stats: MockTopologyStats, mesh: MockMeshData, step_tag: str) -> None:
        self._stats = stats
        self._mesh = mesh
        self._step_tag = step_tag
        self.closed = False

    def stats(self) -> MockTopologyStats:
        return self._stats

    def to_mesh(self, segs_per_quad: int = 16) -> MockMeshData:
        assert segs_per_quad >= 4
        return self._mesh

    def export_step_bytes(self) -> tuple[bytes, MockStepReport]:
        step_text = (
            "ISO-10303-21;\n"
            "HEADER;\n"
            f"FILE_DESCRIPTION(('LeanQbe Exact B-Rep {self._step_tag}'),'2;1');\n"
            "FILE_SCHEMA(('AUTOMOTIVE_DESIGN'));\n"
            "ENDSEC;\n"
            "DATA;\n"
            "#10=ADVANCED_BREP_SHAPE_REPRESENTATION('solid',(#20),#30);\n"
            "ENDSEC;\n"
            "END-ISO-10303-21;\n"
        ).encode("ascii")
        report = MockStepReport(
            ok=True,
            watertight=True,
            size_bytes=len(step_text),
            ap214_valid=True,
            error="",
        )
        return step_text, report

    def close(self) -> None:
        self.closed = True


class MockBackend:
    ParameterInvalidError = MockParameterInvalidError

    def __init__(self) -> None:
        self.build_calls = 0
        self.created_solids: list[MockSolid] = []

    def backend_info(self) -> dict[str, Any]:
        return {
            "flint_vr_active": True,
            "flint_solve_active": True,
            "nf_primitive_active": True,
            "lib_path": "<mock>",
        }

    def list_models(self) -> list[dict[str, Any]]:
        return [
            {
                "id": "bracket",
                "name": "Parametric Bracket",
                "category": "v0.1",
                "description": "Plate [0,40]x[0,20]x[0,6] with boss and parametric through-bore.",
                "param_name": "p",
                "param_label": "Hole Offset p",
                "param_unit": "mm",
                "param_default": 10.0,
                "param_default_exact": "10",
                "dom_lo": -5.0,
                "dom_hi": 25.0,
                "step": 0.5,
                "presets": [
                    {"label": "Default (10)", "value": 10.0, "exact": "10"},
                    {"label": "Bifurcation (0)", "value": 0.0, "exact": "0"},
                ],
                "field_badge": "Q",
                "lean_ref": "Query/Ref/Demos.lean:bracketParamProg",
            },
            {
                "id": "flange",
                "name": "Bolt Flange Q(sqrt(2)) & Q(sqrt(5))",
                "category": "v0.1",
                "description": "Circular flange with countersunk bolt circles in Q(sqrt(2)) & Q(sqrt(5)).",
                "param_name": "r",
                "param_label": "Bolt Radius r",
                "param_unit": "mm",
                "param_default": 20.0,
                "param_default_exact": "20",
                "dom_lo": 10.0,
                "dom_hi": 30.0,
                "step": 0.5,
                "presets": [{"label": "Nominal (20)", "value": 20.0, "exact": "20"}],
                "field_badge": "Q(sqrt(2)) & Q(sqrt(5))",
                "lean_ref": "Query/Ref/Demos.lean:flangeDemo",
            },
            {
                "id": "kissing_pipes",
                "name": "Kissing Pipes",
                "category": "v0.1",
                "description": "Externally tangent vertical pipes sharing exact theTouchLine.",
                "param_name": "h",
                "param_label": "Pipe Height h",
                "param_unit": "mm",
                "param_default": 20.0,
                "param_default_exact": "20",
                "dom_lo": 0.0,
                "dom_hi": 30.0,
                "step": 1.0,
                "presets": [{"label": "Nominal (20)", "value": 20.0, "exact": "20"}],
                "field_badge": "Q",
                "lean_ref": "Query/Ref/Demos.lean:kissingPipesDemo",
            },
            {
                "id": "tight_clearance",
                "name": "Tight Clearance (10^-8 mm)",
                "category": "v0.1",
                "description": "Two precision blocks separated by exact 1/100000000 mm without merging.",
                "param_name": "eps",
                "param_label": "Gap eps",
                "param_unit": "mm",
                "param_default": 1e-8,
                "param_default_exact": "1/100000000",
                "dom_lo": -1.0,
                "dom_hi": 5.0,
                "step": 0.1,
                "presets": [
                    {"label": "10^-8 mm", "value": 1e-8, "exact": "1/100000000"},
                    {"label": "Zero gap (0)", "value": 0.0, "exact": "0"},
                ],
                "field_badge": "Q",
                "lean_ref": "Query/Ref/Demos.lean:tightClearanceDemo",
            },
            {
                "id": "irrational_slot",
                "name": "Irrational #validRange Slot",
                "category": "v0.2",
                "description": "Irrational validity range (-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5)).",
                "param_name": "p",
                "param_label": "Slot Offset p",
                "param_unit": "mm",
                "param_default": 1.75,
                "param_default_exact": "7/4",
                "dom_lo": -3.0,
                "dom_hi": 3.0,
                "step": 0.05,
                "presets": [{"label": "7/4", "value": 1.75, "exact": "7/4"}],
                "field_badge": "Q(sqrt(2)) & Q(sqrt(5))",
                "lean_ref": "Query/Ref/Demos.lean:irrationalSlot",
            },
        ]

    def get_valid_range(self, model_id: str) -> dict[str, Any]:
        if model_id == "bracket":
            return {
                "model_id": "bracket",
                "domain": [-5.0, 25.0],
                "formatted": "(0, 20)",
                "flint_vr_used": True,
                "intervals": [
                    {
                        "lo": 0.0,
                        "hi": 20.0,
                        "lo_exact": "0",
                        "hi_exact": "20",
                        "lo_closed": False,
                        "hi_closed": False,
                        "text": "(0, 20)",
                    }
                ],
                "bifurcations": [
                    {
                        "value": 0.0,
                        "exact": "0",
                        "lo_bracket": "0",
                        "hi_bracket": "0",
                        "is_rational": True,
                        "is_quad": False,
                        "reason": "Hole center hits left plate edge x = 0",
                        "valid_at_point": False,
                    },
                    {
                        "value": 20.0,
                        "exact": "20",
                        "lo_bracket": "20",
                        "hi_bracket": "20",
                        "is_rational": True,
                        "is_quad": False,
                        "reason": "Hole center hits boss clearance wall x = 20",
                        "valid_at_point": False,
                    },
                ],
                "samples": [
                    {"value": 10.0, "exact": "10", "valid": True},
                    {"value": 0.0, "exact": "0", "valid": False},
                ],
            }
        if model_id == "irrational_slot":
            s2 = math.sqrt(2.0)
            s5 = math.sqrt(5.0)
            return {
                "model_id": "irrational_slot",
                "domain": [-3.0, 3.0],
                "formatted": "(-sqrt(5), -sqrt(2)) U (sqrt(2), sqrt(5))",
                "flint_vr_used": True,
                "intervals": [
                    {
                        "lo": -s5,
                        "hi": -s2,
                        "lo_exact": "-sqrt(5)",
                        "hi_exact": "-sqrt(2)",
                        "lo_closed": False,
                        "hi_closed": False,
                        "text": "(-sqrt(5), -sqrt(2))",
                    },
                    {
                        "lo": s2,
                        "hi": s5,
                        "lo_exact": "sqrt(2)",
                        "hi_exact": "sqrt(5)",
                        "lo_closed": False,
                        "hi_closed": False,
                        "text": "(sqrt(2), sqrt(5))",
                    },
                ],
                "bifurcations": [
                    {
                        "value": -s5,
                        "exact": "-sqrt(5)",
                        "lo_bracket": "-22361/10000",
                        "hi_bracket": "-22360/10000",
                        "is_rational": False,
                        "is_quad": True,
                        "reason": "p^2 = 5 outer boundary",
                        "valid_at_point": False,
                    },
                    {
                        "value": s2,
                        "exact": "sqrt(2)",
                        "lo_bracket": "14142/10000",
                        "hi_bracket": "14143/10000",
                        "is_rational": False,
                        "is_quad": True,
                        "reason": "p^2 = 2 inner boundary",
                        "valid_at_point": False,
                    },
                ],
                "samples": [
                    {"value": 1.75, "exact": "7/4", "valid": True},
                    {"value": -1.75, "exact": "-7/4", "valid": True},
                ],
            }
        if model_id in ("flange", "kissing_pipes", "tight_clearance"):
            return {
                "model_id": model_id,
                "domain": [0.0, 30.0],
                "formatted": "(0, 30)",
                "flint_vr_used": True,
                "intervals": [
                    {
                        "lo": 0.0,
                        "hi": 30.0,
                        "lo_exact": "0",
                        "hi_exact": "30",
                        "lo_closed": False,
                        "hi_closed": False,
                        "text": "(0, 30)",
                    }
                ],
                "bifurcations": [],
                "samples": [{"value": 10.0, "exact": "10", "valid": True}],
            }
        raise KeyError(model_id)

    def build_model(self, model_id: str, p: float | str | None = None) -> tuple[MockSolid, dict[str, Any]]:
        self.build_calls += 1
        if model_id not in ("bracket", "flange", "kissing_pipes", "tight_clearance", "irrational_slot"):
            raise KeyError(model_id)

        if model_id == "bracket":
            p_str = "10" if p is None else str(p)
            p_frac = Fraction(p_str)
            if p_frac == -99:
                raise MockParameterInvalidError("Unsafe <script>alert(2)</script> reason", p_exact=p_str)
            if not (0 < p_frac < 20):
                raise MockParameterInvalidError(
                    f"Parameter p={p_str} violates 0 < p < 20 (fail-closed)",
                    p_exact=p_str,
                )
            solid = MockSolid(
                MockTopologyStats(
                    vertices=24, edges=36, faces=14, sheets=1, half_edges=72, hole_rings=2,
                    v_minus_e_plus_f=2, euler_chi=0, genus=1,
                    exact_volume="4800", watertight=True, cert_ok=True,
                    bbox=(0.0, 0.0, 0.0, 40.0, 20.0, 12.0),
                    field=MockFieldInfo(kind="RAT", degree=1, label="Q"),
                ),
                _make_unit_box_mesh(0.0, 40.0, 20.0, 12.0),
                f"bracket_{p_str}",
            )
            self.created_solids.append(solid)
            return solid, {
                "model_id": "bracket",
                "p_float": float(p_frac),
                "p_exact": p_str,
                "valid": True,
                "reason": "",
                "field_badge": "Q",
                "field_degree": 1,
                "extra_invariants": {"hole_center": f"({p_str}, 10)"},
            }

        if model_id == "tight_clearance":
            p_str = "1/100000000" if p is None else str(p)
            p_frac = Fraction(p_str)
            if p_frac <= 0:
                raise MockParameterInvalidError("Gap must be strictly positive (eps > 0)", p_exact=p_str)
            solid = MockSolid(
                MockTopologyStats(
                    vertices=16, edges=24, faces=12, sheets=2, half_edges=48, hole_rings=0,
                    v_minus_e_plus_f=4, euler_chi=4, genus=0,
                    exact_volume="2000", watertight=True, cert_ok=True,
                    bbox=(0.0, 0.0, 0.0, 20.0 + float(p_frac), 10.0, 10.0),
                    field=MockFieldInfo(kind="RAT", degree=1, label="Q"),
                ),
                _make_unit_box_mesh(0.0, 20.0 + float(p_frac), 10.0, 10.0),
                f"tight_{p_str}",
            )
            self.created_solids.append(solid)
            return solid, {
                "model_id": "tight_clearance",
                "p_float": float(p_frac),
                "p_exact": p_str,
                "valid": True,
                "reason": "",
                "field_badge": "Q",
                "field_degree": 1,
                "extra_invariants": {"exact_gap": p_str, "disjoint_shells": 2},
            }

        p_str = "7/4" if (model_id == "irrational_slot" and p is None) else ("20" if p is None else str(p))
        p_frac = Fraction(p_str)
        if model_id == "irrational_slot":
            p2 = p_frac * p_frac
            if not (2 < p2 < 5):
                raise MockParameterInvalidError(
                    f"p^2 = {p2} outside (2, 5)", p_exact=p_str
                )
        solid = MockSolid(
            MockTopologyStats(
                vertices=16, edges=24, faces=10, sheets=1, half_edges=48, hole_rings=0,
                v_minus_e_plus_f=2, euler_chi=2, genus=0,
                exact_volume="1000", watertight=True, cert_ok=True,
                bbox=(-10.0, -10.0, 0.0, 10.0, 10.0, 10.0),
                field=MockFieldInfo(kind="BIQUAD", degree=4, label="Q(sqrt(2), sqrt(5))", quad_d=2, quad_d2=5),
            ),
            _make_unit_box_mesh(-10.0, 10.0, 10.0, 10.0),
            f"{model_id}_{p_str}",
        )
        self.created_solids.append(solid)
        return solid, {
            "model_id": model_id,
            "p_float": float(p_frac),
            "p_exact": p_str,
            "valid": True,
            "reason": "",
            "field_badge": "Q(sqrt(2)) & Q(sqrt(5))",
            "field_degree": 2,
            "extra_invariants": {},
        }


def _http_get(port: int, raw_target: str, method: str = "GET") -> tuple[int, dict[str, str], bytes]:
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
    try:
        conn.request(method, raw_target)
        resp = conn.getresponse()
        body = resp.read()
        headers = {k.lower(): v for k, v in resp.getheaders()}
        return resp.status, headers, body
    finally:
        conn.close()


class StudioMockSecurityAndApiTest(unittest.TestCase):
    """Tests security invariants, static allowlist, caching, and API contract."""

    def setUp(self) -> None:
        self.mock = MockBackend()
        self.srv = studio_server.create_server(
            host="127.0.0.1", port=0, backend=self.mock, quiet=True
        )
        self.thread = threading.Thread(
            target=self.srv.serve_forever,
            kwargs={"poll_interval": 0.05},
            daemon=True,
        )
        self.thread.start()

    def tearDown(self) -> None:
        self.srv.shutdown()
        self.srv.server_close()
        self.thread.join(timeout=2.0)
        self.assertFalse(self.thread.is_alive(), "Server thread leaked after shutdown")

    def test_rejects_non_loopback_hosts(self) -> None:
        for bad_host in ("0.0.0.0", "::", "192.168.1.42", "127.0.0.2", "example.com", ""):
            with self.assertRaises(ValueError, msg=f"Host {bad_host!r} should be rejected"):
                studio_server.create_server(host=bad_host, port=0, backend=self.mock, quiet=True)

        # localhost is accepted and canonicalized to 127.0.0.1
        srv2 = studio_server.create_server(host="localhost", port=0, backend=self.mock, quiet=True)
        try:
            self.assertEqual(srv2.bound_host, "127.0.0.1")
            self.assertGreater(srv2.bound_port, 0)
        finally:
            srv2.server_close()

    def test_bound_ip_is_strictly_loopback(self) -> None:
        self.assertEqual(self.srv.server_address[0], "127.0.0.1")
        self.assertGreater(self.srv.bound_port, 0)

    def test_static_allowlist_and_security_headers(self) -> None:
        expected = [
            ("/", "text/html"),
            ("/style.css", "text/css"),
            ("/renderer3d.js", "application/javascript"),
            ("/app.js", "application/javascript"),
        ]
        for path, ctype_prefix in expected:
            status, headers, body = _http_get(self.srv.bound_port, path)
            self.assertEqual(status, 200, f"GET {path} failed")
            self.assertTrue(headers.get("content-type", "").startswith(ctype_prefix))
            self.assertEqual(headers.get("x-content-type-options"), "nosniff")
            self.assertEqual(headers.get("x-frame-options"), "DENY")
            csp = headers.get("content-security-policy", "")
            self.assertIn("default-src 'self'", csp)
            self.assertGreater(len(body), 100)

        # Verify index.html has zero inline event handlers or inline style attributes
        _, _, html_bytes = _http_get(self.srv.bound_port, "/")
        html_text = html_bytes.decode("utf-8")
        self.assertNotIn("onclick=", html_text)
        self.assertNotIn("style=", html_text)

    def test_path_traversal_and_unlisted_files_blocked(self) -> None:
        probes = [
            "/../server.py",
            "/%2e%2e/server.py",
            "/..%2fREADME.md",
            "/server.py",
            "/test_studio.py",
            "/../README.md",
        ]
        for probe in probes:
            status, _, body = _http_get(self.srv.bound_port, probe)
            self.assertEqual(status, 404, f"Probe {probe} must return 404")
            self.assertNotIn(b"ThreadingHTTPServer", body)
            self.assertNotIn(b"def create_server", body)

    def test_xss_and_html_escaping(self) -> None:
        xss_probes = [
            "/api/mesh?model=<script>alert(1)</script>",
            "/api/mesh?model=" + quote("<script>alert(1)</script>"),
            "/api/mesh?model=bracket&p=<img/src=x>",
            "/api/mesh?model=bracket&p=" + quote("<img/src=x onerror=alert(1)>"),
            "/api/valid_range?model=<script>alert(1)</script>",
            "/api/export.step?model=<script>alert(1)</script>",
            "/<script>alert(1)</script>",
            "/api/mesh?model=bracket&p=-99",  # triggers backend reason containing <script>
        ]
        for probe in xss_probes:
            status, headers, body = _http_get(self.srv.bound_port, probe)
            self.assertNotIn(b"<script>", body.lower(), f"Raw <script> leaked on {probe}")
            self.assertNotIn(b"<img", body.lower(), f"Raw <img leaked on {probe}")
            self.assertEqual(headers.get("x-content-type-options"), "nosniff")
            if probe.startswith("/api/"):
                self.assertEqual(headers.get("cache-control"), "no-store")
                parsed = json.loads(body.decode("utf-8"))
                self.assertIsInstance(parsed, dict)
            else:
                self.assertEqual(status, 404)

    def test_method_not_allowed_and_unhandled_method_security_headers(self) -> None:
        self.assertEqual(studio_server.StudioRequestHandler.timeout, 30.0)

        status, headers, body = _http_get(self.srv.bound_port, "/api/models", method="POST")
        self.assertEqual(status, 405)
        self.assertEqual(headers.get("allow"), "GET")
        self.assertEqual(headers.get("connection"), "close")
        self.assertEqual(headers.get("x-content-type-options"), "nosniff")
        self.assertEqual(headers.get("x-frame-options"), "DENY")
        self.assertIn("error", json.loads(body.decode("utf-8")))

        # Unhandled HTTP method -> 501 via overridden send_error() MUST emit security headers
        st_501, hdr_501, body_501 = _http_get(self.srv.bound_port, "/api/models", method="OPTIONS")
        self.assertEqual(st_501, 501)
        self.assertEqual(hdr_501.get("connection"), "close")
        self.assertEqual(hdr_501.get("x-content-type-options"), "nosniff")
        self.assertEqual(hdr_501.get("x-frame-options"), "DENY")
        self.assertIn("default-src 'self'", hdr_501.get("content-security-policy", ""))
        self.assertIn(b"501", body_501)

        # Verify app.js formats nested extra_invariants cleanly without [object Object]
        app_js = (STUDIO_DIR / "app.js").read_text(encoding="utf-8")
        self.assertIn("function formatExtraValue(", app_js)
        self.assertIn("formatExtraValue(extra[k])", app_js)

    def test_api_health_models_and_valid_range(self) -> None:
        status, headers, body = _http_get(self.srv.bound_port, "/api/health")
        self.assertEqual(status, 200)
        self.assertEqual(headers.get("cache-control"), "no-store")
        health = json.loads(body.decode("utf-8"))
        self.assertEqual(health["status"], "ok")
        self.assertEqual(health["host"], "127.0.0.1")
        self.assertEqual(health["port"], self.srv.bound_port)
        self.assertTrue(health["backend"]["flint_vr_active"])

        status, _, body = _http_get(self.srv.bound_port, "/api/models")
        self.assertEqual(status, 200)
        models_resp = json.loads(body.decode("utf-8"))
        model_ids = {m["id"] for m in models_resp["models"]}
        self.assertTrue(
            {"bracket", "flange", "kissing_pipes", "tight_clearance", "irrational_slot"}.issubset(
                model_ids
            )
        )

        status, _, body = _http_get(self.srv.bound_port, "/api/valid_range?model=irrational_slot")
        self.assertEqual(status, 200)
        vr = json.loads(body.decode("utf-8"))
        self.assertEqual(vr["model_id"], "irrational_slot")
        self.assertEqual(len(vr["intervals"]), 2)
        self.assertIn("sqrt(2)", vr["formatted"])

    def test_api_mesh_valid_invalid_rational_and_cache(self) -> None:
        # Valid bracket default
        status, _, body = _http_get(self.srv.bound_port, "/api/mesh?model=bracket&p=10&segs=16")
        self.assertEqual(status, 200)
        data = json.loads(body.decode("utf-8"))
        self.assertTrue(data["valid"])
        self.assertEqual(data["p_exact"], "10")
        self.assertGreater(data["mesh"]["n_tris"], 0)
        self.assertEqual(len(data["mesh"]["positions"]), 9 * data["mesh"]["n_tris"])
        self.assertEqual(len(data["mesh"]["normals"]), 9 * data["mesh"]["n_tris"])
        self.assertEqual(len(data["mesh"]["face_ids"]), data["mesh"]["n_tris"])
        self.assertTrue(data["invariants"]["watertight"])
        self.assertTrue(data["invariants"]["cert_ok"])

        # LRU cache hit should not invoke build_model a second time
        calls_before = self.mock.build_calls
        status2, _, body2 = _http_get(self.srv.bound_port, "/api/mesh?model=bracket&p=10&segs=16")
        self.assertEqual(status2, 200)
        self.assertEqual(self.mock.build_calls, calls_before)
        self.assertEqual(json.loads(body2.decode("utf-8"))["p_exact"], "10")

        # Exact rational 1/100000000 preserved cleanly without float rounding
        status, _, body = _http_get(
            self.srv.bound_port, "/api/mesh?model=tight_clearance&p=1/100000000"
        )
        self.assertEqual(status, 200)
        tc = json.loads(body.decode("utf-8"))
        self.assertTrue(tc["valid"])
        self.assertEqual(tc["p_exact"], "1/100000000")
        self.assertEqual(tc["invariants"]["sheets"], 2)

        # Fail-closed bifurcation parameter returns HTTP 200 with valid=False
        status, _, body = _http_get(self.srv.bound_port, "/api/mesh?model=bracket&p=0")
        self.assertEqual(status, 200)
        inv = json.loads(body.decode("utf-8"))
        self.assertFalse(inv["valid"])
        self.assertIn("0 < p < 20", inv["error"])

        # Verify every created solid had solid.close() invoked
        self.assertTrue(all(s.closed for s in self.mock.created_solids))

    def test_api_export_step_valid_and_invalid(self) -> None:
        status, headers, body = _http_get(
            self.srv.bound_port, "/api/export.step?model=tight_clearance&p=1/100000000"
        )
        self.assertEqual(status, 200)
        self.assertEqual(headers.get("content-type"), "application/step")
        self.assertEqual(headers.get("x-watertight-verified"), "true")
        cd = headers.get("content-disposition", "")
        self.assertIn("attachment;", cd)
        self.assertIn(".step", cd)
        self.assertIn(b"ISO-10303-21;", body)
        self.assertIn(b"ADVANCED_BREP_SHAPE_REPRESENTATION", body)
        self.assertIn(b"END-ISO-10303-21;", body)

        # Invalid parameter fails closed with HTTP 422 JSON
        status, _, body = _http_get(self.srv.bound_port, "/api/export.step?model=bracket&p=20")
        self.assertEqual(status, 422)
        err = json.loads(body.decode("utf-8"))
        self.assertFalse(err["ok"])

        # Unknown model fails closed with HTTP 422 JSON
        status, _, body = _http_get(self.srv.bound_port, "/api/export.step?model=no_such_model")
        self.assertEqual(status, 422)

    def test_pybrep_query_dataclass_schema_compatibility(self) -> None:
        """Verify server handles pybrep_query's n_tverts/exact_vol/watertight_ok/fail_reason."""

        @dataclass(frozen=True)
        class NativeFieldInfo:
            kind: int
            name: str
            degree: int
            quad_d: int
            quad_d2: int

        @dataclass(frozen=True)
        class NativeStats:
            n_faces: int
            n_sheets: int
            n_gverts: int
            n_gcurves: int
            n_tverts: int
            n_tedges: int
            n_hes: int
            n_hole_rings: int
            euler_chi: int
            genus: int
            field: NativeFieldInfo
            exact_vol: float
            bbox: tuple[float, float, float, float, float, float]

        @dataclass(frozen=True)
        class NativeMesh:
            positions: list[float]
            normals: list[float]
            face_ids: list[int]
            n_tris: int
            watertight_ok: bool

        @dataclass(frozen=True)
        class NativeStepReport:
            ok: bool
            n_naked_edges: int
            n_broken_loops: int
            n_collapsed_verts: int
            fail_reason: str

        stats = NativeStats(
            n_faces=14, n_sheets=1, n_gverts=24, n_gcurves=36,
            n_tverts=24, n_tedges=36, n_hes=72, n_hole_rings=2,
            euler_chi=0, genus=1,
            field=NativeFieldInfo(kind=5, name="Q(sqrt(2), sqrt(5))", degree=4, quad_d=2, quad_d2=5),
            exact_vol=4800.0,
            bbox=(0.0, 0.0, 0.0, 40.0, 20.0, 12.0),
        )
        mesh = NativeMesh(
            positions=[0.0] * 9, normals=[0.0, 0.0, 1.0] * 3,
            face_ids=[0], n_tris=1, watertight_ok=True,
        )
        inv = studio_server._format_invariants(stats, mesh, {"extra_invariants": {"ok": True}})
        self.assertEqual(inv["vertices"], 24)
        self.assertEqual(inv["edges"], 36)
        self.assertEqual(inv["faces"], 14)
        self.assertEqual(inv["sheets"], 1)
        self.assertEqual(inv["v_minus_e_plus_f"], 2)
        self.assertEqual(inv["exact_volume"], "4800")
        self.assertTrue(inv["watertight"])
        self.assertTrue(inv["cert_ok"])
        self.assertEqual(inv["field_kind"], "BIQUAD")
        self.assertEqual(inv["field_label"], "Q(sqrt(2), sqrt(5))")
        self.assertEqual(inv["field_degree"], 4)

        m_out = studio_server._format_mesh(mesh, stats)
        self.assertEqual(m_out["bbox"], [0.0, 0.0, 0.0, 40.0, 20.0, 12.0])

        rep = NativeStepReport(
            ok=True, n_naked_edges=0, n_broken_loops=0, n_collapsed_verts=0, fail_reason=""
        )
        self.assertEqual(studio_server._first_present(rep, ("error", "fail_reason"), ""), "")


REAL_BACKEND_AVAILABLE = (PYTHON_DIR / "demos.py").is_file() and (
    PYTHON_DIR / "pybrep_query.py"
).is_file()


@unittest.skipUnless(
    REAL_BACKEND_AVAILABLE,
    "../python/demos.py not yet present (skipping real C11 backend e2e test)",
)
class StudioRealBackendEndToEndTest(unittest.TestCase):
    """Full end-to-end tests against the real ../python/{pybrep_query,demos} C11 kernel."""

    def setUp(self) -> None:
        self.srv = studio_server.create_server(
            host="127.0.0.1", port=0, backend=None, quiet=True
        )
        self.thread = threading.Thread(
            target=self.srv.serve_forever,
            kwargs={"poll_interval": 0.05},
            daemon=True,
        )
        self.thread.start()

    def tearDown(self) -> None:
        self.srv.shutdown()
        self.srv.server_close()
        self.thread.join(timeout=2.0)
        self.assertFalse(self.thread.is_alive())

    def test_all_real_models_valid_range_mesh_and_step(self) -> None:
        status, _, body = _http_get(self.srv.bound_port, "/api/models")
        self.assertEqual(status, 200)
        models_data = json.loads(body.decode("utf-8"))
        models = models_data["models"]
        self.assertGreaterEqual(len(models), 4)

        for model in models:
            mid = model["id"]
            with self.subTest(model=mid):
                # 1. Valid range
                st_vr, _, b_vr = _http_get(
                    self.srv.bound_port, f"/api/valid_range?model={quote(mid)}"
                )
                self.assertEqual(st_vr, 200)
                vr = json.loads(b_vr.decode("utf-8"))
                self.assertEqual(vr["model_id"], mid)
                self.assertIn("intervals", vr)

                # 2. Default mesh + certified invariants
                st_m, _, b_m = _http_get(
                    self.srv.bound_port, f"/api/mesh?model={quote(mid)}&segs=12"
                )
                self.assertEqual(st_m, 200)
                m_resp = json.loads(b_m.decode("utf-8"))
                self.assertTrue(m_resp["valid"], f"Default build failed for {mid}: {m_resp}")
                mesh = m_resp["mesh"]
                inv = m_resp["invariants"]
                self.assertGreater(mesh["n_tris"], 0)
                self.assertEqual(len(mesh["positions"]), 9 * mesh["n_tris"])
                self.assertEqual(len(mesh["normals"]), 9 * mesh["n_tris"])
                self.assertEqual(len(mesh["face_ids"]), mesh["n_tris"])
                self.assertTrue(inv["watertight"], f"{mid} not watertight")
                self.assertTrue(inv["cert_ok"], f"{mid} failed brep_cert_check")

                # 3. Watertight STEP AP214 export
                st_s, h_s, b_s = _http_get(
                    self.srv.bound_port, f"/api/export.step?model={quote(mid)}"
                )
                self.assertEqual(st_s, 200)
                self.assertIn("attachment;", h_s.get("content-disposition", ""))
                self.assertIn(b"ISO-10303-21;", b_s)
                self.assertIn(b"ADVANCED_BREP_SHAPE_REPRESENTATION", b_s)
                self.assertIn(b"END-ISO-10303-21;", b_s)

                # 4. Fail-closed check on rational invalid bifurcation (if any)
                for bif in vr.get("bifurcations", []):
                    if not bif.get("valid_at_point", True) and bif.get("is_rational", False):
                        p_bad = str(bif.get("exact", bif.get("value")))
                        st_bad, _, b_bad = _http_get(
                            self.srv.bound_port,
                            f"/api/mesh?model={quote(mid)}&p={quote(p_bad)}",
                        )
                        self.assertEqual(st_bad, 200)
                        bad_resp = json.loads(b_bad.decode("utf-8"))
                        self.assertFalse(
                            bad_resp["valid"],
                            f"Expected fail-closed rejection on {mid} at bifurcation p={p_bad}",
                        )
                        st_step_bad, _, _ = _http_get(
                            self.srv.bound_port,
                            f"/api/export.step?model={quote(mid)}&p={quote(p_bad)}",
                        )
                        self.assertEqual(st_step_bad, 422)
                        break


def main() -> int:
    mode = (
        "REAL (../python/demos.py detected)"
        if REAL_BACKEND_AVAILABLE
        else "MOCK ONLY (../python/demos.py not yet present)"
    )
    print(f"[studio-test] Backend mode: {mode}", flush=True)
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
