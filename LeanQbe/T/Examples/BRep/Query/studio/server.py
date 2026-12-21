#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Localhost Browser CAD Studio HTTP server for LeanQbe B-Rep Query.

Serves a self-contained WebGL/Canvas3D engineering studio bound strictly to
127.0.0.1, backed by the exact B-Rep Query Python/C11 kernel under ../python/.

Usage:
  python3 -B server.py [--port 8765] [--host 127.0.0.1]
"""

from __future__ import annotations

import argparse
from collections import OrderedDict
from fractions import Fraction
import html
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
import os
from pathlib import Path
import re
import signal
import sys
import threading
import time
from typing import Any
from urllib.parse import parse_qs, unquote, urlsplit

STUDIO_DIR = Path(__file__).resolve().parent
PYTHON_DIR = STUDIO_DIR.parent / "python"
if str(STUDIO_DIR) not in sys.path:
    sys.path.insert(0, str(STUDIO_DIR))

import drag_kkt_api as studio_drag_kkt  # noqa: E402
import sketcher_editor as studio_authoring  # noqa: E402

ALLOWED_LOOPBACK_HOSTS = frozenset({"127.0.0.1", "localhost"})
MODEL_ID_RE = re.compile(r"^[A-Za-z0-9_-]{1,64}$")
SAFE_FILENAME_RE = re.compile(r"[^A-Za-z0-9._-]+")
RATIONAL_RE = re.compile(r"^[+-]?\d+/[+-]?\d+$")
DECIMAL_RE = re.compile(r"^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?$")

DEFAULT_SEGS = 16
MIN_SEGS = 4
MAX_SEGS = 64
MAX_PARAM_LEN = 64
MAX_MESH_CACHE = 256
MAX_STEP_CACHE = 64

STATIC_ALLOWLIST: dict[str, tuple[str, str]] = {
    "/": ("index.html", "text/html; charset=utf-8"),
    "/index.html": ("index.html", "text/html; charset=utf-8"),
    "/style.css": ("style.css", "text/css; charset=utf-8"),
    "/renderer3d.js": ("renderer3d.js", "application/javascript; charset=utf-8"),
    "/sketch2d.js": ("sketch2d.js", "application/javascript; charset=utf-8"),
    "/app.js": ("app.js", "application/javascript; charset=utf-8"),
    "/studio_v03.js": ("studio_v03.js", "application/javascript; charset=utf-8"),
}

CSP_HEADER = (
    "default-src 'self'; "
    "script-src 'self'; "
    "style-src 'self'; "
    "img-src 'self' data:; "
    "connect-src 'self'; "
    "object-src 'none'; "
    "base-uri 'self'; "
    "frame-ancestors 'none'; "
    "form-action 'self'"
)


def validate_loopback_host(host: str) -> str:
    """Strictly require loopback binding and return canonical '127.0.0.1'."""
    if not isinstance(host, str):
        raise ValueError("Host must be a string; studio binds strictly to 127.0.0.1")
    normalized = host.strip().lower()
    if normalized not in ALLOWED_LOOPBACK_HOSTS:
        raise ValueError(
            f"Refusing non-loopback host {host!r}; studio binds strictly to 127.0.0.1"
        )
    return "127.0.0.1"


def validate_port(port: int) -> int:
    """Validate TCP port (0 allows ephemeral OS-assigned port)."""
    if isinstance(port, bool) or not isinstance(port, int) or not (0 <= port <= 65535):
        raise ValueError(f"Invalid port {port!r}; expected integer in 0..65535")
    return port


def _safe_json_bytes(payload: Any) -> bytes:
    """Serialize JSON safely so raw bytes never contain unescaped HTML chars."""
    text = json.dumps(payload, ensure_ascii=True, separators=(",", ":"))
    text = text.replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")
    return text.encode("utf-8")


def _sanitize_filename_token(token: str, fallback: str = "val") -> str:
    cleaned = SAFE_FILENAME_RE.sub("_", str(token)).strip("._-")
    if not cleaned:
        return fallback
    return cleaned[:48]


def _parse_param_value(raw: str | None) -> tuple[str | float | None, str]:
    """Validate and normalize query parameter `p`.

    Returns `(value_for_backend, cache_key_str)`.
    Raises `ValueError` with a safe, non-reflecting message on invalid syntax.
    """
    if raw is None:
        return None, "__default__"
    text = raw.strip()
    if not text:
        return None, "__default__"
    if len(text) > MAX_PARAM_LEN:
        raise ValueError("Parameter value exceeds maximum length")

    if RATIONAL_RE.match(text):
        try:
            frac = Fraction(text)
        except ZeroDivisionError as exc:
            raise ValueError("Parameter denominator must be non-zero") from exc
        except ValueError as exc:
            raise ValueError("Invalid rational parameter syntax") from exc
        exact_str = (
            str(frac.numerator)
            if frac.denominator == 1
            else f"{frac.numerator}/{frac.denominator}"
        )
        return exact_str, exact_str

    if DECIMAL_RE.match(text):
        try:
            fval = float(text)
        except ValueError as exc:
            raise ValueError("Invalid numeric parameter syntax") from exc
        if not math.isfinite(fval):
            raise ValueError("Parameter value must be finite")
        try:
            frac = Fraction(text)
            if abs(frac.numerator) < 10**15 and frac.denominator < 10**15:
                exact_str = (
                    str(frac.numerator)
                    if frac.denominator == 1
                    else f"{frac.numerator}/{frac.denominator}"
                )
                return exact_str, exact_str
        except (ValueError, ZeroDivisionError):
            pass
        key = f"f:{fval:.12g}"
        return fval, key

    raise ValueError(
        "Invalid parameter syntax: expected exact rational (a/b) or finite decimal"
    )


def _parse_segs(raw: str | None) -> int:
    if raw is None or not raw.strip():
        return DEFAULT_SEGS
    text = raw.strip()
    if not re.match(r"^\d{1,3}$", text):
        raise ValueError(f"Invalid segs parameter; expected integer in {MIN_SEGS}..{MAX_SEGS}")
    val = int(text)
    return max(MIN_SEGS, min(MAX_SEGS, val))


def _attr_or_key(obj: Any, name: str, default: Any = None) -> Any:
    if obj is None:
        return default
    if isinstance(obj, dict):
        return obj.get(name, default)
    return getattr(obj, name, default)


def _to_json_scalar(val: Any) -> Any:
    if isinstance(val, Fraction):
        return str(val.numerator) if val.denominator == 1 else f"{val.numerator}/{val.denominator}"
    if isinstance(val, (bool, int, str)) or val is None:
        return val
    if isinstance(val, float):
        return val if math.isfinite(val) else str(val)
    if isinstance(val, (list, tuple)):
        return [_to_json_scalar(v) for v in val]
    if isinstance(val, dict):
        return {str(k): _to_json_scalar(v) for k, v in val.items()}
    return str(val)


FIELD_KIND_NAMES: dict[int, str] = {
    0: "RAT",
    1: "QUAD_SQRT2",
    2: "QUAD_SQRT3",
    3: "BIQUAD_2_3",
    4: "QUAD_D",
    5: "BIQUAD",
    6: "NF_PRIMITIVE",
}


def _first_present(obj: Any, names: tuple[str, ...], default: Any = None) -> Any:
    for name in names:
        val = _attr_or_key(obj, name, None)
        if val is not None:
            return val
    return default


def _format_volume_display(val: Any) -> Any:
    if isinstance(val, float) and math.isfinite(val):
        formatted = f"{val:.6f}".rstrip("0").rstrip(".")
        return formatted or "0"
    return _to_json_scalar(val)


def _normalize_backend_info(raw_info: Any) -> dict[str, Any]:
    info = _to_json_scalar(dict(raw_info) if isinstance(raw_info, dict) else {})
    if "lib_path" not in info and "so_path" in info:
        info["lib_path"] = info["so_path"]
    info.setdefault("brep_core", True)
    info.setdefault("flint_vr_active", False)
    info.setdefault("flint_solve_active", False)
    info.setdefault("nf_primitive_active", False)
    if "max_field_deg" not in info or info["max_field_deg"] is None:
        info["max_field_deg"] = (
            16 if (info.get("nf_primitive_active") or info.get("flint_solve_active")) else 4
        )
    else:
        info["max_field_deg"] = int(info["max_field_deg"])
    return info


def _is_generic_field_label(label: str) -> bool:
    clean = label.strip().lower()
    return not clean or clean.startswith("q(theta)") or clean.startswith("field(")


def _format_invariants(
    stats: Any,
    mesh: Any,
    meta: dict[str, Any],
    *,
    fallback_minpoly: str = "",
    fallback_category: str = "",
) -> dict[str, Any]:
    field = _attr_or_key(stats, "field", None)
    raw_field_label = str(_first_present(field, ("label", "name"), "") or "")
    meta_badge = str(meta.get("field_badge") or "")
    field_label = raw_field_label or meta_badge or "Q"
    if meta_badge and (not raw_field_label or _is_generic_field_label(raw_field_label) or meta_badge != "Q"):
        field_badge = meta_badge
    else:
        field_badge = field_label or "Q"

    field_degree = meta.get("field_degree")
    if field_degree is None:
        field_degree = _attr_or_key(field, "degree", 1)
    raw_kind = _attr_or_key(field, "kind", "")
    if isinstance(raw_kind, int):
        field_kind = FIELD_KIND_NAMES.get(raw_kind, f"KIND_{raw_kind}")
    else:
        field_kind = str(raw_kind)
    quad_d = _attr_or_key(field, "quad_d", None)
    quad_d2 = _attr_or_key(field, "quad_d2", None)
    extra_invariants = meta.get("extra_invariants") or {}

    category = str(meta.get("category") or fallback_category or "v0.1")
    minpoly = str(
        meta.get("minpoly")
        or _first_present(stats, ("minpoly", "minpoly_str"), "")
        or _first_present(field, ("minpoly", "minpoly_str"), "")
        or fallback_minpoly
        or ""
    )
    raw_rur = meta.get("rur_certified")
    if raw_rur is None:
        raw_rur = _attr_or_key(stats, "rur_certified", None)
    rur_certified = bool(raw_rur) if raw_rur is not None else None

    raw_d5 = meta.get("d5_splitting")
    if raw_d5 is None:
        raw_d5 = _attr_or_key(stats, "d5_splitting", None)
    if raw_d5 is not None:
        d5_splitting: bool | None = bool(raw_d5)
    elif field_kind == "NF_PRIMITIVE":
        d5_splitting = True
    else:
        d5_splitting = None

    vertices = int(_first_present(stats, ("vertices", "n_tverts", "n_gverts"), 0))
    edges = int(_first_present(stats, ("edges", "n_tedges", "n_gcurves"), 0))
    faces = int(_first_present(stats, ("faces", "n_faces"), 0))
    sheets = int(_first_present(stats, ("sheets", "n_sheets"), 0))
    half_edges = int(_first_present(stats, ("half_edges", "n_hes"), 0))
    hole_rings = int(_first_present(stats, ("hole_rings", "n_hole_rings"), 0))

    raw_vef = _attr_or_key(stats, "v_minus_e_plus_f", None)
    v_minus_e_plus_f = int(raw_vef) if raw_vef is not None else (vertices - edges + faces)
    euler_chi = int(_first_present(stats, ("euler_chi",), v_minus_e_plus_f))
    genus = int(_first_present(stats, ("genus",), 0))

    raw_vol = _first_present(stats, ("exact_volume", "exact_vol"), "")
    raw_wt = _attr_or_key(stats, "watertight", None)
    if raw_wt is None:
        raw_wt = _first_present(mesh, ("watertight", "watertight_ok"), False)
    watertight = bool(raw_wt)

    raw_cert = _attr_or_key(stats, "cert_ok", None)
    if raw_cert is None:
        raw_cert = meta.get("cert_ok")
    cert_ok = bool(raw_cert) if raw_cert is not None else watertight

    return {
        "category": category,
        "vertices": vertices,
        "edges": edges,
        "faces": faces,
        "sheets": sheets,
        "half_edges": half_edges,
        "hole_rings": hole_rings,
        "v_minus_e_plus_f": v_minus_e_plus_f,
        "euler_chi": euler_chi,
        "genus": genus,
        "exact_volume": _format_volume_display(raw_vol),
        "watertight": watertight,
        "cert_ok": cert_ok,
        "field_badge": str(field_badge),
        "field_degree": int(field_degree),
        "field_kind": field_kind,
        "field_label": str(field_label),
        "quad_d": _to_json_scalar(quad_d),
        "quad_d2": _to_json_scalar(quad_d2),
        "minpoly": minpoly,
        "rur_certified": rur_certified,
        "d5_splitting": d5_splitting,
        "extra_invariants": _to_json_scalar(extra_invariants),
    }


def _format_mesh(mesh: Any, stats: Any) -> dict[str, Any]:
    positions = [float(x) for x in (_attr_or_key(mesh, "positions", []) or [])]
    normals = [float(x) for x in (_attr_or_key(mesh, "normals", []) or [])]
    face_ids = [int(x) for x in (_attr_or_key(mesh, "face_ids", []) or [])]
    n_tris = int(_attr_or_key(mesh, "n_tris", len(face_ids)))
    raw_bbox = _attr_or_key(mesh, "bbox", None) or _attr_or_key(stats, "bbox", None)
    if raw_bbox is not None and len(raw_bbox) == 6:
        bbox = [float(v) for v in raw_bbox]
    else:
        bbox = [0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
    return {
        "positions": positions,
        "normals": normals,
        "face_ids": face_ids,
        "n_tris": n_tris,
        "bbox": bbox,
    }


class RealStudioBackend:
    """Adapter loading ../python/{pybrep_query,demos} (or strict `libpybrep_strict.so`)."""

    def __init__(
        self,
        python_dir: Path | None = None,
        *,
        strict_verified_only: bool | None = None,
    ) -> None:
        target_dir = (python_dir or PYTHON_DIR).resolve()
        target_str = str(target_dir)
        if target_str not in sys.path:
            sys.path.insert(0, target_str)
        import _strict_backend as sb_mod  # type: ignore[import-not-found]
        import pybrep_query as pq_mod  # type: ignore[import-not-found]

        if strict_verified_only is None:
            strict_verified_only = pq_mod.is_strict_verified_only()
        self.strict_verified_only = bool(strict_verified_only)
        self._sb = sb_mod
        self._pq = pq_mod
        self.ParameterInvalidError = pq_mod.ParameterInvalidError
        self.BooleanError = getattr(pq_mod, "BooleanError", None)
        self.StrictUnsupportedError = getattr(pq_mod, "StrictUnsupportedError", NotImplementedError)

        if self.strict_verified_only:
            self._demos = None
            self._vm2d = None
        else:
            import demos as demos_mod  # type: ignore[import-not-found]
            try:
                import validmap2d as vm2d_mod  # type: ignore[import-not-found]
            except Exception:
                vm2d_mod = None
            self._demos = demos_mod
            self._vm2d = vm2d_mod

    def backend_info(self) -> dict[str, Any]:
        if self.strict_verified_only:
            info = _normalize_backend_info(self._sb.strict_backend_info())
            info["strict_verified_only"] = True
            info["validmap2d_cert_x64_active"] = False
            info["validmap2d_models"] = []
            return info
        info = _normalize_backend_info(self._pq.backend_info())
        info.setdefault("strict_verified_only", False)
        if self._vm2d is not None:
            try:
                cert_stats = self._vm2d.get_verified_cert_lib().call_stats()
                info["validmap2d_cert_x64_active"] = True
                info["validmap2d_cert_text_bytes"] = int(cert_stats["text_bytes"])
                info["validmap2d_cert_theorem"] = str(cert_stats["theorem"])
                info["validmap2d_models"] = [m["id"] for m in self._vm2d.list_models_2d()]
                info["validmap2d_live_calls"] = cert_stats
            except Exception:
                info["validmap2d_cert_x64_active"] = False
                info["validmap2d_models"] = []
        else:
            info["validmap2d_cert_x64_active"] = False
            info["validmap2d_models"] = []
        return info

    def list_models_2d(self) -> list[dict[str, Any]]:
        if self.strict_verified_only or self._vm2d is None:
            return []
        return list(self._vm2d.list_models_2d())

    def get_valid_map_2d(self, model_id: str) -> dict[str, Any]:
        if self.strict_verified_only:
            raise self.StrictUnsupportedError("validMap2D legacy C11 path disabled in strict mode")
        if self._vm2d is None:
            raise KeyError(model_id)
        return dict(self._vm2d.produce_valid_map_2d(model_id, run_tamper_tests=True))

    def build_model_2d(
        self,
        model_id: str,
        u: float | str | None = None,
        v: float | str | None = None,
    ) -> tuple[Any, dict[str, Any]]:
        if self.strict_verified_only:
            raise self.StrictUnsupportedError("validMap2D legacy C11 path disabled in strict mode")
        if self._vm2d is None:
            raise KeyError(model_id)
        return self._vm2d.build_model_2d(model_id, u, v)

    def shell_minpoly_str(self, solid: Any) -> str:
        if self.strict_verified_only:
            return "z"
        fn = getattr(self._pq, "shell_minpoly_str", None)
        if callable(fn):
            try:
                val = fn(solid)
                return str(val) if val else ""
            except Exception:
                return ""
        method = getattr(solid, "minpoly_str", None)
        if callable(method):
            try:
                val = method()
                return str(val) if val else ""
            except Exception:
                return ""
        return ""

    def list_models(self) -> list[dict[str, Any]]:
        if self.strict_verified_only:
            return list(self._sb.list_strict_models())
        return list(self._demos.list_models())

    def get_valid_range(self, model_id: str) -> dict[str, Any]:
        if self.strict_verified_only:
            return dict(self._sb.get_strict_valid_range(model_id))
        return dict(self._demos.get_valid_range(model_id))

    def build_model(self, model_id: str, p: float | str | None = None) -> tuple[Any, dict[str, Any]]:
        if self.strict_verified_only:
            prev = os.environ.get("BREP_STRICT_VERIFIED_ONLY")
            os.environ["BREP_STRICT_VERIFIED_ONLY"] = "1"
            try:
                try:
                    return self._sb.build_strict_model_solid(model_id, p, self._pq.Solid)
                except ValueError as exc:
                    raise self.ParameterInvalidError(str(exc), str(p or "")) from exc
            finally:
                if prev is None:
                    os.environ.pop("BREP_STRICT_VERIFIED_ONLY", None)
                else:
                    os.environ["BREP_STRICT_VERIFIED_ONLY"] = prev
        return self._demos.build_model(model_id, p)


class BoundedLRU:
    """Thread-safe bounded LRU cache."""

    def __init__(self, max_size: int) -> None:
        self._max_size = max(1, int(max_size))
        self._data: OrderedDict[Any, Any] = OrderedDict()
        self._lock = threading.Lock()

    def get(self, key: Any) -> tuple[bool, Any]:
        with self._lock:
            if key not in self._data:
                return False, None
            self._data.move_to_end(key)
            return True, self._data[key]

    def put(self, key: Any, value: Any) -> None:
        with self._lock:
            self._data[key] = value
            self._data.move_to_end(key)
            while len(self._data) > self._max_size:
                self._data.popitem(last=False)


class StudioServer(ThreadingHTTPServer):
    """Loopback-only threaded HTTP server with bounded caches and backend lock."""

    allow_reuse_address = True
    daemon_threads = True

    def __init__(
        self,
        server_address: tuple[str, int],
        handler_cls: type[BaseHTTPRequestHandler],
        *,
        backend: Any,
        static_dir: Path = STUDIO_DIR,
        quiet: bool = False,
    ) -> None:
        canonical_host = validate_loopback_host(server_address[0])
        valid_port = validate_port(server_address[1])
        self.backend = backend
        self.static_dir = static_dir.resolve()
        self.quiet = quiet
        self.backend_lock = threading.Lock()
        self.mesh_cache = BoundedLRU(MAX_MESH_CACHE)
        self.step_cache = BoundedLRU(MAX_STEP_CACHE)
        self.vr_cache = BoundedLRU(64)
        self.vm2d_cache = BoundedLRU(32)
        self._known_model_ids: frozenset[str] | None = None
        self._known_model_2d_ids: frozenset[str] | None = None
        self._model_categories: dict[str, str] = {}
        super().__init__((canonical_host, valid_port), handler_cls)

    @property
    def bound_host(self) -> str:
        return str(self.server_address[0])

    @property
    def bound_port(self) -> int:
        return int(self.server_address[1])

    @property
    def url(self) -> str:
        return f"http://{self.bound_host}:{self.bound_port}/"

    def known_model_ids(self) -> frozenset[str]:
        if self._known_model_ids is None:
            with self.backend_lock:
                if self._known_model_ids is None:
                    models = self.backend.list_models()
                    self._model_categories = {
                        str(m["id"]): str(m.get("category", "v0.1"))
                        for m in models
                        if isinstance(m, dict) and "id" in m
                    }
                    self._known_model_ids = frozenset(
                        str(m["id"]) for m in models if isinstance(m, dict) and "id" in m
                    )
        return self._known_model_ids

    def known_model_2d_ids(self) -> frozenset[str]:
        if self._known_model_2d_ids is None:
            with self.backend_lock:
                if self._known_model_2d_ids is None:
                    fn = getattr(self.backend, "list_models_2d", None)
                    models_2d = fn() if callable(fn) else []
                    self._known_model_2d_ids = frozenset(
                        str(m["id"]) for m in models_2d if isinstance(m, dict) and "id" in m
                    )
        return self._known_model_2d_ids

    def model_category(self, model_id: str) -> str:
        if model_id in self.known_model_2d_ids():
            return "validMap2D"
        self.known_model_ids()
        return self._model_categories.get(model_id, "v0.1")

    def invalid_param_error_types(self) -> tuple[type[BaseException], ...]:
        types: list[type[BaseException]] = []
        for attr in ("ParameterInvalidError", "BooleanError"):
            err_cls = getattr(self.backend, attr, None)
            if isinstance(err_cls, type) and issubclass(err_cls, BaseException):
                types.append(err_cls)
        return tuple(types) if types else (ValueError,)


class StudioRequestHandler(BaseHTTPRequestHandler):
    """HTTP request handler implementing static allowlist and exact CAD APIs."""

    server: StudioServer  # type: ignore[assignment]
    protocol_version = "HTTP/1.1"
    timeout = 30.0

    def log_message(self, format: str, *args: Any) -> None:
        if not self.server.quiet:
            super().log_message(format, *args)

    def _send_common_security_headers(self, *, is_api: bool) -> None:
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Content-Security-Policy", CSP_HEADER)
        if is_api:
            self.send_header("Cache-Control", "no-store")
        else:
            self.send_header("Cache-Control", "no-cache")

    def _write_body(self, body: bytes) -> None:
        try:
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
            pass

    def _send_json(self, status: int, payload: Any) -> None:
        body = _safe_json_bytes(payload)
        self.send_response(status)
        if self.close_connection:
            self.send_header("Connection", "close")
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self._send_common_security_headers(is_api=True)
        self.end_headers()
        self._write_body(body)

    def _send_html_error(self, status: int, title: str, detail: str) -> None:
        safe_title = html.escape(title, quote=True)
        safe_detail = html.escape(detail, quote=True)
        doc = (
            "<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"utf-8\">"
            f"<title>{status} {safe_title}</title></head>"
            f"<body><h1>{status} {safe_title}</h1><p>{safe_detail}</p></body></html>"
        ).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(doc)))
        self._send_common_security_headers(is_api=False)
        self.end_headers()
        self._write_body(doc)

    def _validate_model_id(self, raw_model: str | None) -> str | None:
        if not raw_model:
            return None
        candidate = raw_model.strip()
        if not MODEL_ID_RE.match(candidate):
            return None
        if candidate not in self.server.known_model_ids():
            return None
        return candidate

    def _validate_model_2d_id(self, raw_model: str | None) -> str | None:
        if not raw_model:
            return None
        candidate = raw_model.strip()
        if not MODEL_ID_RE.match(candidate):
            return None
        if candidate not in self.server.known_model_2d_ids():
            return None
        return candidate

    def _validate_any_model_id(self, raw_model: str | None) -> tuple[str | None, bool]:
        m1 = self._validate_model_id(raw_model)
        if m1 is not None:
            return m1, False
        m2 = self._validate_model_2d_id(raw_model)
        if m2 is not None:
            return m2, True
        return None, False

    def _send_method_not_allowed(self) -> None:
        self.close_connection = True
        body = _safe_json_bytes({"error": "Method not allowed"})
        self.send_response(HTTPStatus.METHOD_NOT_ALLOWED)
        self.send_header("Allow", "GET")
        self.send_header("Connection", "close")
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self._send_common_security_headers(is_api=True)
        self.end_headers()
        self._write_body(body)

    def send_error(
        self,
        code: int,
        message: str | None = None,
        explain: str | None = None,
    ) -> None:
        """Override default error responder so 501 / unhandled methods emit security headers."""
        try:
            shortmsg, longmsg = self.responses[code]
        except KeyError:
            shortmsg, longmsg = "Error", "Request error."
        title = shortmsg if message is None else str(message)
        detail = longmsg if explain is None else str(explain)
        self.log_error("code %d, message %s", code, title)
        self.close_connection = True
        safe_title = html.escape(title, quote=True)
        safe_detail = html.escape(detail, quote=True)
        doc = (
            "<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"utf-8\">"
            f"<title>{int(code)} {safe_title}</title></head>"
            f"<body><h1>{int(code)} {safe_title}</h1><p>{safe_detail}</p></body></html>"
        ).encode("utf-8")
        self.send_response(code, title)
        self.send_header("Connection", "close")
        self._send_common_security_headers(is_api=False)
        omit_body = (
            self.command == "HEAD"
            or code < 200
            or code in (HTTPStatus.NO_CONTENT, HTTPStatus.RESET_CONTENT, HTTPStatus.NOT_MODIFIED)
        )
        if not omit_body:
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(doc)))
        else:
            self.send_header("Content-Length", "0")
        self.end_headers()
        if not omit_body:
            self._write_body(doc)

    def _read_json_body(self) -> tuple[dict[str, Any] | None, tuple[int, dict[str, Any]] | None]:
        if self.headers.get("Transfer-Encoding") is not None:
            self.close_connection = True
            return None, (
                HTTPStatus.BAD_REQUEST,
                {"valid": False, "ok": False, "error": "Transfer-Encoding is not supported"},
            )
        ctype = (self.headers.get("Content-Type") or "").split(";", 1)[0].strip().lower()
        if ctype != "application/json":
            self.close_connection = True
            return None, (
                HTTPStatus.UNSUPPORTED_MEDIA_TYPE,
                {"valid": False, "ok": False, "error": "Content-Type must be application/json"},
            )
        raw_len = self.headers.get("Content-Length")
        if raw_len is None or not re.match(r"^\d{1,7}$", raw_len.strip()):
            self.close_connection = True
            return None, (
                HTTPStatus.BAD_REQUEST,
                {"valid": False, "ok": False, "error": "Missing or invalid Content-Length header"},
            )
        length = int(raw_len.strip())
        if length > studio_authoring.MAX_JSON_BYTES:
            self.close_connection = True
            return None, (
                HTTPStatus.REQUEST_ENTITY_TOO_LARGE,
                {
                    "valid": False,
                    "ok": False,
                    "error": f"Payload exceeds {studio_authoring.MAX_JSON_BYTES} byte limit",
                },
            )
        raw_bytes = self.rfile.read(length) if length > 0 else b"{}"
        try:
            parsed = json.loads(raw_bytes.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError):
            return None, (
                HTTPStatus.BAD_REQUEST,
                {"valid": False, "ok": False, "error": "Malformed UTF-8 JSON request body"},
            )
        if not isinstance(parsed, dict):
            return None, (
                HTTPStatus.BAD_REQUEST,
                {"valid": False, "ok": False, "error": "JSON request body must be an object"},
            )
        return parsed, None

    def do_POST(self) -> None:
        parsed = urlsplit(self.path)
        raw_path = parsed.path
        decoded_path = unquote(raw_path)
        if ".." in raw_path or ".." in decoded_path or "\\" in raw_path or "\\" in decoded_path:
            self._send_json(HTTPStatus.NOT_FOUND, {"valid": False, "error": "Not Found"})
            return

        if raw_path in (
            "/api/author/sketch",
            "/api/author/sketch/export.step",
            "/api/author/eval",
            "/api/author/eval/export.step",
            "/api/kkt/optimize",
            "/api/kkt/export.step",
        ) and getattr(self.server.backend, "strict_verified_only", False):
            self._send_json(
                HTTPStatus.UNPROCESSABLE_ENTITY,
                {
                    "valid": False,
                    "ok": False,
                    "strict_verified_only": True,
                    "error": (
                        f"STRICT_VERIFIED_ONLY: endpoint '{raw_path}' requires legacy/freeform "
                        "runtime and is rejected fail-closed"
                    ),
                },
            )
            return

        if raw_path == "/api/author/sketch":
            self._handle_author_sketch()
        elif raw_path == "/api/author/sketch/export.step":
            self._handle_author_sketch_export()
        elif raw_path == "/api/author/eval":
            self._handle_author_eval()
        elif raw_path == "/api/author/eval/export.step":
            self._handle_author_eval_export()
        elif raw_path == "/api/drag/step":
            self._handle_drag_step()
        elif raw_path == "/api/kkt/optimize":
            self._handle_kkt_optimize()
        elif raw_path == "/api/kkt/export.step":
            self._handle_kkt_export()
        else:
            self._send_method_not_allowed()

    def do_PUT(self) -> None:
        self._send_method_not_allowed()

    def do_DELETE(self) -> None:
        self._send_method_not_allowed()

    def do_GET(self) -> None:
        parsed = urlsplit(self.path)
        raw_path = parsed.path
        decoded_path = unquote(raw_path)

        # Reject path traversal attempts unconditionally.
        if ".." in raw_path or ".." in decoded_path or "\\" in raw_path or "\\" in decoded_path:
            self._send_html_error(HTTPStatus.NOT_FOUND, "Not Found", "Resource not found.")
            return

        if raw_path in STATIC_ALLOWLIST:
            self._handle_static(raw_path)
            return

        query = parse_qs(parsed.query, keep_blank_values=True)

        if raw_path == "/api/health":
            self._handle_health()
        elif raw_path == "/api/models":
            self._handle_models()
        elif raw_path == "/api/author/templates":
            self._handle_author_templates()
        elif raw_path == "/api/drag/mechanisms":
            self._handle_drag_mechanisms()
        elif raw_path == "/api/kkt/problems":
            self._handle_kkt_problems()
        elif raw_path == "/api/valid_range":
            self._handle_valid_range(query)
        elif raw_path in ("/api/valid_map_2d", "/api/valid-map-2d"):
            self._handle_valid_map_2d(query)
        elif raw_path == "/api/mesh":
            self._handle_mesh(query)
        elif raw_path == "/api/export.step":
            self._handle_export_step(query)
        elif raw_path.startswith("/api/"):
            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Unknown API endpoint"})
        else:
            self._send_html_error(HTTPStatus.NOT_FOUND, "Not Found", "Resource not found.")

    def _handle_static(self, route_path: str) -> None:
        filename, content_type = STATIC_ALLOWLIST[route_path]
        target = (self.server.static_dir / filename).resolve()
        if target.parent != self.server.static_dir or not target.is_file():
            self._send_html_error(HTTPStatus.NOT_FOUND, "Not Found", "Static asset unavailable.")
            return
        body = target.read_bytes()
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self._send_common_security_headers(is_api=False)
        self.end_headers()
        self._write_body(body)

    def _handle_health(self) -> None:
        with self.server.backend_lock:
            info = _normalize_backend_info(self.server.backend.backend_info())
        self._send_json(
            HTTPStatus.OK,
            {
                "status": "ok",
                "studio_version": "0.3",
                "strict_verified_only": bool(getattr(self.server.backend, "strict_verified_only", False)),
                "host": self.server.bound_host,
                "port": self.server.bound_port,
                "backend": info,
                "modes": ["parametric_valid_range", "valid_map_2d", "drag_kkt", "sketcher_ast_editor"],
                "drag_kkt": {
                    "slvs2_x64": bool(
                        isinstance(info.get("verified_x64_images"), dict)
                        and info["verified_x64_images"].get("slvs2_krawczyk")
                    ),
                    "mechanisms": [m["id"] for m in studio_drag_kkt.list_drag_mechanisms()],
                    "kkt_problems": [p["id"] for p in studio_drag_kkt.list_kkt_problems()],
                },
                "authoring": {
                    "sketch2d": True,
                    "script_eval": True,
                    "sandbox": "ast_whitelist_zero_exec",
                },
            },
        )

    def _handle_models(self) -> None:
        with self.server.backend_lock:
            models = _to_json_scalar(self.server.backend.list_models())
            fn_2d = getattr(self.server.backend, "list_models_2d", None)
            models_2d = _to_json_scalar(fn_2d() if callable(fn_2d) else [])
            info = _normalize_backend_info(self.server.backend.backend_info())
        self._send_json(
            HTTPStatus.OK,
            {"models": models, "models_2d": models_2d, "backend": info},
        )

    def _handle_valid_map_2d(self, query: dict[str, list[str]]) -> None:
        raw_model = query.get("model", [None])[0]
        if raw_model is None or not raw_model.strip():
            with self.server.backend_lock:
                fn_list = getattr(self.server.backend, "list_models_2d", None)
                models_2d = _to_json_scalar(fn_list() if callable(fn_list) else [])
                info = _normalize_backend_info(self.server.backend.backend_info())
            self._send_json(HTTPStatus.OK, {"models": models_2d, "backend": info})
            return
        model_id = self._validate_model_2d_id(raw_model)
        if model_id is None:
            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Unknown 2D model identifier"})
            return
        hit, cached = self.server.vm2d_cache.get(model_id)
        if hit:
            self._send_json(HTTPStatus.OK, cached)
            return
        try:
            with self.server.backend_lock:
                fn = getattr(self.server.backend, "get_valid_map_2d", None)
                if not callable(fn):
                    self._send_json(HTTPStatus.NOT_FOUND, {"error": "validMap2D unavailable"})
                    return
                vm2d = _to_json_scalar(fn(model_id))
        except KeyError:
            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Unknown 2D model identifier"})
            return
        except Exception:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {"error": "Failed to compute validMap2D"},
            )
            return
        self.server.vm2d_cache.put(model_id, vm2d)
        self._send_json(HTTPStatus.OK, vm2d)

    def _handle_drag_mechanisms(self) -> None:
        self._send_json(
            HTTPStatus.OK,
            {"mechanisms": _to_json_scalar(studio_drag_kkt.list_drag_mechanisms())},
        )

    def _handle_drag_step(self) -> None:
        payload, err = self._read_json_body()
        if err is not None or payload is None:
            status, body = err or (HTTPStatus.BAD_REQUEST, {"valid": False, "error": "Bad request"})
            self._send_json(status, body)
            return
        mech_id = str(payload.get("mechanism_id") or "").strip()
        if not MODEL_ID_RE.match(mech_id):
            self._send_json(HTTPStatus.BAD_REQUEST, {"valid": False, "error": "Invalid mechanism_id"})
            return
        try:
            with self.server.backend_lock:
                res = studio_drag_kkt.step_drag_mechanism(
                    mech_id,
                    payload.get("current_pose"),
                    payload.get("target_pose"),
                    weights=payload.get("weights"),
                    strict=bool(payload.get("strict", False)),
                )
        except KeyError:
            self._send_json(HTTPStatus.NOT_FOUND, {"valid": False, "error": "Unknown drag mechanism"})
            return
        except ValueError as exc:
            self._send_json(HTTPStatus.BAD_REQUEST, {"valid": False, "error": str(exc)})
            return
        except Exception as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {"valid": False, "error": f"Drag solver failure: {type(exc).__name__}"},
            )
            return
        self._send_json(HTTPStatus.OK, _to_json_scalar(res))

    def _handle_kkt_problems(self) -> None:
        self._send_json(
            HTTPStatus.OK,
            {"problems": _to_json_scalar(studio_drag_kkt.list_kkt_problems())},
        )

    def _handle_kkt_optimize(self) -> None:
        payload, err = self._read_json_body()
        if err is not None or payload is None:
            status, body = err or (HTTPStatus.BAD_REQUEST, {"valid": False, "error": "Bad request"})
            self._send_json(status, body)
            return
        prob_id = str(payload.get("problem_id") or "").strip()
        if not MODEL_ID_RE.match(prob_id):
            self._send_json(HTTPStatus.BAD_REQUEST, {"valid": False, "error": "Invalid problem_id"})
            return
        try:
            segs = _parse_segs(str(payload.get("segs")) if payload.get("segs") is not None else None)
        except ValueError as exc:
            self._send_json(HTTPStatus.BAD_REQUEST, {"valid": False, "error": str(exc)})
            return
        try:
            with self.server.backend_lock:
                res = studio_drag_kkt.run_kkt_optimize(prob_id, segs=segs)
        except KeyError:
            self._send_json(HTTPStatus.NOT_FOUND, {"valid": False, "error": "Unknown KKT problem"})
            return
        except ValueError as exc:
            self._send_json(HTTPStatus.BAD_REQUEST, {"valid": False, "error": str(exc)})
            return
        except Exception as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {"valid": False, "error": f"KKT solver failure: {type(exc).__name__}"},
            )
            return
        stats = res.pop("stats")
        mesh_obj = res.pop("mesh_obj")
        meta = res.pop("meta", {})
        out = {
            "valid": True,
            "problem_id": str(res.get("problem_id", prob_id)),
            "kkt": _to_json_scalar(res.get("kkt", {})),
            "all_rur_certified": bool(res.get("all_rur_certified", False)),
            "optimum": _to_json_scalar(res.get("optimum", {})),
            "n_candidates": int(res.get("n_candidates", 0)),
            "elapsed_ms": res.get("elapsed_ms", 0.0),
            "mesh": _format_mesh(mesh_obj, stats),
            "invariants": _format_invariants(stats, mesh_obj, meta, fallback_category="kkt"),
        }
        self._send_json(HTTPStatus.OK, out)

    def _handle_kkt_export(self) -> None:
        payload, err = self._read_json_body()
        if err is not None or payload is None:
            status, body = err or (HTTPStatus.BAD_REQUEST, {"ok": False, "error": "Bad request"})
            self._send_json(status, body)
            return
        prob_id = str(payload.get("problem_id") or "").strip()
        if not MODEL_ID_RE.match(prob_id):
            self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "Invalid problem_id"})
            return
        try:
            with self.server.backend_lock:
                step_bytes, report, tag = studio_drag_kkt.export_kkt_step(prob_id)
        except KeyError:
            self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": "Unknown KKT problem"})
            return
        except Exception as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {"ok": False, "error": f"KKT STEP export failure: {type(exc).__name__}"},
            )
            return
        self._send_verified_step(prob_id, tag, step_bytes, report)

    def _handle_author_templates(self) -> None:
        self._send_json(HTTPStatus.OK, studio_authoring.get_author_templates())

    def _handle_author_sketch(self) -> None:
        payload, err = self._read_json_body()
        if err is not None or payload is None:
            status, body = err or (HTTPStatus.BAD_REQUEST, {"valid": False, "error": "Bad request"})
            self._send_json(status, body)
            return
        try:
            segs = _parse_segs(str(payload.get("segs")) if payload.get("segs") is not None else None)
        except ValueError as exc:
            self._send_json(HTTPStatus.BAD_REQUEST, {"valid": False, "error": str(exc)})
            return
        include_vr = bool(payload.get("include_valid_range", True))
        try:
            with self.server.backend_lock:
                res = studio_authoring.solve_and_build_sketch(
                    payload, segs=segs, include_valid_range=include_vr
                )
        except ValueError as exc:
            self._send_json(HTTPStatus.BAD_REQUEST, {"valid": False, "error": str(exc)})
            return
        except Exception as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {"valid": False, "error": f"Sketch solver failure: {type(exc).__name__}"},
            )
            return
        if not res.get("valid"):
            self._send_json(HTTPStatus.OK, _to_json_scalar(res))
            return
        stats = res.pop("stats")
        mesh_obj = res.pop("mesh_obj")
        meta = res.pop("meta", {})
        out = {
            "valid": True,
            "mode": "sketch2d",
            "p_exact": str(res.get("p_exact", "")),
            "p_float": _to_json_scalar(res.get("p_float")),
            "build_ms": res.get("build_ms", 0.0),
            "dof": _to_json_scalar(res.get("dof", {})),
            "solver_engine": str(res.get("solver_engine", "flint_solve")),
            "constraints_solve_checked": bool(res.get("constraints_solve_checked", False)),
            "rur_certified": bool(res.get("rur_certified", False)),
            "n_roots": int(res.get("n_roots", 1)),
            "solved_points": _to_json_scalar(res.get("solved_points", {})),
            "solved_circles": _to_json_scalar(res.get("solved_circles", {})),
            "valid_range": _to_json_scalar(res.get("valid_range")),
            "mesh": _format_mesh(mesh_obj, stats),
            "invariants": _format_invariants(stats, mesh_obj, meta, fallback_category="sketch2d"),
        }
        self._send_json(HTTPStatus.OK, out)

    def _handle_author_sketch_export(self) -> None:
        payload, err = self._read_json_body()
        if err is not None or payload is None:
            status, body = err or (HTTPStatus.BAD_REQUEST, {"ok": False, "error": "Bad request"})
            self._send_json(status, body)
            return
        invalid_err_types = self.server.invalid_param_error_types()
        try:
            with self.server.backend_lock:
                step_bytes, report, p_exact = studio_authoring.export_sketch_step(payload)
        except invalid_err_types as exc:
            reason = getattr(exc, "reason", None) or str(exc) or "Invalid sketch"
            self._send_json(HTTPStatus.UNPROCESSABLE_ENTITY, {"ok": False, "error": str(reason)})
            return
        except ValueError as exc:
            self._send_json(HTTPStatus.UNPROCESSABLE_ENTITY, {"ok": False, "error": str(exc)})
            return
        except Exception as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {"ok": False, "error": f"Sketch STEP export failure: {type(exc).__name__}"},
            )
            return
        self._send_verified_step("sketch2d", p_exact, step_bytes, report)

    def _handle_author_eval(self) -> None:
        payload, err = self._read_json_body()
        if err is not None or payload is None:
            status, body = err or (HTTPStatus.BAD_REQUEST, {"valid": False, "error": "Bad request"})
            self._send_json(status, body)
            return
        try:
            segs = _parse_segs(str(payload.get("segs")) if payload.get("segs") is not None else None)
        except ValueError as exc:
            self._send_json(HTTPStatus.BAD_REQUEST, {"valid": False, "error": str(exc)})
            return
        try:
            with self.server.backend_lock:
                res = studio_authoring.eval_author_script(payload, segs=segs)
        except ValueError as exc:
            self._send_json(HTTPStatus.BAD_REQUEST, {"valid": False, "error": str(exc)})
            return
        except Exception as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {"valid": False, "error": f"Script evaluation failure: {type(exc).__name__}"},
            )
            return
        if not res.get("valid"):
            status = (
                HTTPStatus.BAD_REQUEST
                if res.get("error_kind") in ("security", "syntax")
                else HTTPStatus.OK
            )
            self._send_json(status, _to_json_scalar(res))
            return
        stats = res.pop("stats")
        mesh_obj = res.pop("mesh_obj")
        meta = res.pop("meta", {})
        out = {
            "valid": True,
            "mode": "script",
            "p_exact": str(res.get("p_exact", "")),
            "p_float": _to_json_scalar(res.get("p_float")),
            "params": _to_json_scalar(res.get("params", [])),
            "param_values": _to_json_scalar(res.get("param_values", {})),
            "valid_range": _to_json_scalar(res.get("valid_range")),
            "diagnostics": _to_json_scalar(res.get("diagnostics", [])),
            "build_ms": res.get("build_ms", 0.0),
            "mesh": _format_mesh(mesh_obj, stats),
            "invariants": _format_invariants(stats, mesh_obj, meta, fallback_category="script"),
        }
        self._send_json(HTTPStatus.OK, out)

    def _handle_author_eval_export(self) -> None:
        payload, err = self._read_json_body()
        if err is not None or payload is None:
            status, body = err or (HTTPStatus.BAD_REQUEST, {"ok": False, "error": "Bad request"})
            self._send_json(status, body)
            return
        invalid_err_types = self.server.invalid_param_error_types()
        try:
            with self.server.backend_lock:
                step_bytes, report, p_exact = studio_authoring.export_script_step(payload)
        except studio_authoring.AuthorSecurityError as exc:
            self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
            return
        except invalid_err_types as exc:
            reason = getattr(exc, "reason", None) or str(exc) or "Script rejected"
            self._send_json(HTTPStatus.UNPROCESSABLE_ENTITY, {"ok": False, "error": str(reason)})
            return
        except ValueError as exc:
            self._send_json(HTTPStatus.UNPROCESSABLE_ENTITY, {"ok": False, "error": str(exc)})
            return
        except Exception as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {"ok": False, "error": f"Script STEP export failure: {type(exc).__name__}"},
            )
            return
        self._send_verified_step("authored_script", p_exact, step_bytes, report)

    def _send_verified_step(
        self,
        model_id: str,
        p_exact: str,
        step_bytes: bytes,
        report: Any,
    ) -> None:
        report_ok = bool(_attr_or_key(report, "ok", False))
        raw_wt = _attr_or_key(report, "watertight", None)
        if raw_wt is not None:
            watertight = bool(raw_wt)
        else:
            naked = int(_attr_or_key(report, "n_naked_edges", 0))
            broken = int(_attr_or_key(report, "n_broken_loops", 0))
            collapsed = int(_attr_or_key(report, "n_collapsed_verts", 0))
            watertight = report_ok and naked == 0 and broken == 0 and collapsed == 0
        raw_ap214 = _attr_or_key(report, "ap214_valid", None)
        ap214_valid = bool(raw_ap214) if raw_ap214 is not None else report_ok
        report_err = _first_present(report, ("error", "fail_reason"), "")
        if not report_ok or not step_bytes:
            self._send_json(
                HTTPStatus.UNPROCESSABLE_ENTITY,
                {
                    "ok": False,
                    "model_id": model_id,
                    "error": str(report_err or "STEP export rejected by watertightness certifier"),
                },
            )
            return
        self._send_step_response(model_id, p_exact, bytes(step_bytes), watertight, ap214_valid)

    def _handle_valid_range(self, query: dict[str, list[str]]) -> None:
        raw_model = query.get("model", [None])[0]
        model_id = self._validate_model_id(raw_model)
        if model_id is None:
            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Unknown model identifier"})
            return

        hit, cached = self.server.vr_cache.get(model_id)
        if hit:
            self._send_json(HTTPStatus.OK, cached)
            return

        try:
            with self.server.backend_lock:
                vr = _to_json_scalar(self.server.backend.get_valid_range(model_id))
        except KeyError:
            self._send_json(HTTPStatus.NOT_FOUND, {"error": "Unknown model identifier"})
            return
        except Exception:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {"error": "Failed to compute valid range"},
            )
            return

        self.server.vr_cache.put(model_id, vr)
        self._send_json(HTTPStatus.OK, vr)

    def _handle_mesh(self, query: dict[str, list[str]]) -> None:
        """Build or fetch cached triangulated mesh and exact invariants.

        NOTE: Returns HTTP 200 with `valid: false` on invalid/bifurcation
        parameters so interactive browser scrubbing never spams 422 console
        errors while crossing exact algebraic boundaries.
        """
        raw_model = query.get("model", [None])[0]
        model_id, is_2d = self._validate_any_model_id(raw_model)
        if model_id is None:
            self._send_json(
                HTTPStatus.NOT_FOUND,
                {"valid": False, "error": "Unknown model identifier"},
            )
            return

        u_val: str | float | None = None
        v_val: str | float | None = None
        p_val: str | float | None = None
        if is_2d:
            raw_u = query.get("u", [None])[0]
            raw_v = query.get("v", [None])[0]
            try:
                u_val, u_key = _parse_param_value(raw_u)
                v_val, v_key = _parse_param_value(raw_v)
            except ValueError as exc:
                self._send_json(
                    HTTPStatus.OK,
                    {"valid": False, "model_id": model_id, "p_exact": "", "error": str(exc)},
                )
                return
            p_key = f"u={u_key}&v={v_key}"
        else:
            raw_p = query.get("p", [None])[0]
            try:
                p_val, p_key = _parse_param_value(raw_p)
            except ValueError as exc:
                self._send_json(
                    HTTPStatus.OK,
                    {"valid": False, "model_id": model_id, "p_exact": "", "error": str(exc)},
                )
                return

        raw_segs = query.get("segs", [None])[0]
        try:
            segs = _parse_segs(raw_segs)
        except ValueError as exc:
            self._send_json(
                HTTPStatus.BAD_REQUEST,
                {"valid": False, "model_id": model_id, "error": str(exc)},
            )
            return

        cache_key = (model_id, p_key, segs)
        hit, cached = self.server.mesh_cache.get(cache_key)
        if hit:
            self._send_json(HTTPStatus.OK, cached)
            return

        invalid_err_types = self.server.invalid_param_error_types()
        fallback_minpoly = ""
        t0 = time.perf_counter()
        try:
            with self.server.backend_lock:
                if is_2d:
                    solid, meta = self.server.backend.build_model_2d(model_id, u_val, v_val)
                else:
                    solid, meta = self.server.backend.build_model(model_id, p_val)
                try:
                    stats = solid.stats()
                    mesh = solid.to_mesh(segs_per_quad=segs)
                    has_meta_minpoly = isinstance(meta, dict) and bool(meta.get("minpoly"))
                    if not has_meta_minpoly:
                        helper = getattr(self.server.backend, "shell_minpoly_str", None)
                        if callable(helper):
                            fallback_minpoly = str(helper(solid) or "")
                        else:
                            method = getattr(solid, "minpoly_str", None)
                            if callable(method):
                                fallback_minpoly = str(method() or "")
                finally:
                    solid.close()
        except invalid_err_types as exc:
            reason = getattr(exc, "reason", None) or str(exc) or "Invalid parameter value"
            p_exact = getattr(exc, "p_exact", None)
            if p_exact is None:
                if is_2d:
                    p_exact = f"({'' if u_val is None else u_val}, {'' if v_val is None else v_val})"
                else:
                    p_exact = "" if p_val is None else str(p_val)
            payload = {
                "valid": False,
                "model_id": model_id,
                "p_exact": str(p_exact),
                "error": str(reason),
            }
            if is_2d:
                payload["u_exact"] = "" if u_val is None else str(u_val)
                payload["v_exact"] = "" if v_val is None else str(v_val)
            self.server.mesh_cache.put(cache_key, payload)
            self._send_json(HTTPStatus.OK, payload)
            return
        except KeyError:
            self._send_json(
                HTTPStatus.NOT_FOUND,
                {"valid": False, "error": "Unknown model identifier"},
            )
            return
        except Exception as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {
                    "valid": False,
                    "model_id": model_id,
                    "error": f"Kernel build failure: {type(exc).__name__}",
                },
            )
            return

        elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        meta_dict = meta if isinstance(meta, dict) else {}
        if meta_dict.get("valid") is False:
            payload = {
                "valid": False,
                "model_id": model_id,
                "p_exact": str(meta_dict.get("p_exact", "")),
                "error": str(meta_dict.get("reason") or "Parameter rejected by exact kernel"),
            }
            self.server.mesh_cache.put(cache_key, payload)
            self._send_json(HTTPStatus.OK, payload)
            return

        payload = {
            "valid": True,
            "model_id": str(meta_dict.get("model_id", model_id)),
            "p_exact": str(meta_dict.get("p_exact", "" if p_val is None else p_val)),
            "p_float": _to_json_scalar(meta_dict.get("p_float")),
            "build_ms": elapsed_ms,
            "mesh": _format_mesh(mesh, stats),
            "invariants": _format_invariants(
                stats,
                mesh,
                meta_dict,
                fallback_minpoly=fallback_minpoly,
                fallback_category=self.server.model_category(model_id),
            ),
        }
        if is_2d:
            payload["u_exact"] = str(meta_dict.get("u_exact", "" if u_val is None else u_val))
            payload["v_exact"] = str(meta_dict.get("v_exact", "" if v_val is None else v_val))
            payload["u_float"] = _to_json_scalar(meta_dict.get("u_float"))
            payload["v_float"] = _to_json_scalar(meta_dict.get("v_float"))
        self.server.mesh_cache.put(cache_key, payload)
        self._send_json(HTTPStatus.OK, payload)

    def _handle_export_step(self, query: dict[str, list[str]]) -> None:
        raw_model = query.get("model", [None])[0]
        model_id, is_2d = self._validate_any_model_id(raw_model)
        if model_id is None:
            self._send_json(
                HTTPStatus.UNPROCESSABLE_ENTITY,
                {"ok": False, "error": "Unknown model identifier"},
            )
            return

        u_val: str | float | None = None
        v_val: str | float | None = None
        p_val: str | float | None = None
        if is_2d:
            raw_u = query.get("u", [None])[0]
            raw_v = query.get("v", [None])[0]
            try:
                u_val, u_key = _parse_param_value(raw_u)
                v_val, v_key = _parse_param_value(raw_v)
            except ValueError as exc:
                self._send_json(
                    HTTPStatus.UNPROCESSABLE_ENTITY,
                    {"ok": False, "model_id": model_id, "error": str(exc)},
                )
                return
            p_key = f"u={u_key}&v={v_key}"
        else:
            raw_p = query.get("p", [None])[0]
            try:
                p_val, p_key = _parse_param_value(raw_p)
            except ValueError as exc:
                self._send_json(
                    HTTPStatus.UNPROCESSABLE_ENTITY,
                    {"ok": False, "model_id": model_id, "error": str(exc)},
                )
                return

        raw_schema = (query.get("schema", ["ap214"])[0] or "ap214").strip().lower()
        if raw_schema not in ("ap214", "ap242"):
            self._send_json(
                HTTPStatus.UNPROCESSABLE_ENTITY,
                {
                    "ok": False,
                    "model_id": model_id,
                    "error": f"Unsupported STEP schema '{raw_schema}' (expected 'ap214' or 'ap242')",
                },
            )
            return
        want_json_meta = (
            (query.get("format", [""])[0] or "").strip().lower() == "json"
            or (query.get("meta", ["0"])[0] or "0").strip().lower() in ("1", "true", "yes")
        )

        cache_key = (model_id, p_key, raw_schema)
        hit, cached = self.server.step_cache.get(cache_key)
        if hit:
            (
                step_bytes,
                p_exact,
                watertight,
                ap214_valid,
                step_verified_x64,
                step_export_v2_used,
            ) = cached
            self._send_step_response(
                model_id,
                p_exact,
                step_bytes,
                watertight,
                ap214_valid,
                schema=raw_schema,
                step_verified_x64=step_verified_x64,
                step_export_v2_used=step_export_v2_used,
                as_json=want_json_meta,
            )
            return

        invalid_err_types = self.server.invalid_param_error_types()
        try:
            with self.server.backend_lock:
                if is_2d:
                    solid, meta = self.server.backend.build_model_2d(model_id, u_val, v_val)
                else:
                    solid, meta = self.server.backend.build_model(model_id, p_val)
                try:
                    try:
                        step_bytes, report = solid.export_step_bytes(schema=raw_schema)
                    except TypeError:
                        if raw_schema != "ap214":
                            self._send_json(
                                HTTPStatus.UNPROCESSABLE_ENTITY,
                                {
                                    "ok": False,
                                    "model_id": model_id,
                                    "schema": raw_schema,
                                    "error": f"Active backend does not support STEP schema '{raw_schema}'",
                                },
                            )
                            return
                        step_bytes, report = solid.export_step_bytes()
                finally:
                    solid.close()
        except invalid_err_types as exc:
            reason = getattr(exc, "reason", None) or str(exc) or "Invalid parameter value"
            p_exact = getattr(exc, "p_exact", None)
            self._send_json(
                HTTPStatus.UNPROCESSABLE_ENTITY,
                {
                    "ok": False,
                    "model_id": model_id,
                    "p_exact": str(p_exact or ""),
                    "error": str(reason),
                },
            )
            return
        except KeyError:
            self._send_json(
                HTTPStatus.UNPROCESSABLE_ENTITY,
                {"ok": False, "error": "Unknown model identifier"},
            )
            return
        except Exception as exc:
            self._send_json(
                HTTPStatus.INTERNAL_SERVER_ERROR,
                {"ok": False, "error": f"STEP export failure: {type(exc).__name__}"},
            )
            return

        report_ok = bool(_attr_or_key(report, "ok", False))
        raw_wt = _attr_or_key(report, "watertight", None)
        if raw_wt is not None:
            watertight = bool(raw_wt)
        else:
            naked = int(_attr_or_key(report, "n_naked_edges", 0))
            broken = int(_attr_or_key(report, "n_broken_loops", 0))
            collapsed = int(_attr_or_key(report, "n_collapsed_verts", 0))
            watertight = report_ok and naked == 0 and broken == 0 and collapsed == 0
        raw_ap214 = _attr_or_key(report, "ap214_valid", None)
        ap214_valid = bool(raw_ap214) if raw_ap214 is not None else report_ok
        step_verified_x64 = bool(_attr_or_key(report, "step_verified_x64", False))
        step_export_v2_used = bool(_attr_or_key(report, "step_export_v2_used", False))
        report_err = _first_present(report, ("error", "fail_reason"), "")
        if not report_ok or not step_bytes:
            self._send_json(
                HTTPStatus.UNPROCESSABLE_ENTITY,
                {
                    "ok": False,
                    "model_id": model_id,
                    "schema": raw_schema,
                    "step_verified_x64": step_verified_x64,
                    "step_export_v2_used": step_export_v2_used,
                    "error": str(report_err or "STEP export rejected by watertightness certifier"),
                },
            )
            return

        meta_dict = meta if isinstance(meta, dict) else {}
        if is_2d:
            ue = str(meta_dict.get("u_exact", "" if u_val is None else u_val))
            ve = str(meta_dict.get("v_exact", "" if v_val is None else v_val))
            p_exact = f"u{ue}_v{ve}"
        else:
            p_exact = str(meta_dict.get("p_exact", "" if p_val is None else p_val))
        raw_bytes = bytes(step_bytes)
        self.server.step_cache.put(
            cache_key,
            (
                raw_bytes,
                p_exact,
                watertight,
                ap214_valid,
                step_verified_x64,
                step_export_v2_used,
            ),
        )
        self._send_step_response(
            model_id,
            p_exact,
            raw_bytes,
            watertight,
            ap214_valid,
            schema=raw_schema,
            step_verified_x64=step_verified_x64,
            step_export_v2_used=step_export_v2_used,
            as_json=want_json_meta,
        )

    def _send_step_response(
        self,
        model_id: str,
        p_exact: str,
        step_bytes: bytes,
        watertight: bool,
        ap214_valid: bool,
        *,
        schema: str = "ap214",
        step_verified_x64: bool = False,
        step_export_v2_used: bool = False,
        as_json: bool = False,
    ) -> None:
        safe_model = _sanitize_filename_token(model_id, "model")
        safe_p = _sanitize_filename_token(p_exact, "default")
        filename = f"{safe_model}_p{safe_p}_{schema}.step" if schema != "ap214" else f"{safe_model}_p{safe_p}.step"
        if as_json:
            self._send_json(
                HTTPStatus.OK,
                {
                    "ok": True,
                    "model_id": model_id,
                    "p_exact": p_exact,
                    "filename": filename,
                    "size_bytes": len(step_bytes),
                    "watertight": watertight,
                    "ap214_valid": ap214_valid,
                    "schema": schema,
                    "step_verified_x64": step_verified_x64,
                    "step_export_v2_used": step_export_v2_used,
                    "step_text": step_bytes.decode("utf-8", errors="replace"),
                },
            )
            return
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", "application/step")
        self.send_header("Content-Disposition", f'attachment; filename="{filename}"')
        self.send_header("Content-Length", str(len(step_bytes)))
        self.send_header("X-Watertight-Verified", "true" if watertight else "false")
        self.send_header("X-AP214-Valid", "true" if ap214_valid else "false")
        self.send_header("X-Step-Schema", schema)
        self.send_header("X-Step-Verified-X64", "true" if step_verified_x64 else "false")
        self.send_header("X-Step-Export-V2-Used", "true" if step_export_v2_used else "false")
        self._send_common_security_headers(is_api=True)
        self.end_headers()
        self._write_body(step_bytes)


def create_server(
    host: str = "127.0.0.1",
    port: int = 8765,
    backend: Any = None,
    *,
    static_dir: Path | None = None,
    quiet: bool = False,
    strict_verified_only: bool | None = None,
) -> StudioServer:
    """Create a loopback-only StudioServer with optional injected backend."""
    canonical_host = validate_loopback_host(host)
    valid_port = validate_port(port)
    resolved_backend = (
        backend
        if backend is not None
        else RealStudioBackend(strict_verified_only=strict_verified_only)
    )
    return StudioServer(
        (canonical_host, valid_port),
        StudioRequestHandler,
        backend=resolved_backend,
        static_dir=static_dir or STUDIO_DIR,
        quiet=quiet,
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="LeanQbe Exact B-Rep Query Localhost CAD Studio (binds strictly to 127.0.0.1)"
    )
    parser.add_argument(
        "--host",
        default="127.0.0.1",
        help="Loopback bind host (only 127.0.0.1 or localhost allowed; default: 127.0.0.1)",
    )
    parser.add_argument(
        "--port",
        type=int,
        default=8765,
        help="TCP port to listen on (0 selects an ephemeral free port; default: 8765)",
    )
    parser.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress per-request access logs",
    )
    parser.add_argument(
        "--strict-verified-only",
        action="store_true",
        help="Run exclusively on verified x86-64 libpybrep_strict.so (zero brep_exact_core.c, fail-closed on unsupported freeform ops)",
    )
    args = parser.parse_args(argv)

    strict_flag: bool | None = True if args.strict_verified_only else None
    if args.strict_verified_only:
        os.environ["BREP_STRICT_VERIFIED_ONLY"] = "1"

    try:
        server = create_server(
            host=args.host,
            port=args.port,
            quiet=args.quiet,
            strict_verified_only=strict_flag,
        )
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    def _handle_sigterm(_signum: int, _frame: Any) -> None:
        threading.Thread(target=server.shutdown, daemon=True).start()

    signal.signal(signal.SIGTERM, _handle_sigterm)

    print(
        f"LeanQbe B-Rep Query CAD Studio listening on {server.url}",
        flush=True,
    )
    try:
        server.serve_forever(poll_interval=0.2)
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
