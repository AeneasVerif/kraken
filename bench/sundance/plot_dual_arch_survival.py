#!/usr/bin/env python3
"""Dual-architecture 2x2 Sundance solver & verified-checker survival exporter and `< 40 KB` SVG plotter.

Modeled on `bench/kissat/plot_dual_arch_survival.py` and `bench/sundance/plot_sundance_survival.py`
with pure Python 3 stdlib only:

  1. `export`: Split `sundance_bench_v1` JSONL (or CSV) into two compact `< 1 MB`
     `sha12`-keyed `.csv.xz` files + `manifest.json` for the `artifacts` branch:
       - `survival_solver.csv.xz`  (`sha12,logic,verdict` + integer `ms` for solver lanes)
       - `survival_checker.csv.xz` (`sha12,logic,cert_bytes` + integer `us` for verified UNSAT certs)
     Auto-shards into `*_partN.csv.xz` if noisy real timings ever push a single `.csv.xz` > 1 MB.

  2. `plot` (default): Render a deterministic `< 40 KB` (`960x620`) 2x2 Okabe-Ito SVG:
       - Top row:    Dual-arch SMT solver survival (`x86-64` vs `AArch64`, up to 7 curves)
       - Bottom row: Dual-arch verified `CheckCoreExt` survival (`sun_chk_qbe` vs `sun_chk_c0`)
       - Footer:     Single-line 4-stage certified overhead + integrity summary
"""
from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import io
import json
import lzma
import math
import re
import statistics
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any, Iterable, Sequence
from xml.sax.saxutils import escape as xml_escape

sys.dont_write_bytecode = True

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import analyze_sundance_bench as asb  # noqa: E402

SVG_NS = "http://www.w3.org/2000/svg"
DEFAULT_X64_CPU = "AMD EPYC Zen 5"
DEFAULT_ARM64_CPU = "Arm Neoverse-V2"
DEFAULT_GIT_REF = "artifacts"
DEFAULT_TIMEOUT_S = 10.0
DEFAULT_CHECKER_MAX_MS = 1000.0
DEFAULT_GM_FLOOR_MS = 20.0
CHECKER_GM_FLOOR_MS = 1.0
DEFAULT_TARGET_VERTICES = 180
DEFAULT_MAX_VERTICES = 400
MAX_SVG_BYTES = 40 * 1024 - 1  # strictly < 40 KB (40,959 B)
MAX_DATASET_BYTES = 1000 * 1000 - 1  # strictly < 1 MB (999,999 B)
SOLVER_X_MIN_MS = 1.0
CHECKER_X_MIN_MS = 0.05

CANONICAL_SOLVER_ORDER: tuple[str, ...] = (
    "sun_qbe", "sun_qbe_cert", "sun_c0", "sundance_upstream", "cvc5", "z3", "bitwuzla",
)
CANONICAL_CHECKER_ORDER: tuple[str, ...] = ("sun_chk_qbe", "sun_chk_c0", "sun_chk_fi")

CANONICAL_SOLVER_STYLES: dict[str, dict[str, Any]] = {
    "sun_qbe": {"label": "Sundance (LeanQbe)", "color": "#D55E00", "dash": "", "width": 2.2, "zorder": 7},
    "sun_qbe_cert": {"label": "Sundance Certified (QBE+Chk)", "color": "#009E73", "dash": "5,2.5", "width": 2.0, "zorder": 6},
    "sun_c0": {"label": "Sundance (C0-direct -O3)", "color": "#0072B2", "dash": "6,3", "width": 2.0, "zorder": 5},
    "sundance_upstream": {"label": "Sundance-SMT (upstream)", "color": "#56B4E9", "dash": "3,1.5", "width": 1.9, "zorder": 4},
    "cvc5": {"label": "cvc5 1.5.0", "color": "#CC79A7", "dash": "4,2,1.2,2", "width": 1.9, "zorder": 3},
    "z3": {"label": "Z3 5.5.0", "color": "#111827", "dash": "", "width": 1.9, "zorder": 2},
    "bitwuzla": {"label": "Bitwuzla 0.11.1 (BV)", "color": "#E69F00", "dash": "2,2", "width": 1.9, "zorder": 1},
}

CANONICAL_CHECKER_STYLES: dict[str, dict[str, Any]] = {
    "sun_chk_qbe": {"label": "CheckCoreExt (LeanQbe verified)", "color": "#D55E00", "dash": "", "width": 2.2, "zorder": 4},
    "sun_chk_c0": {"label": "CheckCoreExt (C0-direct -O3)", "color": "#0072B2", "dash": "6,3", "width": 2.0, "zorder": 3},
    "sun_chk_fi": {"label": "CheckCoreExt (FastInterp)", "color": "#009E73", "dash": "4,2,1.2,2", "width": 1.9, "zorder": 2},
}

DEFAULT_SOLVER_ALIASES: dict[str, str] = {
    "sundance_qbe": "sun_qbe",
    "sundance_c": "sun_c0",
    "sun_c": "sun_c0",
    "sundance-smt": "sundance_upstream",
    "sundance_chk_qbe": "sun_chk_qbe",
    "sundance_chk_c": "sun_chk_c0",
    "sundance_chk_c0": "sun_chk_c0",
}

FALLBACK_PALETTE: tuple[str, ...] = ("#56B4E9", "#CC79A7", "#E69F00", "#6B7280", "#7C3AED")
FALLBACK_DASHES: tuple[str, ...] = ("", "6,3", "4,2,1.2,2", "2,2", "3,1.5")

ALL_41_SMT_LOGICS: tuple[str, ...] = (
    "ABV", "ALIA", "AUFBVFPDTNIRA", "AUFLIA", "AUFLIRA", "BV", "LIA", "LRA",
    "QF_ABV", "QF_ALIA", "QF_AUFBV", "QF_AUFLIA", "QF_AX", "QF_BOOL", "QF_BV",
    "QF_DT", "QF_IDL", "QF_LIA", "QF_LIRA", "QF_LRA", "QF_NIA", "QF_RDL",
    "QF_SLIA", "QF_UF", "QF_UFBV", "QF_UFBVDT", "QF_UFDT", "QF_UFDTLIA",
    "QF_UFDTLIRA", "QF_UFIDL", "QF_UFLIA", "QF_UFLIRA", "QF_UFLRA", "UF",
    "UFBV", "UFDT", "UFDTLIA", "UFDTLIRA", "UFIDL", "UFLIA", "UFLRA",
)

_FORBIDDEN_TERM_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("forbidden-arm-brand", re.compile(r"a" r"xion", re.IGNORECASE)),
    ("forbidden-host-term", re.compile(r"bare[- ]?metal", re.IGNORECASE)),
)
_UNLABELED_RATIO_RE = re.compile(r"(?<![WI-])\b(?:GM|AM)\b")
_SHA12_RE = re.compile(r"^[0-9a-f]{12}$")
_COL_PAT = re.compile(r"^(x64|arm64)_(.+)_(ms|us|s)$")


def validate_style_text(text: str, context: str = "output") -> None:
    """Reject disallowed CPU or hosting terminology in labels, headers, and SVGs."""
    for rule_name, pat in _FORBIDDEN_TERM_PATTERNS:
        m = pat.search(text)
        if m:
            raise ValueError(
                f"Style policy violation ({rule_name}) in {context}: disallowed term {m.group(0)!r}"
            )


def sanitize_cpu_label(raw: str | None, arch: str, allow_hw_alias: bool = False) -> str:
    """Normalize and validate CPU display labels for x86-64 and AArch64."""
    is_arm = arch in ("arm64", "aarch64")
    default = DEFAULT_ARM64_CPU if is_arm else DEFAULT_X64_CPU
    if not raw or not raw.strip():
        return default
    cleaned = raw.strip()
    if allow_hw_alias:
        low = cleaned.lower()
        if is_arm and any(tok in low for tok in ("neoverse", "maple", "athena", "a" "xion")):
            return DEFAULT_ARM64_CPU
        if not is_arm and any(tok in low for tok in ("epyc", "zen 5", "zen5", "turin", "9b45", "astoria")):
            return DEFAULT_X64_CPU
    validate_style_text(cleaned, context=f"{arch}_cpu")
    return cleaned


def validate_svg_document(svg_text: str, max_vertices: int = DEFAULT_MAX_VERTICES) -> dict[str, Any]:
    """Validate XML well-formedness, `< 40 KB` size, opaque background, labels, and vertex cap."""
    validate_style_text(svg_text, context="SVG output")
    root = ET.fromstring(svg_text)

    bg_ok = any(
        el.get("width") == "100%" and el.get("height") == "100%" and el.get("fill") == "#ffffff"
        for el in root.findall(f"{{{SVG_NS}}}rect")
    )
    if not bg_ok:
        raise ValueError("SVG missing opaque #ffffff background rect")

    for text_el in root.iter(f"{{{SVG_NS}}}text"):
        txt = "".join(text_el.itertext())
        if _UNLABELED_RATIO_RE.search(txt):
            raise ValueError(f"Unlabeled GM/AM ratio in SVG text element: {txt!r}")

    curve_vertices: list[int] = []
    for path_el in root.iter(f"{{{SVG_NS}}}path"):
        if path_el.get("data-survival-curve") == "1":
            v_cnt = len(re.findall(r"[MLHVmlhv]", path_el.get("d", "")))
            curve_vertices.append(v_cnt)
            if v_cnt > max_vertices:
                raise ValueError(f"Survival curve exceeded vertex cap: {v_cnt} > {max_vertices}")

    svg_bytes = len(svg_text.encode("utf-8"))
    if svg_bytes > MAX_SVG_BYTES:
        raise ValueError(f"SVG exceeds 40 KB budget: {svg_bytes} B > {MAX_SVG_BYTES}")

    return {
        "bytes": svg_bytes,
        "curve_count": len(curve_vertices),
        "curve_vertices": curve_vertices,
        "max_curve_vertices": max(curve_vertices, default=0),
        "min_curve_vertices": min(curve_vertices, default=0),
    }


def _norm_arch_short(raw: str) -> str:
    low = raw.strip().lower()
    if low in ("x64", "x86_64", "x86-64", "amd64"):
        return "x64"
    if low in ("arm64", "aarch64", "arm"):
        return "arm64"
    raise ValueError(f"Unknown architecture {raw!r}; expected x64/x86_64 or arm64/aarch64")


def parse_solver_map(specs: Sequence[str] | None) -> tuple[dict[str, str], dict[str, dict[str, str]]]:
    """Parse `raw=canonical` or `arch:raw=canonical` (or JSON dict) solver mappings."""
    global_map: dict[str, str] = {}
    arch_map: dict[str, dict[str, str]] = {"x64": {}, "arm64": {}}
    for spec in specs or ():
        s = spec.strip()
        if not s:
            continue
        if s.startswith("{"):
            obj = json.loads(s)
            if not isinstance(obj, dict):
                raise ValueError(f"Expected JSON object for --solver-map, got {type(obj).__name__}")
            global_map.update({str(k): str(v) for k, v in obj.items()})
            continue
        if "=" not in s:
            raise ValueError(f"Invalid --solver-map entry {spec!r}; expected raw=canonical")
        lhs, rhs = (x.strip() for x in s.split("=", 1))
        if not lhs or not rhs:
            raise ValueError(f"Invalid --solver-map entry {spec!r}; empty key or value")
        if ":" in lhs:
            arch_raw, skey = lhs.split(":", 1)
            arch_map[_norm_arch_short(arch_raw)][skey.strip()] = rhs
        else:
            global_map[lhs] = rhs
    return global_map, arch_map


def parse_solver_labels(specs: Sequence[str] | None) -> dict[str, str]:
    """Parse `key=Display Label` overrides while enforcing style text checks."""
    labels: dict[str, str] = {}
    for spec in specs or ():
        if "=" not in spec:
            raise ValueError(f"Invalid --solver-label entry {spec!r}; expected key=label")
        k, v = (x.strip() for x in spec.split("=", 1))
        validate_style_text(v, context=f"solver label for {k}")
        labels[k] = v
    return labels


def _remap_key(
    raw: str, arch: str, global_map: dict[str, str], arch_map: dict[str, dict[str, str]]
) -> str:
    if raw in arch_map.get(arch, {}):
        return arch_map[arch][raw]
    if raw in global_map:
        return global_map[raw]
    return DEFAULT_SOLVER_ALIASES.get(raw, raw)


def normalize_lane_stem(
    lane: str,
    raw_arch: str = "",
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> tuple[str, str]:
    """Split a lane name like `sun_qbe_x64` into `(arch_short, canonical_stem)`."""
    ln = lane.strip()
    if ln.endswith(("_x64", "_x86_64")):
        arch_k, stem = "x64", re.sub(r"_(?:x64|x86_64)$", "", ln)
    elif ln.endswith(("_arm64", "_aarch64")):
        arch_k, stem = "arm64", re.sub(r"_(?:arm64|aarch64)$", "", ln)
    else:
        arch_k = "arm64" if asb.normalize_arch(raw_arch, ln) == "aarch64" else "x64"
        stem = ln
    if raw_arch:
        arch_k = "arm64" if asb.normalize_arch(raw_arch, ln) == "aarch64" else "x64"
    return arch_k, _remap_key(stem, arch_k, global_map or {}, arch_map or {"x64": {}, "arm64": {}})


def order_keys(keys: Iterable[str], canonical_order: Sequence[str]) -> list[str]:
    """Order solver or checker keys canonically, preserving first-seen extras."""
    seen: list[str] = []
    for k in keys:
        if k not in seen:
            seen.append(k)
    canon = [k for k in canonical_order if k in seen]
    return canon + [k for k in seen if k not in canon]


def style_for_key(
    key: str,
    idx: int,
    table: dict[str, dict[str, Any]],
    label_overrides: dict[str, str] | None = None,
) -> dict[str, Any]:
    """Look up Okabe-Ito curve styling for a solver or checker stem."""
    if key in table:
        st = dict(table[key])
    else:
        st = {
            "label": key,
            "color": FALLBACK_PALETTE[idx % len(FALLBACK_PALETTE)],
            "dash": FALLBACK_DASHES[idx % len(FALLBACK_DASHES)],
            "width": 1.9,
            "zorder": 2 + (idx % 4),
        }
    if label_overrides and key in label_overrides:
        st["label"] = label_overrides[key]
    validate_style_text(str(st["label"]), context=f"curve label ({key})")
    return st


def sha12_for_id(inst_id: str) -> str:
    """Return deterministic 12-hex-char identifier for an instance ID."""
    return inst_id if _SHA12_RE.fullmatch(inst_id) else hashlib.sha256(inst_id.encode("utf-8")).hexdigest()[:12]


def assign_unique_sha12(ids: Sequence[str]) -> dict[str, str]:
    """Map every unique instance ID to a collision-free 12-hex-char `sha12` key."""
    mapping: dict[str, str] = {}
    rev: dict[str, str] = {}
    for rid in ids:
        if rid in mapping:
            continue
        sh = sha12_for_id(rid)
        if sh in rev and rev[sh] != rid:
            raise ValueError(f"sha12 collision detected between {rev[sh]!r} and {rid!r}: {sh}")
        rev[sh] = rid
        mapping[rid] = sh
    return mapping


def _decode_maybe_xz_bytes(raw: bytes, name: str) -> str:
    if name.endswith(".xz"):
        return lzma.decompress(raw).decode("utf-8")
    if name.endswith(".gz"):
        return gzip.decompress(raw).decode("utf-8")
    return raw.decode("utf-8")


def _open_text_maybe_xz(path: Path) -> str:
    return _decode_maybe_xz_bytes(path.read_bytes(), path.name)


def _split_csv_comments_and_body(text: str) -> tuple[dict[str, str], str]:
    headers: dict[str, str] = {}
    body_lines: list[str] = []
    in_header = True
    for line in text.splitlines():
        if in_header and line.startswith("#"):
            if ":" in line[1:]:
                k, v = line[1:].split(":", 1)
                headers[k.strip().lower()] = v.strip()
        elif in_header and not line.strip():
            continue
        else:
            in_header = False
            body_lines.append(line)
    return headers, "\n".join(body_lines)


def _parse_time_ms(raw: str | None, unit: str, max_ms: float) -> float | None:
    if raw is None:
        return None
    s = raw.strip()
    if not s:
        return None
    val = float(s)
    ms_f = (val / 1000.0) if unit == "us" else (val * 1000.0 if unit == "s" else val)
    if not math.isfinite(ms_f) or ms_f <= 0.0 or ms_f > max_ms + 1e-3:
        return None
    return min(max_ms, ms_f)


def _format_proof_summary_line(
    prf: dict[str, Any],
    integ: dict[str, Any],
    fallback_stats: dict[str, Any] | None = None,
) -> str:
    contradictions = int(integ.get("contradiction_count", 0))
    invalid_models = int(integ.get("invalid_model_count", 0))
    invalid_certs = int(integ.get("invalid_cert_count", 0))
    suffix = (
        f"{contradictions} contradictions"
        if (invalid_models == 0 and invalid_certs == 0)
        else f"{contradictions} contradictions / {invalid_models} bad models / {invalid_certs} bad certs"
    )
    solver_lanes = prf.get("solver_lanes") or []
    if solver_lanes:
        primary = "sun_qbe_x64" if "sun_qbe_x64" in solver_lanes else solver_lanes[0]
        ps = prf["by_solver_lane"][primary]
        ov = ps["overall"]
        if ov.get("count", 0) > 0:
            return (
                f"4-Stage Certified UNSAT (N={ov['count']:,}, {ps['paired_checker_lane']}): "
                f"solve={ov['sum_solve_only_ms']:.1f}ms | emit {ov['emit_overhead_pct']:+.1f}% | "
                f"check +{ov['check_overhead_vs_solve_pct']:.1f}% ({ov['check_pct_of_total_certified']:.1f}% share) | "
                f"cert/solve={ov['total_certified_over_solve_only_ratio']:.3f}x | {suffix}"
            )
    if fallback_stats and fallback_stats.get("count", 0) > 0:
        fs = fallback_stats
        return (
            f"Certified UNSAT (N={fs['count']:,}): solve={fs['sum_solve_ms']:.1f}ms | "
            f"emit {fs['emit_pct']:+.1f}% | check +{fs['check_vs_solve_pct']:.1f}% "
            f"({fs['check_share_pct']:.1f}% share) | cert/solve={fs['cert_over_solve']:.3f}x | {suffix}"
        )
    return f"Integrity Gate: {suffix}"


def _fallback_4stage_from_rows(
    x64_rows: Sequence[dict[str, Any]],
    arm64_rows: Sequence[dict[str, Any]],
    x64_chk_rows: Sequence[dict[str, Any]],
    arm64_chk_rows: Sequence[dict[str, Any]],
) -> dict[str, Any]:
    s_rows = x64_rows if x64_rows else arm64_rows
    c_rows = x64_chk_rows if x64_rows else arm64_chk_rows
    chk_by_id = {r["id"]: r["times_ms"] for r in c_rows}
    sum_solve = sum_cert = sum_chk = 0.0
    cnt = 0
    for r in s_rows:
        if r.get("verdict") != "unsat":
            continue
        tm = r["times_ms"]
        sq, sc = tm.get("sun_qbe"), tm.get("sun_qbe_cert")
        if sq is None or sc is None:
            continue
        ctm = chk_by_id.get(r["id"], {})
        c_ms = ctm.get("sun_chk_qbe") if ctm.get("sun_chk_qbe") is not None else ctm.get("sun_chk_c0")
        if c_ms is None:
            continue
        cnt += 1
        sum_solve += float(sq)
        sum_cert += float(sc)
        sum_chk += float(c_ms)
    if cnt == 0 or sum_solve <= 0.0 or sum_cert <= 0.0:
        return {"count": 0}
    sum_emit = max(sum_solve, sum_cert - sum_chk)
    return {
        "count": cnt,
        "sum_solve_ms": sum_solve,
        "emit_pct": 100.0 * (sum_emit - sum_solve) / sum_solve,
        "check_vs_solve_pct": 100.0 * sum_chk / sum_solve,
        "check_share_pct": 100.0 * sum_chk / sum_cert,
        "cert_over_solve": sum_cert / sum_solve,
    }


def records_to_dual_dataset(
    records: Sequence[dict[str, Any]],
    *,
    timeout_override: float | None = None,
    checker_max_ms_override: float | None = None,
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Convert `sundance_bench_v1` JSONL records into dual-arch solver + checker tables."""
    deduped = asb._dedup_median_reps(records)
    chk_idx = asb._extract_checker_timings(deduped)
    integ = asb.audit_integrity(deduped)
    prf = asb.compute_4stage_proof_overhead(deduped)

    solver_by_arch: dict[str, dict[str, dict[str, Any]]] = {"x64": {}, "arm64": {}}
    solvers_seen: dict[str, list[str]] = {"x64": [], "arm64": []}
    checker_by_arch: dict[str, dict[str, dict[str, Any]]] = {"x64": {}, "arm64": {}}
    checkers_seen: dict[str, list[str]] = {"x64": [], "arm64": []}
    cpu_raw: dict[str, str] = {"x64": "", "arm64": ""}

    inferred_timeout = max((float(r["timeout_s"]) for r in deduped if r.get("timeout_s")), default=0.0)
    timeout_s = float(timeout_override if timeout_override is not None else (inferred_timeout or DEFAULT_TIMEOUT_S))
    eff_to_ms = timeout_s * 1000.0
    commit = ""
    suite = ""

    def record_checker(arch_k: str, inst: str, lg: str, th: str, cb: int, stem: str, cval: float) -> None:
        crow = checker_by_arch[arch_k].setdefault(
            inst, {"id": inst, "logic": lg, "theory": th, "cert_bytes": 0, "times_ms": {}}
        )
        if cb > crow["cert_bytes"]:
            crow["cert_bytes"] = cb
        crow["times_ms"].setdefault(stem, cval)
        if stem not in checkers_seen[arch_k]:
            checkers_seen[arch_k].append(stem)

    for r in deduped:
        ln = str(r["lane"])
        arch_k, stem = normalize_lane_stem(ln, str(r.get("arch", "")), global_map=global_map, arch_map=arch_map)
        norm_arch = "aarch64" if arch_k == "arm64" else "x86_64"
        if not cpu_raw[arch_k] and r.get("cpu_model"):
            cpu_raw[arch_k] = str(r["cpu_model"])
        if not commit and r.get("git_sha"):
            commit = str(r["git_sha"])
        if not suite and r.get("suite_tier"):
            suite = str(r["suite_tier"])

        inst = asb.canonical_instance_id(r)
        raw_logic = str(r.get("raw_logic") or r.get("theory") or "Unknown")
        th = asb.canonicalize_theory(raw_logic)
        v = str(r.get("verdict", "unknown")).lower()
        cb = int(r.get("cert_bytes") or 0)

        if ln.startswith("sun_chk_"):
            if r.get("check_rc") == 1:
                fld = asb.CHECKER_LANE_FIELD_MAP.get(stem, "")
                c_ms = r.get("check_ms") if r.get("check_ms") is not None else (r.get(fld) if fld else r.get("solve_ms"))
                if c_ms is not None and float(c_ms) > 0.0:
                    record_checker(arch_k, inst, raw_logic, th, cb, stem, float(c_ms))
            continue

        srow = solver_by_arch[arch_k].setdefault(
            inst, {"id": inst, "logic": raw_logic, "theory": th, "verdict": v, "times_ms": {}}
        )
        if srow["verdict"] not in ("sat", "unsat") and v in ("sat", "unsat"):
            srow["verdict"] = v
        if stem not in solvers_seen[arch_k]:
            solvers_seen[arch_k].append(stem)

        solve_val = r.get("solve_only_ms") if r.get("solve_only_ms") is not None else (
            r.get("solve_ms") if r.get("solve_ms") is not None else r.get("solve_emit_ms")
        )
        if v in ("sat", "unsat") and solve_val is not None and 0.0 < float(solve_val) <= eff_to_ms + 1e-3:
            srow["times_ms"][stem] = float(solve_val)

        if stem == "sun_qbe":
            if "sun_qbe_cert" not in solvers_seen[arch_k]:
                solvers_seen[arch_k].append("sun_qbe_cert")
            if v == "sat" and r.get("model_ok") is not False:
                sat_cert = (
                    r.get("total_certified_ms") if r.get("total_certified_ms") is not None
                    else (r.get("solve_emit_ms") if r.get("solve_emit_ms") is not None else solve_val)
                )
                if sat_cert is not None and 0.0 < float(sat_cert) <= eff_to_ms + 1e-3:
                    srow["times_ms"]["sun_qbe_cert"] = float(sat_cert)
            elif v == "unsat" and r.get("check_rc") == 1:
                s_emit = r.get("solve_emit_ms")
                c_nat = chk_idx.get((norm_arch, inst), {}).get("sun_chk_qbe")
                if c_nat is None and r.get("check_native_ms") is not None:
                    c_nat = float(r["check_native_ms"])
                tot_ms = (
                    float(s_emit) + float(c_nat) if (s_emit is not None and c_nat is not None)
                    else (float(r["total_certified_ms"]) if r.get("total_certified_ms") is not None else None)
                )
                if tot_ms is not None and 0.0 < tot_ms <= eff_to_ms + 1e-3:
                    srow["times_ms"]["sun_qbe_cert"] = tot_ms

        if v == "unsat" and r.get("check_rc") == 1:
            inline_map = chk_idx.get((norm_arch, inst), {})
            for chk_k, fld in asb.CHECKER_LANE_FIELD_MAP.items():
                val = r.get(fld) if r.get(fld) is not None else inline_map.get(chk_k)
                if val is not None and float(val) > 0.0:
                    record_checker(arch_k, inst, raw_logic, th, cb, chk_k, float(val))

    x64_rows = list(solver_by_arch["x64"].values())
    arm64_rows = list(solver_by_arch["arm64"].values())
    x64_chk_rows = list(checker_by_arch["x64"].values())
    arm64_chk_rows = list(checker_by_arch["arm64"].values())
    all_chk_t = [t for rows in (x64_chk_rows, arm64_chk_rows) for r in rows for t in r["times_ms"].values()]
    checker_max_ms = (
        float(checker_max_ms_override) if checker_max_ms_override is not None
        else (float(10.0 ** math.ceil(math.log10(max(all_chk_t)))) if all_chk_t and max(all_chk_t) > DEFAULT_CHECKER_MAX_MS else DEFAULT_CHECKER_MAX_MS)
    )
    fb = _fallback_4stage_from_rows(x64_rows, arm64_rows, x64_chk_rows, arm64_chk_rows)

    return {
        "x64_rows": x64_rows,
        "arm64_rows": arm64_rows,
        "x64_solvers": order_keys(solvers_seen["x64"], CANONICAL_SOLVER_ORDER),
        "arm64_solvers": order_keys(solvers_seen["arm64"], CANONICAL_SOLVER_ORDER),
        "x64_checker_rows": x64_chk_rows,
        "arm64_checker_rows": arm64_chk_rows,
        "x64_checkers": order_keys(checkers_seen["x64"], CANONICAL_CHECKER_ORDER),
        "arm64_checkers": order_keys(checkers_seen["arm64"], CANONICAL_CHECKER_ORDER),
        "timeout_s": timeout_s,
        "checker_max_ms": checker_max_ms,
        "commit": commit[:9] if commit else "",
        "suite": suite or "Sundance 41-Logic Archive",
        "x64_cpu": sanitize_cpu_label(cpu_raw["x64"], "x64", allow_hw_alias=True),
        "arm64_cpu": sanitize_cpu_label(cpu_raw["arm64"], "arm64", allow_hw_alias=True),
        "integrity": integ,
        "proof_summary_line": _format_proof_summary_line(prf, integ, fb),
    }


def _merge_arch_datasets(ds_list: Sequence[dict[str, Any]]) -> dict[str, Any]:
    """Merge single-arch or sharded dual-arch datasets into one unified structure."""
    if len(ds_list) == 1:
        return ds_list[0]
    merged: dict[str, Any] = {
        "x64_rows": [], "arm64_rows": [], "x64_solvers": [], "arm64_solvers": [],
        "x64_checker_rows": [], "arm64_checker_rows": [], "x64_checkers": [], "arm64_checkers": [],
        "timeout_s": DEFAULT_TIMEOUT_S, "checker_max_ms": DEFAULT_CHECKER_MAX_MS,
        "commit": "", "suite": "", "x64_cpu": DEFAULT_X64_CPU, "arm64_cpu": DEFAULT_ARM64_CPU,
        "integrity": {"integrity_ok": True, "contradiction_count": 0, "invalid_model_count": 0, "invalid_cert_count": 0},
        "proof_summary_line": "",
    }
    row_maps: dict[str, dict[str, dict[str, Any]]] = {
        "x64_rows": {}, "arm64_rows": {}, "x64_checker_rows": {}, "arm64_checker_rows": {},
    }
    timeouts: list[float] = []
    chk_maxes: list[float] = []
    for ds in ds_list:
        for k in ("x64_rows", "arm64_rows", "x64_checker_rows", "arm64_checker_rows"):
            rmap = row_maps[k]
            is_chk = "checker" in k
            for r in ds.get(k) or []:
                rid = r["id"]
                if rid not in rmap:
                    rmap[rid] = {**r, "times_ms": dict(r["times_ms"])}
                else:
                    if is_chk:
                        rmap[rid]["cert_bytes"] = max(rmap[rid]["cert_bytes"], int(r.get("cert_bytes") or 0))
                    elif rmap[rid]["verdict"] not in ("sat", "unsat") and r.get("verdict") in ("sat", "unsat"):
                        rmap[rid]["verdict"] = r["verdict"]
                    rmap[rid]["times_ms"].update(r["times_ms"])
        for k, order in (
            ("x64_solvers", CANONICAL_SOLVER_ORDER), ("arm64_solvers", CANONICAL_SOLVER_ORDER),
            ("x64_checkers", CANONICAL_CHECKER_ORDER), ("arm64_checkers", CANONICAL_CHECKER_ORDER),
        ):
            merged[k] = order_keys([*merged[k], *(ds.get(k) or [])], order)
        if ds.get("timeout_s"):
            timeouts.append(float(ds["timeout_s"]))
        if ds.get("checker_max_ms"):
            chk_maxes.append(float(ds["checker_max_ms"]))
        for fld in ("commit", "suite", "proof_summary_line"):
            if not merged[fld] and ds.get(fld):
                merged[fld] = ds[fld]
        if ds.get("x64_rows") and ds.get("x64_cpu"):
            merged["x64_cpu"] = ds["x64_cpu"]
        if ds.get("arm64_rows") and ds.get("arm64_cpu"):
            merged["arm64_cpu"] = ds["arm64_cpu"]
        if ds.get("integrity"):
            for ik in ("contradiction_count", "invalid_model_count", "invalid_cert_count"):
                merged["integrity"][ik] += int(ds["integrity"].get(ik, 0))
            merged["integrity"]["integrity_ok"] &= bool(ds["integrity"].get("integrity_ok", True))
    for k, rmap in row_maps.items():
        merged[k] = list(rmap.values())
    if timeouts:
        merged["timeout_s"] = min(timeouts)
    if chk_maxes:
        merged["checker_max_ms"] = max(chk_maxes)
    return merged


def _parse_csv_common(
    text: str,
    *,
    is_checker: bool,
    max_override: float | None,
    global_map: dict[str, str] | None,
    arch_map: dict[str, dict[str, str]] | None,
) -> dict[str, Any]:
    global_map = global_map or {}
    arch_map = arch_map or {"x64": {}, "arm64": {}}
    headers, body = _split_csv_comments_and_body(text)
    if not body.strip():
        if is_checker:
            return {"x64_checker_rows": [], "arm64_checker_rows": [], "x64_checkers": [], "arm64_checkers": []}
        raise ValueError("Empty solver CSV body")
    reader = csv.DictReader(io.StringIO(body))
    fields = list(reader.fieldnames or [])
    if not fields:
        raise ValueError("CSV missing header row")

    if is_checker:
        eff_max_ms = float(max_override if max_override is not None else headers.get("checker_max_ms", DEFAULT_CHECKER_MAX_MS))
        hdr_unit = headers.get("time_unit", "us").lower()
        order = CANONICAL_CHECKER_ORDER
    else:
        eff_timeout = float(max_override if max_override is not None else headers.get("timeout_s", DEFAULT_TIMEOUT_S))
        eff_max_ms = eff_timeout * 1000.0
        hdr_unit = headers.get("time_unit", "").lower()
        order = CANONICAL_SOLVER_ORDER

    arch_cols: dict[str, list[tuple[str, str, str]]] = {"x64": [], "arm64": []}
    for f in fields:
        m = _COL_PAT.match(f)
        if m:
            unit = hdr_unit if (hdr_unit in ("ms", "us", "s") and f.endswith(f"_{hdr_unit}")) else m.group(3)
            arch_cols[m.group(1)].append((f, m.group(2), unit))
    if not is_checker and not arch_cols["x64"] and not arch_cols["arm64"]:
        raise ValueError(f"Solver CSV missing x64_*/arm64_* timing columns: {fields}")

    x64_keys = order_keys((_remap_key(raw_s, "x64", global_map, arch_map) for _, raw_s, _ in arch_cols["x64"]), order)
    arm64_keys = order_keys((_remap_key(raw_s, "arm64", global_map, arch_map) for _, raw_s, _ in arch_cols["arm64"]), order)
    out_rows: dict[str, list[dict[str, Any]]] = {"x64": [], "arm64": []}
    max_seen = 0.0
    parse_cap = max(eff_max_ms, 1e9) if is_checker else eff_max_ms

    for idx, row in enumerate(reader):
        rid = str(row.get("sha12") or row.get("id") or f"row_{idx}")
        raw_lg = str(row.get("logic") or row.get("theory") or "Unknown")
        th = asb.canonicalize_theory(raw_lg)
        extra = (
            {"cert_bytes": int(float(str(row.get("cert_bytes") or "0").strip() or "0"))}
            if is_checker
            else {"verdict": v if (v := str(row.get("verdict") or row.get("expected") or "unknown").strip().lower()) in ("sat", "unsat") else "unknown"}
        )
        for ak in ("x64", "arm64"):
            if not arch_cols[ak]:
                continue
            tm: dict[str, float] = {}
            for col, raw_s, unit in arch_cols[ak]:
                val = _parse_time_ms(row.get(col), unit, parse_cap)
                if val is not None:
                    tm[_remap_key(raw_s, ak, global_map, arch_map)] = val
                    max_seen = max(max_seen, val)
            if not is_checker or tm:
                out_rows[ak].append({"id": rid, "logic": raw_lg, "theory": th, **extra, "times_ms": tm})

    if is_checker:
        if max_override is None and max_seen > eff_max_ms:
            eff_max_ms = float(10.0 ** math.ceil(math.log10(max_seen)))
        return {
            "x64_checker_rows": out_rows["x64"],
            "arm64_checker_rows": out_rows["arm64"],
            "x64_checkers": x64_keys,
            "arm64_checkers": arm64_keys,
            "checker_max_ms": eff_max_ms,
        }
    return {
        "x64_rows": out_rows["x64"],
        "arm64_rows": out_rows["arm64"],
        "x64_solvers": x64_keys,
        "arm64_solvers": arm64_keys,
        "x64_checker_rows": [],
        "arm64_checker_rows": [],
        "x64_checkers": [],
        "arm64_checkers": [],
        "timeout_s": eff_timeout,
        "checker_max_ms": DEFAULT_CHECKER_MAX_MS,
        "commit": headers.get("commit", ""),
        "suite": headers.get("suite", ""),
        "x64_cpu": sanitize_cpu_label(headers.get("x64_cpu"), "x64"),
        "arm64_cpu": sanitize_cpu_label(headers.get("arm64_cpu"), "arm64"),
        "proof_summary_line": headers.get("footer", ""),
    }


def parse_solver_csv_text(
    text: str,
    *,
    timeout_override: float | None = None,
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Parse `survival_solver.csv(.xz)` or combined `survival.csv(.xz)` text."""
    return _parse_csv_common(
        text, is_checker=False, max_override=timeout_override, global_map=global_map, arch_map=arch_map
    )


def parse_checker_csv_text(
    text: str,
    *,
    checker_max_ms_override: float | None = None,
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Parse `survival_checker.csv(.xz)` payload (`sha12,logic,cert_bytes,x64_*_us,arm64_*_us`)."""
    return _parse_csv_common(
        text, is_checker=True, max_override=checker_max_ms_override, global_map=global_map, arch_map=arch_map
    )


def _merge_checker_into_dataset(ds: dict[str, Any], chk_ds: dict[str, Any]) -> dict[str, Any]:
    for k in ("x64_checker_rows", "arm64_checker_rows"):
        if chk_ds.get(k):
            ds[k].extend(chk_ds[k])
    ds["x64_checkers"] = order_keys([*ds["x64_checkers"], *(chk_ds.get("x64_checkers") or [])], CANONICAL_CHECKER_ORDER)
    ds["arm64_checkers"] = order_keys([*ds["arm64_checkers"], *(chk_ds.get("arm64_checkers") or [])], CANONICAL_CHECKER_ORDER)
    if chk_ds.get("checker_max_ms"):
        ds["checker_max_ms"] = max(float(ds.get("checker_max_ms") or DEFAULT_CHECKER_MAX_MS), float(chk_ds["checker_max_ms"]))
    return ds


def _pairwise_ratios(pairs: Sequence[tuple[float, float]], gm_floor_ms: float) -> tuple[float | None, float | None]:
    if not pairs:
        return None, None
    w_gm = asb._geomean_ratios(pairs, gm_floor_ms)
    sum_a = sum(a for a, _ in pairs)
    sum_b = sum(b for _, b in pairs)
    w_am = (sum_a / sum_b) if sum_b > 0.0 else None
    return w_gm, w_am


def compute_solver_summary(
    rows: Sequence[dict[str, Any]],
    solvers: Sequence[str],
    timeout_s: float,
    *,
    ref_solver: str | None = None,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
) -> dict[str, dict[str, Any]]:
    """Compute solved counts, PAR-2, `W-GM`, and `W-AM` vs `ref_solver`."""
    n = len(rows)
    if n == 0 or not solvers:
        return {}
    ref = ref_solver if (ref_solver and ref_solver in solvers) else (
        "sun_c0" if "sun_c0" in solvers else ("cvc5" if "cvc5" in solvers else solvers[0])
    )
    timeout_ms = timeout_s * 1000.0
    out: dict[str, dict[str, Any]] = {}
    for s in solvers:
        times_ms: list[float] = []
        sat_cnt = unsat_cnt = 0
        par2_s = 0.0
        pairs: list[tuple[float, float]] = []
        for row in rows:
            t = row["times_ms"].get(s)
            if t is not None and 0.0 < float(t) <= timeout_ms + 1e-3:
                clamped_t = min(timeout_ms, max(0.001, float(t)))
                times_ms.append(clamped_t)
                par2_s += clamped_t / 1000.0
                if row.get("verdict") == "sat":
                    sat_cnt += 1
                elif row.get("verdict") == "unsat":
                    unsat_cnt += 1
                if s != ref:
                    rt = row["times_ms"].get(ref)
                    if rt is not None and 0.0 < float(rt) <= timeout_ms + 1e-3:
                        pairs.append((clamped_t, min(timeout_ms, max(0.001, float(rt)))))
            else:
                par2_s += 2.0 * timeout_s
        times_ms.sort()
        w_gm, w_am = (1.0, 1.0) if s == ref else _pairwise_ratios(pairs, gm_floor_ms)
        out[s] = {
            "n_total": n, "solved": len(times_ms), "pct": round(100.0 * len(times_ms) / n, 2),
            "sat": sat_cnt, "unsat": unsat_cnt, "par2_s": round(par2_s / n, 4), "ref": ref,
            "n_mut": len(pairs) if s != ref else len(times_ms),
            "w_gm": round(w_gm, 3) if w_gm is not None else None,
            "w_am": round(w_am, 3) if w_am is not None else None,
            "times_ms": times_ms,
        }
    return out


def compute_checker_summary(
    rows: Sequence[dict[str, Any]],
    checkers: Sequence[str],
    max_ms: float,
    *,
    ref_checker: str | None = None,
    gm_floor_ms: float = CHECKER_GM_FLOOR_MS,
) -> dict[str, dict[str, Any]]:
    """Compute verified counts, median ms, throughput MB/s, `W-GM (1ms)`, and `W-AM`."""
    if not checkers:
        return {}
    n = len(rows)
    ref = ref_checker if (ref_checker and ref_checker in checkers) else (
        "sun_chk_c0" if "sun_chk_c0" in checkers else checkers[0]
    )
    out: dict[str, dict[str, Any]] = {}
    for chk in checkers:
        times_ms: list[float] = []
        cert_bytes_sum = 0
        pairs: list[tuple[float, float]] = []
        for row in rows:
            t = row["times_ms"].get(chk)
            if t is not None and 0.0 < float(t) <= max_ms + 1e-3:
                clamped_t = min(max_ms, max(0.001, float(t)))
                times_ms.append(clamped_t)
                cert_bytes_sum += int(row.get("cert_bytes") or 0)
                if chk != ref:
                    rt = row["times_ms"].get(ref)
                    if rt is not None and 0.0 < float(rt) <= max_ms + 1e-3:
                        pairs.append((clamped_t, min(max_ms, max(0.001, float(rt)))))
        times_ms.sort()
        sum_ms = sum(times_ms)
        tp = ((cert_bytes_sum / (1024.0 * 1024.0)) / (sum_ms / 1000.0)) if (sum_ms > 0.0 and cert_bytes_sum > 0) else None
        w_gm, w_am = (1.0, 1.0) if chk == ref else _pairwise_ratios(pairs, gm_floor_ms)
        out[chk] = {
            "n_total": n, "verified": len(times_ms), "pct": round(100.0 * len(times_ms) / max(1, n), 2),
            "median_ms": round(statistics.median(times_ms), 4) if times_ms else None,
            "sum_ms": round(sum_ms, 4), "total_cert_bytes": cert_bytes_sum,
            "throughput_mb_per_s": round(tp, 2) if tp is not None else None,
            "ref": ref, "n_mut": len(pairs) if chk != ref else len(times_ms),
            "w_gm": round(w_gm, 3) if w_gm is not None else None,
            "w_am": round(w_am, 3) if w_am is not None else None,
            "times_ms": times_ms,
        }
    return out


# --- Compact Step Encoding & RDP Decimation ---


def fmt1(v: float) -> str:
    """Format pixel coordinate with at most 1 decimal place, stripping `.0` and `-0`."""
    r = round(v, 1)
    if r == 0.0:
        return "0"
    s = f"{r:.1f}"
    return s[:-2] if s.endswith(".0") else s


def rdp(pts: Sequence[tuple[float, float]], eps: float) -> list[tuple[float, float]]:
    """Iterative Ramer-Douglas-Peucker simplification in pixel coordinates."""
    if len(pts) <= 2 or eps <= 0.0:
        return list(pts)
    keep = [False] * len(pts)
    keep[0] = keep[-1] = True
    stack = [(0, len(pts) - 1)]
    eps2 = eps * eps
    while stack:
        a, b = stack.pop()
        if b - a <= 1:
            continue
        x1, y1 = pts[a]
        dx, dy = pts[b][0] - x1, pts[b][1] - y1
        len2 = dx * dx + dy * dy
        max_d2, idx = -1.0, a
        for i in range(a + 1, b):
            px, py = pts[i]
            if len2 == 0.0:
                d2 = (px - x1) ** 2 + (py - y1) ** 2
            else:
                t = max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / len2))
                d2 = (px - (x1 + t * dx)) ** 2 + (py - (y1 + t * dy)) ** 2
            if d2 > max_d2:
                max_d2, idx = d2, i
        if max_d2 > eps2:
            keep[idx] = True
            stack.extend(((a, idx), (idx, b)))
    return [p for p, k in zip(pts, keep) if k]


def _dedup_rounded(pts: Sequence[tuple[float, float]]) -> list[tuple[float, float]]:
    rpts: list[tuple[float, float]] = []
    for x, y in pts:
        rx, ry = round(x, 1), round(y, 1)
        if not rpts or (rx != rpts[-1][0] or ry != rpts[-1][1]):
            rpts.append((rx, ry))
    return rpts


def encode_polyline(pts: Sequence[tuple[float, float]]) -> tuple[str, int]:
    """Encode pixel polyline using shortest `M`/`H`/`h`/`V`/`v`/`L`/`l` commands."""
    if not pts:
        return "", 0
    rpts = _dedup_rounded(pts)
    out = [f"M{fmt1(rpts[0][0])} {fmt1(rpts[0][1])}"]
    cx, cy = rpts[0]
    for nx, ny in rpts[1:]:
        dx, dy = round(nx - cx, 1), round(ny - cy, 1)
        if dx == 0.0 and dy == 0.0:
            continue
        if dy == 0.0:
            c_abs, c_rel = f"H{fmt1(nx)}", f"h{fmt1(dx)}"
        elif dx == 0.0:
            c_abs, c_rel = f"V{fmt1(ny)}", f"v{fmt1(dy)}"
        else:
            c_abs, c_rel = f"L{fmt1(nx)} {fmt1(ny)}", f"l{fmt1(dx)} {fmt1(dy)}"
        out.append(c_rel if len(c_rel) < len(c_abs) else c_abs)
        cx, cy = nx, ny
    return "".join(out), len(out)


def build_step_pixel_points(
    sorted_times_ms: Sequence[float],
    n_total: int,
    t_min_ms: float,
    t_max_ms: float,
    px: float,
    py: float,
    pw: float,
    ph: float,
) -> list[tuple[float, float]]:
    """Map sorted times into exact monotonic pixel step points collapsed at 0.1px resolution."""
    if not sorted_times_ms or n_total <= 0:
        return []
    log_min = math.log10(t_min_ms)
    log_span = math.log10(t_max_ms) - log_min

    def y_of(cnt: int) -> float:
        return round(py + ph - ph * min(1.0, max(0.0, cnt / float(n_total))), 1)

    pts: list[tuple[float, float]] = [(round(px, 1), round(py + ph, 1))]
    prev_y, prev_x = y_of(0), round(px, 1)
    for idx, tm in enumerate(sorted_times_ms, start=1):
        clamped = min(t_max_ms, max(t_min_ms, tm))
        nx = round(px + pw * (math.log10(clamped) - log_min) / log_span, 1)
        ny = y_of(idx)
        if nx > prev_x:
            if prev_y != pts[-1][1]:
                pts.append((prev_x, prev_y))
            pts.append((nx, prev_y))
            prev_x = nx
        prev_y = ny
    if prev_y != pts[-1][1]:
        pts.append((prev_x, prev_y))
    x_end = round(px + pw, 1)
    if x_end > prev_x:
        pts.append((x_end, prev_y))
    return pts


def decimate_step_polyline(
    pts: Sequence[tuple[float, float]],
    target_vertices: int,
    max_vertices: int,
    fixed_eps: float | None = None,
) -> tuple[str, int]:
    """Simplify pixel staircase to `<= target_vertices` (hard cap `max_vertices`)."""
    base = _dedup_rounded(pts)
    if not base:
        return "", 0
    if fixed_eps is not None:
        return encode_polyline(rdp(base, fixed_eps) if len(base) > 20 and fixed_eps > 0.0 else base)
    if len(base) <= target_vertices:
        return encode_polyline(base)

    lo, hi = 0.02, 8.0
    best_d, best_cnt = encode_polyline(rdp(base, hi))
    best_diff = abs(best_cnt - target_vertices)
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        d_mid, cnt_mid = encode_polyline(rdp(base, mid))
        if cnt_mid > max_vertices:
            lo = mid
        else:
            diff = abs(cnt_mid - target_vertices)
            if best_cnt > max_vertices or diff < best_diff:
                best_d, best_cnt, best_diff = d_mid, cnt_mid, diff
            if cnt_mid < target_vertices:
                hi = mid
            else:
                lo = mid
    if best_cnt > max_vertices:
        for eps in (12.0, 20.0, 40.0):
            best_d, best_cnt = encode_polyline(rdp(base, eps))
            if best_cnt <= max_vertices:
                break
    return best_d, best_cnt


# --- Pure-Python 2x2 Dual-Arch SVG Renderer ---


def _render_single_panel(
    out: list[str],
    px: float,
    py: float,
    pw: float,
    ph: float,
    *,
    panel_id: str,
    title: str,
    keys: Sequence[str],
    summary: dict[str, dict[str, Any]],
    style_table: dict[str, dict[str, Any]],
    n_total: int,
    t_min_ms: float,
    t_max_ms: float,
    x_ticks_ms: Sequence[float],
    x_label: str,
    y_steps: int,
    show_left_y: bool,
    show_right_y: bool,
    left_y_label: str,
    right_y_label: str,
    show_timeout_line: bool,
    legend_mode: str,
    target_vertices: int,
    max_vertices: int,
    rdp_eps: float | None,
    curve_css_map: dict[tuple[str, str, str], str],
    label_overrides: dict[str, str] | None,
) -> None:
    log_min = math.log10(t_min_ms)
    log_span = math.log10(t_max_ms) - log_min

    def x_of(tm: float) -> float:
        return px + pw * (math.log10(min(t_max_ms, max(t_min_ms, tm))) - log_min) / log_span

    out.append(f'<rect x="{fmt1(px)}" y="{fmt1(py)}" width="{fmt1(pw)}" height="{fmt1(ph)}" class="pnl"/>')
    out.append(f'<text x="{fmt1(px + pw / 2.0)}" y="{fmt1(py - 8.0)}" class="pt">{xml_escape(title)}</text>')

    h_cmds: list[str] = []
    t_cmds: list[str] = []
    for k in range(y_steps + 1):
        pct = 100.0 * k / y_steps
        yy = py + ph - ph * (pct / 100.0)
        h_cmds.append(f"M{fmt1(px)} {fmt1(yy)}h{fmt1(pw)}")
        if show_left_y:
            t_cmds.append(f"M{fmt1(px)} {fmt1(yy)}h-3.5")
            out.append(f'<text x="{fmt1(px - 6.0)}" y="{fmt1(yy + 3.0)}" class="tkr">{pct:g}%</text>')
        if show_right_y:
            t_cmds.append(f"M{fmt1(px + pw)} {fmt1(yy)}h3.5")
            out.append(f'<text x="{fmt1(px + pw + 6.0)}" y="{fmt1(yy + 3.0)}" class="tkl">{int(round(n_total * k / y_steps)):,}</text>')

    for tk in x_ticks_ms:
        xx = x_of(tk)
        h_cmds.append(f"M{fmt1(xx)} {fmt1(py)}v{fmt1(ph)}")
        t_cmds.append(f"M{fmt1(xx)} {fmt1(py + ph)}v3.5")
        lbl = f"{tk:g}ms" if tk < 1000.0 else f"{tk / 1000.0:g}s"
        out.append(f'<text x="{fmt1(xx)}" y="{fmt1(py + ph + 12.0)}" class="tk">{lbl}</text>')

    out.append(f'<path d="{"".join(h_cmds)}" class="g"/>')
    out.append(f'<path d="{"".join(t_cmds)}" class="tx"/>')
    out.append(f'<path d="M{fmt1(px)} {fmt1(py)}v{fmt1(ph)}h{fmt1(pw)}M{fmt1(px + pw)} {fmt1(py)}v{fmt1(ph)}" class="ax"/>')

    if show_timeout_line:
        x_to = x_of(t_max_ms)
        out.append(f'<path d="M{fmt1(x_to)} {fmt1(py)}v{fmt1(ph)}" class="to"/>')
        out.append(
            f'<text x="{fmt1(x_to - 4.0)}" y="{fmt1(py + 14.0)}" class="tol" '
            f'transform="rotate(-90 {fmt1(x_to - 4.0)} {fmt1(py + 14.0)})">{xml_escape(f"timeout ({t_max_ms / 1000.0:g}s)")}</text>'
        )

    out.append(f'<text x="{fmt1(px + pw / 2.0)}" y="{fmt1(py + ph + 23.5)}" class="al">{xml_escape(x_label)}</text>')
    if show_left_y:
        cy = py + ph / 2.0
        out.append(f'<text x="14" y="{fmt1(cy)}" class="al" transform="rotate(-90 14 {fmt1(cy)})">{xml_escape(left_y_label)}</text>')
    if show_right_y:
        cy, rx = py + ph / 2.0, px + pw + 50.0
        out.append(f'<text x="{fmt1(rx)}" y="{fmt1(cy)}" class="al" transform="rotate(-90 {fmt1(rx)} {fmt1(cy)})">{xml_escape(right_y_label)}</text>')

    ordered_draw = sorted(
        enumerate(keys),
        key=lambda item: style_for_key(item[1], item[0], style_table, label_overrides)["zorder"],
    )
    for idx, key in ordered_draw:
        st = style_for_key(key, idx, style_table, label_overrides)
        stats = summary.get(key)
        if not stats or not stats["times_ms"]:
            continue
        pts = build_step_pixel_points(stats["times_ms"], n_total, t_min_ms, t_max_ms, px, py, pw, ph)
        d_str, _ = decimate_step_polyline(pts, target_vertices, max_vertices, rdp_eps)
        if not d_str:
            continue
        cls = curve_css_map[(str(st["color"]), str(st["dash"]), str(st["width"]))]
        out.append(
            f'<path data-survival-curve="1" data-panel="{xml_escape(panel_id)}" '
            f'data-solver="{xml_escape(key)}" d="{d_str}" class="{cls}"/>'
        )
        out.append(f'<circle cx="{fmt1(pts[-1][0])}" cy="{fmt1(pts[-1][1])}" r="2" fill="{st["color"]}"/>')

    leg_lines: list[tuple[str, dict[str, Any]]] = []
    for idx, key in enumerate(keys):
        st = style_for_key(key, idx, style_table, label_overrides)
        stats = summary.get(key)
        if not stats:
            continue
        if legend_mode == "solver":
            tail = "ref" if key == stats["ref"] else (
                f"{stats['w_gm']:.2f}x W-GM / {stats['w_am']:.2f}x W-AM"
                if (stats["w_gm"] is not None and stats["w_am"] is not None) else "W-GM n/a / W-AM n/a"
            )
            txt = f"{st['label']}: {stats['pct']:.1f}% ({stats['solved']:,}/{stats['n_total']:,}) | PAR-2 {stats['par2_s']:.2f}s | {tail}"
        else:
            med_txt = f"{stats['median_ms']:.2f}ms" if stats.get("median_ms") is not None else "n/a"
            tp_txt = f"{stats['throughput_mb_per_s']:.1f} MB/s" if stats.get("throughput_mb_per_s") is not None else "n/a MB/s"
            tail = "ref" if key == stats["ref"] else (
                f"{stats['w_gm']:.2f}x W-GM (1ms) / {stats['w_am']:.2f}x W-AM vs C0"
                if (stats["w_gm"] is not None and stats["w_am"] is not None) else "W-GM (1ms) n/a / W-AM n/a"
            )
            txt = f"{st['label']}: verified {stats['verified']:,} | med {med_txt} | {tp_txt} | {tail}"
        leg_lines.append((txt, st))

    if leg_lines:
        row_h = 11.2
        max_chars = max(len(t) for t, _ in leg_lines)
        box_w = min(pw - 8.0, max(205.0, max_chars * 3.35 + 24.0))
        box_h = 6.0 + row_h * len(leg_lines)
        lx, ly = px + pw - box_w - 4.0, py + ph - box_h - 4.0
        out.append(f'<rect x="{fmt1(lx)}" y="{fmt1(ly)}" width="{fmt1(box_w)}" height="{fmt1(box_h)}" rx="2.5" class="lb"/>')
        for idx, (txt, st) in enumerate(leg_lines):
            ry = ly + 10.5 + idx * row_h
            cls = curve_css_map[(str(st["color"]), str(st["dash"]), str(st["width"]))]
            out.append(f'<path d="M{fmt1(lx + 5.0)} {fmt1(ry - 2.6)}h14" class="{cls}"/>')
            out.append(f'<text x="{fmt1(lx + 22.0)}" y="{fmt1(ry)}" class="lg">{xml_escape(txt)}</text>')


def render_dual_arch_svg(
    dataset: dict[str, Any],
    *,
    ref_solver: str | None = None,
    ref_checker: str | None = None,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
    checker_gm_floor_ms: float = CHECKER_GM_FLOOR_MS,
    solver_labels: dict[str, str] | None = None,
    title_prefix: str | None = None,
    target_vertices: int = DEFAULT_TARGET_VERTICES,
    max_vertices: int = DEFAULT_MAX_VERTICES,
    rdp_eps: float | None = None,
) -> tuple[str, dict[str, Any]]:
    """Render deterministic `< 40 KB` 2x2 dual-arch solver & verified-checker survival SVG."""
    if max_vertices > DEFAULT_MAX_VERTICES:
        raise ValueError(f"max_vertices must be <= {DEFAULT_MAX_VERTICES}, got {max_vertices}")

    x64_rows, arm64_rows = dataset.get("x64_rows") or [], dataset.get("arm64_rows") or []
    x64_sols, arm64_sols = dataset.get("x64_solvers") or [], dataset.get("arm64_solvers") or []
    x64_chk, arm64_chk = dataset.get("x64_checker_rows") or [], dataset.get("arm64_checker_rows") or []
    x64_chks, arm64_chks = dataset.get("x64_checkers") or [], dataset.get("arm64_checkers") or []

    timeout_s = float(dataset.get("timeout_s") or DEFAULT_TIMEOUT_S)
    checker_max_ms = float(dataset.get("checker_max_ms") or DEFAULT_CHECKER_MAX_MS)
    commit = str(dataset.get("commit") or "")
    suite = str(dataset.get("suite") or "Sundance Archive")
    x64_cpu = sanitize_cpu_label(dataset.get("x64_cpu"), "x64")
    arm64_cpu = sanitize_cpu_label(dataset.get("arm64_cpu"), "arm64")

    arch_panels = [a for a, r, s in (("x64", x64_rows, x64_sols), ("arm64", arm64_rows, arm64_sols)) if r and s]
    if not arch_panels:
        raise ValueError("No solver benchmark rows available to render")

    dual = len(arch_panels) == 2
    width, height = (960 if dual else 560), 620

    sol_summaries: dict[str, dict[str, dict[str, Any]]] = {}
    chk_summaries: dict[str, dict[str, dict[str, Any]]] = {}
    curve_css_map: dict[tuple[str, str, str], str] = {}
    curve_css_rules: list[str] = []

    def register_styles(keys: Sequence[str], table: dict[str, dict[str, Any]]) -> None:
        for idx, k in enumerate(keys):
            st = style_for_key(k, idx, table, solver_labels)
            ck = (str(st["color"]), str(st["dash"]), str(st["width"]))
            if ck not in curve_css_map:
                cname = f"c{len(curve_css_map)}"
                curve_css_map[ck] = cname
                dash_css = f";stroke-dasharray:{ck[1]}" if ck[1] else ""
                curve_css_rules.append(f".{cname}{{fill:none;stroke:{ck[0]};stroke-width:{ck[2]}{dash_css}}}")

    for arch_k in arch_panels:
        rows = x64_rows if arch_k == "x64" else arm64_rows
        sols = x64_sols if arch_k == "x64" else arm64_sols
        crows = x64_chk if arch_k == "x64" else arm64_chk
        chks = x64_chks if arch_k == "x64" else arm64_chks
        sol_summaries[arch_k] = compute_solver_summary(rows, sols, timeout_s, ref_solver=ref_solver, gm_floor_ms=gm_floor_ms)
        register_styles(sols, CANONICAL_SOLVER_STYLES)
        if crows and chks:
            chk_summaries[arch_k] = compute_checker_summary(
                crows, chks, checker_max_ms, ref_checker=ref_checker, gm_floor_ms=checker_gm_floor_ms
            )
            register_styles(chks, CANONICAL_CHECKER_STYLES)
        else:
            chk_summaries[arch_k] = {}

    eff_title = title_prefix or "Sundance Dual-Arch SMT & Verified-Checker Survival"
    validate_style_text(eff_title, "title")
    validate_style_text(suite, "suite")
    n_counts = [len(x64_rows) if a == "x64" else len(arm64_rows) for a in arch_panels]
    n_lbl = f"N = {n_counts[0]:,}" if len(set(n_counts)) == 1 else "N = " + " / ".join(f"{c:,}" for c in n_counts)
    main_title = f"{eff_title} — {suite} ({n_lbl}" + (f", commit {commit})" if commit else ")")

    footer = str(dataset.get("proof_summary_line") or "").strip()
    if not footer:
        fb = _fallback_4stage_from_rows(x64_rows, arm64_rows, x64_chk, arm64_chk)
        footer = _format_proof_summary_line({}, {"contradiction_count": 0, "invalid_model_count": 0, "invalid_cert_count": 0}, fb)
    validate_style_text(footer, "footer")

    sol_max_ms = max(10.0, timeout_s * 1000.0)
    sol_ticks = [t for t in (1.0, 10.0, 100.0, 1000.0, 10000.0) if t <= sol_max_ms * 0.55]
    if all(abs(t - sol_max_ms) / sol_max_ms > 0.05 for t in sol_ticks):
        sol_ticks.append(sol_max_ms)

    chk_ticks = [0.05]
    e = -1
    while 10.0 ** e <= checker_max_ms * 1.001:
        chk_ticks.append(10.0 ** e)
        e += 1

    base_css = (
        "*{stroke-linejoin:round;stroke-linecap:butt}"
        ".pnl{fill:#fafafa;stroke:#cbd5e1;stroke-width:0.8}"
        ".g{fill:none;stroke:#e2e8f0;stroke-width:0.7}.tx{fill:none;stroke:#475569;stroke-width:0.8}"
        ".ax{fill:none;stroke:#64748b;stroke-width:0.9}"
        ".to{fill:none;stroke:#94a3b8;stroke-width:1.1;stroke-dasharray:2,2}"
        ".lb{fill:#ffffff;fill-opacity:0.94;stroke:#cbd5e1;stroke-width:0.7}"
        ".tl{font-size:13.5px;font-weight:700;text-anchor:middle;fill:#0f172a}"
        ".pt{font-size:11px;font-weight:700;text-anchor:middle;fill:#1e293b}"
        ".al{font-size:9px;text-anchor:middle;fill:#334155}"
        ".tk{font-size:8px;text-anchor:middle;fill:#334155}"
        ".tkl{font-size:8px;text-anchor:start;fill:#334155}.tkr{font-size:8px;text-anchor:end;fill:#334155}"
        ".tol{font-size:8px;text-anchor:end;fill:#64748b}.lg{font-size:6.1px;text-anchor:start;fill:#0f172a}"
        ".ft{font-size:9.2px;font-weight:600;text-anchor:middle;fill:#0f172a}"
    ) + "".join(curve_css_rules)

    def _build_svg(tgt_v: int, max_v: int) -> str:
        out = [
            f'<svg xmlns="{SVG_NS}" viewBox="0 0 {width} {height}" width="{width}" height="{height}" '
            f'font-family="DejaVu Sans, Arial, sans-serif">',
            f'<style type="text/css">{base_css}</style>',
            '<rect width="100%" height="100%" fill="#ffffff"/>',
            f'<text x="{fmt1(width / 2.0)}" y="22" class="tl">{xml_escape(main_title)}</text>',
        ]
        x_positions, pw = ([54.0, 508.0], 392.0) if dual else ([58.0], 442.0)
        for idx, arch_k in enumerate(arch_panels):
            px = x_positions[idx]
            rows = x64_rows if arch_k == "x64" else arm64_rows
            sols = x64_sols if arch_k == "x64" else arm64_sols
            crows = x64_chk if arch_k == "x64" else arm64_chk
            chks = x64_chks if arch_k == "x64" else arm64_chks
            cpu_lbl = x64_cpu if arch_k == "x64" else arm64_cpu
            arch_prefix = "x86-64" if arch_k == "x64" else "AArch64"
            common_kw = dict(
                show_left_y=(idx == 0), show_right_y=(idx == len(arch_panels) - 1),
                max_vertices=max_v, rdp_eps=rdp_eps, curve_css_map=curve_css_map, label_overrides=solver_labels,
            )
            _render_single_panel(
                out, px, 52.0, pw, 250.0, panel_id=f"solver_{arch_k}",
                title=f"{arch_prefix} — {cpu_lbl} (N = {len(rows):,})", keys=sols,
                summary=sol_summaries[arch_k], style_table=CANONICAL_SOLVER_STYLES,
                n_total=len(rows), t_min_ms=SOLVER_X_MIN_MS, t_max_ms=sol_max_ms,
                x_ticks_ms=sol_ticks, x_label="Wall solve time (log scale)", y_steps=5,
                left_y_label="% of instances solved", right_y_label="Instances solved",
                show_timeout_line=True, legend_mode="solver", target_vertices=tgt_v, **common_kw,
            )
            _render_single_panel(
                out, px, 348.0, pw, 200.0, panel_id=f"checker_{arch_k}",
                title=f"{arch_prefix} Verified Checker (N_cert = {len(crows):,} UNSAT proofs)", keys=chks,
                summary=chk_summaries[arch_k], style_table=CANONICAL_CHECKER_STYLES,
                n_total=max(1, len(crows)), t_min_ms=CHECKER_X_MIN_MS, t_max_ms=checker_max_ms,
                x_ticks_ms=chk_ticks, x_label="Verified CheckCoreExt time (log scale)", y_steps=4,
                left_y_label="% UNSAT certs verified", right_y_label="Certs verified",
                show_timeout_line=False, legend_mode="checker", target_vertices=min(tgt_v, 140), **common_kw,
            )
        out.append(f'<text x="{fmt1(width / 2.0)}" y="598" class="ft">{xml_escape(footer)}</text>')
        out.append("</svg>\n")
        return "\n".join(out)

    cur_target, cur_max = min(target_vertices, max_vertices), max_vertices
    while True:
        svg_text = _build_svg(cur_target, cur_max)
        if len(svg_text.encode("utf-8")) <= MAX_SVG_BYTES or cur_target <= 20:
            break
        cur_target = max(20, int(cur_target * 0.75))
        cur_max = min(cur_max, max(24, int(cur_target * 1.25)))

    return svg_text, validate_svg_document(svg_text, max_vertices=max_vertices)


# --- Compact Split `< 1 MB` `.csv.xz` Exporter & Loader ---


def _encode_csv_xz(header_lines: Sequence[str], cols: Sequence[str], rows: Sequence[Sequence[str]]) -> bytes:
    buf = io.StringIO()
    for hl in header_lines:
        validate_style_text(hl, "CSV header")
        buf.write(hl + "\n")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(cols)
    writer.writerows(rows)
    return lzma.compress(buf.getvalue().encode("utf-8"), preset=9, check=lzma.CHECK_CRC64)


def _write_maybe_sharded_csv_xz(
    out_dir: Path, stem: str, header_lines: Sequence[str], cols: Sequence[str], rows: list[list[str]]
) -> list[dict[str, Any]]:
    xz_bytes = _encode_csv_xz(header_lines, cols, rows)
    if len(xz_bytes) > MAX_DATASET_BYTES and len(rows) > 1:
        rows_sorted = sorted(rows, key=lambda r: (asb.canonicalize_theory(r[1]), r[1], r[2], r[3] if len(r) > 3 else ""))
        xz_sorted = _encode_csv_xz(header_lines, cols, rows_sorted)
        if len(xz_sorted) <= MAX_DATASET_BYTES:
            rows, xz_bytes = rows_sorted, xz_sorted

    if len(xz_bytes) <= MAX_DATASET_BYTES:
        fname = f"{stem}.csv.xz"
        (out_dir / fname).write_bytes(xz_bytes)
        return [{"file": fname, "bytes": len(xz_bytes), "sha256": hashlib.sha256(xz_bytes).hexdigest(), "rows": len(rows)}]

    n_parts = max(2, math.ceil(len(xz_bytes) / (MAX_DATASET_BYTES * 0.85)))
    while True:
        chunk_sz = math.ceil(len(rows) / n_parts)
        shards: list[tuple[str, bytes, int]] = []
        oversized = False
        for idx in range(n_parts):
            sub = rows[idx * chunk_sz : (idx + 1) * chunk_sz]
            if not sub:
                continue
            b = _encode_csv_xz(header_lines, cols, sub)
            if len(b) > MAX_DATASET_BYTES:
                oversized = True
                break
            shards.append((f"{stem}_part{idx + 1}.csv.xz", b, len(sub)))
        if not oversized:
            out_meta: list[dict[str, Any]] = []
            for fname, b, cnt in shards:
                (out_dir / fname).write_bytes(b)
                out_meta.append({"file": fname, "bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(), "rows": cnt})
            return out_meta
        n_parts += 1


def export_split_datasets(
    out_dir: Path,
    dataset: dict[str, Any],
    *,
    run_tag: str = "sundance_dual_arch",
    commit: str = "",
    suite: str = "",
    x64_cpu: str = DEFAULT_X64_CPU,
    arm64_cpu: str = DEFAULT_ARM64_CPU,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
    checker_gm_floor_ms: float = CHECKER_GM_FLOOR_MS,
    ref_solver: str | None = None,
    ref_checker: str | None = None,
) -> tuple[list[Path], list[Path], Path, dict[str, Any]]:
    """Export split `< 1 MB` `sha12`-keyed solver & checker `.csv.xz` files + `manifest.json`."""
    x64_cpu = sanitize_cpu_label(x64_cpu, "x64")
    arm64_cpu = sanitize_cpu_label(arm64_cpu, "arm64")
    eff_suite = suite or str(dataset.get("suite") or "Sundance Archive")
    eff_commit = commit or str(dataset.get("commit") or "")
    validate_style_text(run_tag, "run_tag")
    validate_style_text(eff_suite, "suite")
    if eff_commit:
        validate_style_text(eff_commit, "commit")

    x64_rows, arm64_rows = dataset.get("x64_rows") or [], dataset.get("arm64_rows") or []
    x64_sols, arm64_sols = dataset.get("x64_solvers") or [], dataset.get("arm64_solvers") or []
    x64_chk, arm64_chk = dataset.get("x64_checker_rows") or [], dataset.get("arm64_checker_rows") or []
    x64_chks, arm64_chks = dataset.get("x64_checkers") or [], dataset.get("arm64_checkers") or []
    timeout_s = float(dataset.get("timeout_s") or DEFAULT_TIMEOUT_S)
    checker_max_ms = float(dataset.get("checker_max_ms") or DEFAULT_CHECKER_MAX_MS)
    footer = str(dataset.get("proof_summary_line") or "")

    sol_by_id: dict[str, dict[str, Any]] = {}
    ordered_sol_ids: list[str] = []
    for arch_k, rows in (("x64", x64_rows), ("arm64", arm64_rows)):
        for row in rows:
            rid = row["id"]
            if rid not in sol_by_id:
                sol_by_id[rid] = {"logic": row.get("logic") or row.get("theory") or "Unknown", "verdict": row.get("verdict") or "unknown", "x64": {}, "arm64": {}}
                ordered_sol_ids.append(rid)
            elif sol_by_id[rid]["verdict"] == "unknown" and row.get("verdict") in ("sat", "unsat"):
                sol_by_id[rid]["verdict"] = row["verdict"]
            sol_by_id[rid][arch_k] = dict(row["times_ms"])

    chk_by_id: dict[str, dict[str, Any]] = {}
    ordered_chk_ids: list[str] = []
    for arch_k, crows in (("x64", x64_chk), ("arm64", arm64_chk)):
        for crow in crows:
            rid = crow["id"]
            if rid not in chk_by_id:
                chk_by_id[rid] = {"logic": crow.get("logic") or crow.get("theory") or "Unknown", "cert_bytes": int(crow.get("cert_bytes") or 0), "x64": {}, "arm64": {}}
                ordered_chk_ids.append(rid)
            else:
                chk_by_id[rid]["cert_bytes"] = max(chk_by_id[rid]["cert_bytes"], int(crow.get("cert_bytes") or 0))
            chk_by_id[rid][arch_k] = dict(crow["times_ms"])

    if not ordered_sol_ids:
        raise ValueError("Cannot export empty Sundance dual-arch dataset")
    sha12_map = assign_unique_sha12([*ordered_sol_ids, *ordered_chk_ids])

    common_hdr = [
        f"# run_tag: {run_tag}", f"# commit: {eff_commit}", f"# suite: {eff_suite}",
        f"# x64_cpu: {x64_cpu}", f"# arm64_cpu: {arm64_cpu}",
    ]
    sol_headers = ["# leanqbe-sundance-dual-arch-solver v1", *common_hdr, f"# timeout_s: {timeout_s:g}", "# time_unit: ms"]
    if footer:
        sol_headers.append(f"# footer: {footer}")
    sol_cols = ["sha12", "logic", "verdict", *(f"x64_{s}_ms" for s in x64_sols), *(f"arm64_{s}_ms" for s in arm64_sols)]

    sol_table: list[list[str]] = []
    logics_seen: set[str] = set()
    theory_counts: dict[str, int] = {}
    for rid in ordered_sol_ids:
        rec = sol_by_id[rid]
        lg = str(rec["logic"])
        logics_seen.add(lg)
        th = asb.canonicalize_theory(lg)
        theory_counts[th] = theory_counts.get(th, 0) + 1
        row_out = [sha12_map[rid], lg, str(rec["verdict"])]
        row_out.extend("" if rec["x64"].get(s) is None else str(max(1, int(round(float(rec["x64"][s]))))) for s in x64_sols)
        row_out.extend("" if rec["arm64"].get(s) is None else str(max(1, int(round(float(rec["arm64"][s]))))) for s in arm64_sols)
        sol_table.append(row_out)

    out_dir.mkdir(parents=True, exist_ok=True)
    sol_shards = _write_maybe_sharded_csv_xz(out_dir, "survival_solver", sol_headers, sol_cols, sol_table)

    chk_shards: list[dict[str, Any]] = []
    if ordered_chk_ids and (x64_chks or arm64_chks):
        chk_headers = ["# leanqbe-sundance-dual-arch-checker v1", *common_hdr, f"# checker_max_ms: {checker_max_ms:g}", "# time_unit: us"]
        chk_cols = ["sha12", "logic", "cert_bytes", *(f"x64_{c}_us" for c in x64_chks), *(f"arm64_{c}_us" for c in arm64_chks)]
        chk_table: list[list[str]] = []
        for rid in ordered_chk_ids:
            crec = chk_by_id[rid]
            vals_x = ["" if crec["x64"].get(c) is None else str(max(1, int(round(float(crec["x64"][c]) * 1000.0)))) for c in x64_chks]
            vals_a = ["" if crec["arm64"].get(c) is None else str(max(1, int(round(float(crec["arm64"][c]) * 1000.0)))) for c in arm64_chks]
            if any(vals_x) or any(vals_a):
                chk_table.append([sha12_map[rid], str(crec["logic"]), str(int(crec["cert_bytes"])), *vals_x, *vals_a])
        if chk_table:
            chk_shards = _write_maybe_sharded_csv_xz(out_dir, "survival_checker", chk_headers, chk_cols, chk_table)

    summary: dict[str, Any] = {"solver": {}, "checker": {}}
    for ak, rows, sols in (("x64", x64_rows, x64_sols), ("arm64", arm64_rows, arm64_sols)):
        if rows and sols:
            st = compute_solver_summary(rows, sols, timeout_s, ref_solver=ref_solver, gm_floor_ms=gm_floor_ms)
            summary["solver"][ak] = {s: {k: v for k, v in d.items() if k != "times_ms"} for s, d in st.items()}
    for ak, crows, chks in (("x64", x64_chk, x64_chks), ("arm64", arm64_chk, arm64_chks)):
        if crows and chks:
            st = compute_checker_summary(crows, chks, checker_max_ms, ref_checker=ref_checker, gm_floor_ms=checker_gm_floor_ms)
            summary["checker"][ak] = {c: {k: v for k, v in d.items() if k != "times_ms"} for c, d in st.items()}

    manifest: dict[str, Any] = {
        "schema": "sundance_dual_arch_manifest_v1",
        "run_tag": run_tag, "commit": eff_commit, "suite": eff_suite, "sha12_unique": True,
        "solver_files": [s["file"] for s in sol_shards],
        "checker_files": [c["file"] for c in chk_shards],
        "solver_file": sol_shards[0]["file"] if len(sol_shards) == 1 else "",
        "checker_file": chk_shards[0]["file"] if len(chk_shards) == 1 else "",
        "solver_shards": sol_shards, "checker_shards": chk_shards,
        "solver_bytes": sum(s["bytes"] for s in sol_shards), "checker_bytes": sum(c["bytes"] for c in chk_shards),
        "row_count": len(ordered_sol_ids), "checker_row_count": sum(c["rows"] for c in chk_shards),
        "logic_count": len(logics_seen), "theory_counts": theory_counts,
        "timeout_s": timeout_s, "checker_max_ms": checker_max_ms,
        "gm_floor_ms": gm_floor_ms, "checker_gm_floor_ms": checker_gm_floor_ms,
        "hosts": {
            **({"x64": {"arch": "x86_64", "cpu_label": x64_cpu}} if x64_rows else {}),
            **({"arm64": {"arch": "aarch64", "cpu_label": arm64_cpu}} if arm64_rows else {}),
        },
        "x64_solvers": x64_sols, "arm64_solvers": arm64_sols,
        "x64_checkers": x64_chks, "arm64_checkers": arm64_chks,
        "proof_summary_line": footer, "summary": summary,
    }
    manifest_str = json.dumps(manifest, indent=2) + "\n"
    validate_style_text(manifest_str, "manifest.json")
    manifest_path = out_dir / "manifest.json"
    manifest_path.write_text(manifest_str, encoding="utf-8")
    return [out_dir / s["file"] for s in sol_shards], [out_dir / c["file"] for c in chk_shards], manifest_path, manifest


def _git_run(repo: Path, args: Sequence[str]) -> bytes:
    proc = subprocess.run(["git", "-C", str(repo), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed (rc={proc.returncode}): {proc.stderr.decode('utf-8', 'replace').strip()}")
    return proc.stdout


def _resolve_split_names(manifest: dict[str, Any] | None, available: Sequence[str]) -> tuple[list[str], list[str]]:
    sol_names: list[str] = []
    chk_names: list[str] = []
    avail_set = set(available)
    if manifest:
        sol_names = [f for f in (manifest.get("solver_files") or ([manifest["solver_file"]] if manifest.get("solver_file") else [])) if f in avail_set]
        chk_names = [f for f in (manifest.get("checker_files") or ([manifest["checker_file"]] if manifest.get("checker_file") else [])) if f in avail_set]
    if not sol_names:
        sol_names = [c for c in available if c == "survival_solver.csv.xz" or c.startswith("survival_solver_part") or c == "survival.csv.xz"]
    if not chk_names:
        chk_names = [c for c in available if c == "survival_checker.csv.xz" or c.startswith("survival_checker_part")]
    return sol_names, chk_names


def _load_split_from_texts(
    solver_texts: Sequence[str],
    checker_texts: Sequence[str],
    manifest: dict[str, Any] | None,
    *,
    timeout_override: float | None,
    checker_max_ms_override: float | None,
    global_map: dict[str, str],
    arch_map: dict[str, dict[str, str]],
) -> dict[str, Any]:
    ds = _merge_arch_datasets([
        parse_solver_csv_text(txt, timeout_override=timeout_override, global_map=global_map, arch_map=arch_map)
        for txt in solver_texts
    ])
    for txt in checker_texts:
        ds = _merge_checker_into_dataset(
            ds,
            parse_checker_csv_text(txt, checker_max_ms_override=checker_max_ms_override, global_map=global_map, arch_map=arch_map),
        )
    if manifest:
        hosts = manifest.get("hosts") or {}
        if hosts.get("x64", {}).get("cpu_label"):
            ds["x64_cpu"] = sanitize_cpu_label(hosts["x64"]["cpu_label"], "x64")
        if hosts.get("arm64", {}).get("cpu_label"):
            ds["arm64_cpu"] = sanitize_cpu_label(hosts["arm64"]["cpu_label"], "arm64")
        for fld in ("commit", "suite", "proof_summary_line"):
            if not ds.get(fld) and manifest.get(fld):
                ds[fld] = str(manifest[fld])
        if timeout_override is None and manifest.get("timeout_s"):
            ds["timeout_s"] = float(manifest["timeout_s"])
        if checker_max_ms_override is None and manifest.get("checker_max_ms"):
            ds["checker_max_ms"] = float(manifest["checker_max_ms"])
    return ds


def load_from_results_dir(
    results_dir: Path,
    *,
    timeout_override: float | None = None,
    checker_max_ms_override: float | None = None,
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Load split `survival_solver.csv.xz` + `survival_checker.csv.xz` (or shards) from a dir."""
    if not results_dir.is_dir():
        raise FileNotFoundError(f"Results directory does not exist: {results_dir}")
    mf_path = results_dir / "manifest.json"
    manifest = json.loads(mf_path.read_text(encoding="utf-8")) if mf_path.is_file() else None
    available = sorted(p.name for p in results_dir.iterdir() if p.is_file())
    sol_names, chk_names = _resolve_split_names(manifest, available)
    if not sol_names:
        raise FileNotFoundError(f"No survival_solver.csv.xz or survival.csv.xz found in {results_dir}")
    return _load_split_from_texts(
        [_open_text_maybe_xz(results_dir / f) for f in sol_names],
        [_open_text_maybe_xz(results_dir / f) for f in chk_names],
        manifest,
        timeout_override=timeout_override, checker_max_ms_override=checker_max_ms_override,
        global_map=global_map or {}, arch_map=arch_map or {"x64": {}, "arm64": {}},
    )


def load_from_git_ref(
    git_ref: str,
    git_path: str,
    git_repo: Path,
    *,
    timeout_override: float | None = None,
    checker_max_ms_override: float | None = None,
    global_map: dict[str, str] | None = None,
    arch_map: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Load split dataset directly from `<git_ref>:<git_path>` via `git show`."""
    rel = git_path.strip().lstrip("./").rstrip("/")
    gmap = global_map or {}
    amap = arch_map or {"x64": {}, "arm64": {}}
    if rel.endswith((".csv", ".csv.xz")):
        raw = _git_run(git_repo, ["show", f"{git_ref}:{rel}"])
        return _load_split_from_texts(
            [_decode_maybe_xz_bytes(raw, rel)], [], None,
            timeout_override=timeout_override, checker_max_ms_override=checker_max_ms_override,
            global_map=gmap, arch_map=amap,
        )
    manifest: dict[str, Any] | None = None
    try:
        manifest = json.loads(_git_run(git_repo, ["show", f"{git_ref}:{rel}/manifest.json"]).decode("utf-8"))
    except RuntimeError:
        manifest = None
    tree_out = _git_run(git_repo, ["ls-tree", "--name-only", f"{git_ref}:{rel}"]).decode("utf-8")
    sol_names, chk_names = _resolve_split_names(manifest, [ln.strip() for ln in tree_out.splitlines() if ln.strip()])
    if not sol_names:
        raise FileNotFoundError(f"No solver dataset found at {git_ref}:{rel}")
    return _load_split_from_texts(
        [_decode_maybe_xz_bytes(_git_run(git_repo, ["show", f"{git_ref}:{rel}/{n}"]), n) for n in sol_names],
        [_decode_maybe_xz_bytes(_git_run(git_repo, ["show", f"{git_ref}:{rel}/{n}"]), n) for n in chk_names],
        manifest,
        timeout_override=timeout_override, checker_max_ms_override=checker_max_ms_override,
        global_map=gmap, arch_map=amap,
    )


# --- Synthetic 73,581-Instance Stress Dataset & Invariant Verification ---


def build_synthetic_73k_dataset(n_instances: int = 73581, timeout_s: float = 15.0) -> dict[str, Any]:
    """Build deterministic `N`-instance (default `73,581`) dual-arch solver + checker dataset."""
    solvers = list(CANONICAL_SOLVER_ORDER)
    checkers = ["sun_chk_qbe", "sun_chk_c0"]
    speed_factors = {
        "sun_qbe": 0.90,
        "sun_qbe_cert": 1.04,
        "sun_c0": 1.00,
        "sundance_upstream": 1.18,
        "cvc5": 1.40,
        "z3": 1.28,
        "bitwuzla": 1.15,
    }
    x64_rows: list[dict[str, Any]] = []
    arm64_rows: list[dict[str, Any]] = []
    x64_chk_rows: list[dict[str, Any]] = []
    arm64_chk_rows: list[dict[str, Any]] = []

    timeout_ms = timeout_s * 1000.0
    n_logics = len(ALL_41_SMT_LOGICS)
    for i in range(n_instances):
        lg = ALL_41_SMT_LOGICS[i % n_logics]
        th = asb.canonicalize_theory(lg)
        verdict = "unsat" if (i % 2 == 0) else "sat"
        base_ms = 0.35 * ((i % 97) + 1) * (1.0 + ((i // 97) % 13) * 0.65)
        rid = f"smtlib_{lg}_{i:06d}_synth_benchmark_instance_padding"

        tx: dict[str, float] = {}
        ta: dict[str, float] = {}
        for s_idx, sol in enumerate(solvers):
            if (i + s_idx * 5) % 19 == 0:
                continue
            if sol == "bitwuzla" and "BV" not in lg and "FP" not in lg:
                continue
            if sol == "sundance_upstream" and th in ("QF_BV", "QF_Array", "Quant", "Other"):
                continue
            if sol.startswith("sun_") and th in ("Quant", "Other") and (i % 3 != 0):
                continue
            t_x = round(min(timeout_ms - 5.0, base_ms * speed_factors[sol]), 3)
            tx[sol] = t_x
            ta[sol] = round(min(timeout_ms - 5.0, t_x * 1.12), 3)
        x64_rows.append({"id": rid, "logic": lg, "theory": th, "verdict": verdict, "times_ms": tx})
        arm64_rows.append({"id": rid, "logic": lg, "theory": th, "verdict": verdict, "times_ms": ta})

        if verdict == "unsat" and "sun_qbe" in tx:
            cb = 512 + (i % 256) * 64
            q64 = round(max(0.06, min(950.0, 0.08 + base_ms * 0.042)), 3)
            c64 = round(max(0.05, min(950.0, q64 * 0.92)), 3)
            x64_chk_rows.append({"id": rid, "logic": lg, "theory": th, "cert_bytes": cb, "times_ms": {"sun_chk_qbe": q64, "sun_chk_c0": c64}})
            arm64_chk_rows.append({"id": rid, "logic": lg, "theory": th, "cert_bytes": cb, "times_ms": {"sun_chk_qbe": round(max(0.06, min(950.0, q64 * 1.09)), 3), "sun_chk_c0": round(max(0.05, min(950.0, c64 * 1.07)), 3)}})

    fb = _fallback_4stage_from_rows(x64_rows, arm64_rows, x64_chk_rows, arm64_chk_rows)
    return {
        "x64_rows": x64_rows, "arm64_rows": arm64_rows, "x64_solvers": solvers, "arm64_solvers": solvers,
        "x64_checker_rows": x64_chk_rows, "arm64_checker_rows": arm64_chk_rows,
        "x64_checkers": checkers, "arm64_checkers": checkers,
        "timeout_s": timeout_s, "checker_max_ms": DEFAULT_CHECKER_MAX_MS,
        "commit": "synth73k", "suite": "Sundance 41-Logic Archive",
        "x64_cpu": DEFAULT_X64_CPU, "arm64_cpu": DEFAULT_ARM64_CPU,
        "proof_summary_line": _format_proof_summary_line({}, {"contradiction_count": 0, "invalid_model_count": 0, "invalid_cert_count": 0}, fb),
    }


def verify_plot_invariants(
    dataset: dict[str, Any],
    *,
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS,
    checker_gm_floor_ms: float = CHECKER_GM_FLOOR_MS,
    target_vertices: int = DEFAULT_TARGET_VERTICES,
    max_vertices: int = DEFAULT_MAX_VERTICES,
) -> tuple[str, dict[str, Any]]:
    """Verify `< 40 KB` SVG, determinism, explicit `W-GM`/`W-AM`, and `< 1 MB` split export."""
    kw = dict(gm_floor_ms=gm_floor_ms, checker_gm_floor_ms=checker_gm_floor_ms, target_vertices=target_vertices, max_vertices=max_vertices)
    svg1, m1 = render_dual_arch_svg(dataset, **kw)
    svg2, _ = render_dual_arch_svg(dataset, **kw)
    if svg1 != svg2:
        raise AssertionError("Non-deterministic SVG output across identical renders")
    if "W-GM" not in svg1 or "W-AM" not in svg1:
        raise AssertionError("SVG missing explicit W-GM or W-AM label")

    with tempfile.TemporaryDirectory() as td:
        sol_paths, chk_paths, _, mf = export_split_datasets(Path(td), dataset, gm_floor_ms=gm_floor_ms, checker_gm_floor_ms=checker_gm_floor_ms)
        for p in [*sol_paths, *chk_paths]:
            if p.stat().st_size > MAX_DATASET_BYTES:
                raise AssertionError(f"Exported file {p.name} exceeds 1 MB cap: {p.stat().st_size} B")
        rt_svg, _ = render_dual_arch_svg(load_from_results_dir(Path(td)), **kw)
        validate_svg_document(rt_svg, max_vertices=max_vertices)

    return svg1, {
        "invariants_ok": True, "deterministic": True,
        "solver_bytes": mf["solver_bytes"], "checker_bytes": mf["checker_bytes"],
        "solver_files": mf["solver_files"], "checker_files": mf["checker_files"],
        "row_count": mf["row_count"], "checker_row_count": mf["checker_row_count"], "logic_count": mf["logic_count"],
        **m1,
    }


# --- CLI Entrypoints ---


def _filter_keys(present: list[str], requested: Sequence[str] | None) -> list[str]:
    if not requested:
        return present
    kept = [k for k in requested if k in present]
    if not kept:
        raise ValueError(f"Requested solvers {requested} not found in available {present}")
    return kept


def _add_input_args(ap: argparse.ArgumentParser) -> None:
    ap.add_argument("--jsonl", nargs="+", type=Path, default=None, help="Multi-arch sundance_bench_v1 JSONL(.xz) file(s).")
    ap.add_argument("--x64", nargs="+", type=Path, default=None, help="x86-64 `.jsonl(.xz)` or `.csv(.xz)` file(s).")
    ap.add_argument("--arm64", nargs="+", type=Path, default=None, help="AArch64 `.jsonl(.xz)` or `.csv(.xz)` file(s).")
    ap.add_argument("--csv", type=Path, default=None, help="Combined solver `.csv` or `.csv.xz`.")
    ap.add_argument("--solver-csv", type=Path, default=None, help="Split solver `.csv` or `.csv.xz`.")
    ap.add_argument("--checker-csv", type=Path, default=None, help="Split checker `.csv` or `.csv.xz`.")
    ap.add_argument("--solvers", nargs="+", default=None, help="Ordered subset of solver stems to include.")
    ap.add_argument("--solver-map", nargs="+", default=None, help="Optional solver rename mappings (`raw=canonical`).")
    ap.add_argument("--solver-label", nargs="+", default=None, help="Optional label overrides (`key=Display Label`).")
    ap.add_argument("--commit", default=None, help="Short commit SHA.")
    ap.add_argument("--suite", default=None, help="Suite title label.")
    ap.add_argument("--x64-cpu", default=None, help=f"x86-64 CPU label (default: {DEFAULT_X64_CPU!r}).")
    ap.add_argument("--arm64-cpu", default=None, help=f"AArch64 CPU label (default: {DEFAULT_ARM64_CPU!r}).")
    ap.add_argument("--timeout", type=float, default=None, help="Wall timeout in seconds.")
    ap.add_argument("--checker-max-ms", type=float, default=None, help="Checker upper x-bound in ms (default: 1000).")
    ap.add_argument("--gm-floor-ms", type=float, default=DEFAULT_GM_FLOOR_MS, help="Solver W-GM floor in ms.")
    ap.add_argument("--checker-gm-floor-ms", type=float, default=CHECKER_GM_FLOOR_MS, help="Checker W-GM floor in ms.")
    ap.add_argument("--ref", default=None, help="Reference solver for W-GM/W-AM (default: sun_c0, else cvc5).")
    ap.add_argument("--ref-checker", default=None, help="Reference checker (default: sun_chk_c0).")


def _load_mixed_paths(
    tagged_paths: Sequence[tuple[Path, str | None]],
    *,
    timeout_override: float | None,
    checker_max_ms_override: float | None,
    global_map: dict[str, str],
    arch_map: dict[str, dict[str, str]],
) -> dict[str, Any]:
    jsonl_recs: list[dict[str, Any]] = []
    csv_parts: list[dict[str, Any]] = []
    for p, arch_hint in tagged_paths:
        if not p.is_file():
            raise FileNotFoundError(f"Missing input file: {p}")
        if p.name.lower().endswith((".jsonl", ".jsonl.xz")):
            recs = asb.load_jsonl_records([p])
            if arch_hint:
                for r in recs:
                    r.setdefault("arch", "aarch64" if arch_hint == "arm64" else "x86_64")
            jsonl_recs.extend(recs)
        else:
            csv_parts.append(parse_solver_csv_text(_open_text_maybe_xz(p), timeout_override=timeout_override, global_map=global_map, arch_map=arch_map))
    parts: list[dict[str, Any]] = []
    if jsonl_recs:
        parts.append(records_to_dual_dataset(jsonl_recs, timeout_override=timeout_override, checker_max_ms_override=checker_max_ms_override, global_map=global_map, arch_map=arch_map))
    parts.extend(csv_parts)
    return _merge_arch_datasets(parts)


def _load_dataset_from_args(args: argparse.Namespace) -> dict[str, Any]:
    for flag, val in (
        ("--x64-cpu", args.x64_cpu), ("--arm64-cpu", args.arm64_cpu), ("--suite", args.suite),
        ("--commit", args.commit), ("--title", getattr(args, "title", None)), ("--run-tag", getattr(args, "run_tag", None)),
    ):
        if val:
            validate_style_text(val, context=flag)

    global_map, arch_map = parse_solver_map(args.solver_map)
    has_git, has_dir = getattr(args, "git_path", None) is not None, getattr(args, "results_dir", None) is not None
    has_jsonl, has_arch = bool(args.jsonl), bool(args.x64 or args.arm64)
    has_csv = (args.csv is not None) or (args.solver_csv is not None)

    modes = sum([has_git, has_dir, has_jsonl, has_arch, has_csv])
    if modes > 1:
        raise ValueError("Input sources --results-dir, --git-path, --jsonl, --x64/--arm64, and --csv are mutually exclusive")
    if modes == 0:
        if getattr(args, "check_invariants", False):
            return build_synthetic_73k_dataset()
        raise ValueError("Provide --results-dir, --git-path, --jsonl, --x64/--arm64, --csv, or --check-invariants")

    common_kw = dict(timeout_override=args.timeout, checker_max_ms_override=args.checker_max_ms, global_map=global_map, arch_map=arch_map)
    if has_git:
        ds = load_from_git_ref(args.git_ref, args.git_path, args.git_repo, **common_kw)
    elif has_dir:
        ds = load_from_results_dir(args.results_dir, **common_kw)
    elif has_jsonl:
        ds = _load_mixed_paths([(p, None) for p in args.jsonl], **common_kw)
    elif has_arch:
        tagged = [(p, "x64") for p in (args.x64 or ())] + [(p, "arm64") for p in (args.arm64 or ())]
        ds = _load_mixed_paths(tagged, **common_kw)
    else:
        sol_p = args.solver_csv or args.csv
        if not sol_p.is_file():
            raise FileNotFoundError(f"Missing CSV file: {sol_p}")
        ds = parse_solver_csv_text(_open_text_maybe_xz(sol_p), timeout_override=args.timeout, global_map=global_map, arch_map=arch_map)
        if args.checker_csv is not None:
            if not args.checker_csv.is_file():
                raise FileNotFoundError(f"Missing checker CSV file: {args.checker_csv}")
            ds = _merge_checker_into_dataset(
                ds,
                parse_checker_csv_text(_open_text_maybe_xz(args.checker_csv), checker_max_ms_override=args.checker_max_ms, global_map=global_map, arch_map=arch_map),
            )

    if args.x64_cpu:
        ds["x64_cpu"] = sanitize_cpu_label(args.x64_cpu, "x64")
    if args.arm64_cpu:
        ds["arm64_cpu"] = sanitize_cpu_label(args.arm64_cpu, "arm64")
    if args.suite:
        ds["suite"] = args.suite
    if args.commit:
        ds["commit"] = args.commit
    if args.solvers:
        if ds.get("x64_solvers"):
            ds["x64_solvers"] = _filter_keys(ds["x64_solvers"], args.solvers)
        if ds.get("arm64_solvers"):
            ds["arm64_solvers"] = _filter_keys(ds["arm64_solvers"], args.solvers)
    return ds


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Export split <1MB sha12 .csv.xz datasets and render <40KB 2x2 Sundance dual-arch SVGs.")
    sub = ap.add_subparsers(dest="command", required=True)

    ap_exp = sub.add_parser("export", help="Export split `survival_solver.csv.xz` + `survival_checker.csv.xz` (<1MB) + `manifest.json`.")
    _add_input_args(ap_exp)
    ap_exp.add_argument("--out-dir", type=Path, required=True, help="Output directory for split .csv.xz + manifest.json.")
    ap_exp.add_argument("--run-tag", default=None, help="Run tag recorded in manifest/header.")

    ap_plt = sub.add_parser("plot", help="Render a decimated `<40 KB` 2x2 dual-arch solver + checker survival SVG (default subcommand).")
    _add_input_args(ap_plt)
    ap_plt.add_argument("--results-dir", type=Path, default=None, help="Directory with manifest.json + split .csv.xz.")
    ap_plt.add_argument("--git-ref", default=DEFAULT_GIT_REF, help=f"Git ref holding artifacts (default: {DEFAULT_GIT_REF!r}).")
    ap_plt.add_argument("--git-path", default=None, help="Path under `--git-ref`, read via `git show`.")
    ap_plt.add_argument("--git-repo", type=Path, default=Path("."), help="Git repository root.")
    ap_plt.add_argument("--title", default=None, help="Optional main title override.")
    ap_plt.add_argument("--target-vertices", type=int, default=DEFAULT_TARGET_VERTICES, help="Target vertices per curve.")
    ap_plt.add_argument("--max-vertices", type=int, default=DEFAULT_MAX_VERTICES, help="Hard vertex cap (<= 400).")
    ap_plt.add_argument("--rdp-tol", type=float, default=None, help="Optional fixed RDP tolerance in points.")
    ap_plt.add_argument("--svg", type=Path, default=None, help="Existing SVG file to validate with --check-invariants.")
    ap_plt.add_argument("--check-invariants", action="store_true", help="Verify <40KB SVG and <1MB split .csv.xz invariants.")
    ap_plt.add_argument("-o", "--out", "--output", dest="out", type=Path, default=None, help="Output SVG file path.")
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    if raw_argv and raw_argv[0] not in ("export", "plot", "-h", "--help"):
        raw_argv = ["plot", *raw_argv]
    args = build_parser().parse_args(raw_argv)

    if args.command == "export":
        ds = _load_dataset_from_args(args)
        run_tag = args.run_tag or args.out_dir.name or "sundance_dual_arch"
        sol_ps, chk_ps, mf_p, mf = export_split_datasets(
            args.out_dir, ds, run_tag=run_tag, commit=str(ds.get("commit") or ""), suite=str(ds.get("suite") or ""),
            x64_cpu=str(ds.get("x64_cpu") or DEFAULT_X64_CPU), arm64_cpu=str(ds.get("arm64_cpu") or DEFAULT_ARM64_CPU),
            gm_floor_ms=args.gm_floor_ms, checker_gm_floor_ms=args.checker_gm_floor_ms,
            ref_solver=args.ref, ref_checker=args.ref_checker,
        )
        print(json.dumps({
            "solver_files": [str(p) for p in sol_ps], "checker_files": [str(p) for p in chk_ps],
            "manifest": str(mf_p), "solver_bytes": mf["solver_bytes"], "checker_bytes": mf["checker_bytes"],
            "row_count": mf["row_count"], "checker_row_count": mf["checker_row_count"],
        }))
        return 0

    if args.svg is not None:
        if not args.check_invariants:
            raise ValueError("--svg is only supported together with --check-invariants")
        info = validate_svg_document(args.svg.read_text(encoding="utf-8"), max_vertices=args.max_vertices)
        print(json.dumps({"svg": str(args.svg), "invariants_ok": True, **info}))
        return 0

    ds = _load_dataset_from_args(args)
    solver_labels = parse_solver_labels(args.solver_label)
    if args.check_invariants:
        svg_text, rep = verify_plot_invariants(
            ds, gm_floor_ms=args.gm_floor_ms, checker_gm_floor_ms=args.checker_gm_floor_ms,
            target_vertices=args.target_vertices, max_vertices=args.max_vertices,
        )
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(svg_text, encoding="utf-8")
            rep["svg"] = str(args.out)
        print(json.dumps(rep))
        return 0

    if args.out is None:
        raise ValueError("`plot` requires -o / --out <path.svg>")
    svg_text, metrics = render_dual_arch_svg(
        ds, ref_solver=args.ref, ref_checker=args.ref_checker, gm_floor_ms=args.gm_floor_ms,
        checker_gm_floor_ms=args.checker_gm_floor_ms, solver_labels=solver_labels,
        title_prefix=args.title, target_vertices=args.target_vertices,
        max_vertices=args.max_vertices, rdp_eps=args.rdp_tol,
    )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(svg_text, encoding="utf-8")
    gz_b = len(gzip.compress(svg_text.encode("utf-8"), compresslevel=9))
    print(f"Wrote {args.out}: {metrics['bytes']:,} B ({gz_b:,} B gzipped, curves={metrics['curve_count']}, vertices={metrics['curve_vertices']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
