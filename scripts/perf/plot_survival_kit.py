#!/usr/bin/env python3
"""Shared pure-Python utilities for LeanQbe dual-architecture survival exporters and SVG plotters.

Pure Python 3 stdlib only (no matplotlib/numpy required at import time). Used by:
  - `bench/kissat/plot_dual_arch_survival.py`
  - `bench/sundance/plot_dual_arch_survival.py`
  - `bench/sundance/plot_sundance_survival.py`
  - their unit tests
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
import gzip
import hashlib
import io
import json
import lzma
import math
from pathlib import Path
import re
import statistics
import subprocess
from typing import Any, Callable, Iterable, Sequence
import xml.etree.ElementTree as ET
from xml.sax.saxutils import escape as xml_escape

SVG_NS = "http://www.w3.org/2000/svg"
XLINK_NS = "http://www.w3.org/1999/xlink"

DEFAULT_X64_CPU = "AMD EPYC Zen 5"
DEFAULT_ARM64_CPU = "Arm Neoverse-V2"
DEFAULT_GIT_REF = "artifacts"
DEFAULT_GM_FLOOR_MS = 20.0
DEFAULT_TARGET_VERTICES = 320
DEFAULT_MAX_VERTICES = 400
MAX_SVG_BYTES = 40 * 1024 - 1  # strictly < 40 KB (40,959 B)
MAX_DATASET_BYTES = 1000 * 1000 - 1  # strictly < 1 MB (999,999 B)

_FORBIDDEN_TERM_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("forbidden-arm-brand", re.compile(r"a" r"xion", re.IGNORECASE)),
    ("forbidden-host-term", re.compile(r"bare[- ]?metal", re.IGNORECASE)),
)
_UNLABELED_RATIO_RE = re.compile(r"(?<![WI-])\b(?:GM|AM)\b")
_SHA12_RE = re.compile(r"^[0-9a-f]{12}$")
_COL_PAT_ALL = re.compile(r"^(x64|arm64)_(.+)_(ms|us|s)$")
_ML_RE = re.compile(r"^\s*M\s*([-\d.eE]+)\s+([-\d.eE]+)(?:\s+L\s*[-\d.eE]+\s+[-\d.eE]+)+\s*$")
_NUM_PAIR_RE = re.compile(r"([ML])\s*([-\d.eE]+)\s+([-\d.eE]+)")

DUAL_ARCH_2X2_CSS = (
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
)


def validate_style_text(text: str, context: str = "output") -> None:
    """Reject disallowed CPU/hosting terminology in labels, headers, manifests, and SVGs."""
    for rule_name, pat in _FORBIDDEN_TERM_PATTERNS:
        m = pat.search(text)
        if m:
            raise ValueError(f"Style policy violation ({rule_name}) in {context}: disallowed term {m.group(0)!r}")


def validate_cli_style_args(args: Any) -> None:
    """Validate text-carrying CLI metadata arguments against terminology rules."""
    for flag in ("x64_cpu", "arm64_cpu", "suite", "commit", "title", "run_tag"):
        val = getattr(args, flag, None)
        if val:
            validate_style_text(str(val), context=f"--{flag.replace('_', '-')}")


def sanitize_cpu_label(
    raw: str | None, arch: str, allow_hw_alias: bool = False, *, always_broad_alias: bool = False
) -> str:
    """Normalize and validate CPU display labels for AMD EPYC Zen 5 and Arm Neoverse-V2."""
    is_arm = arch in ("arm64", "aarch64")
    default = DEFAULT_ARM64_CPU if is_arm else DEFAULT_X64_CPU
    if not raw or not raw.strip():
        return default
    cleaned = raw.strip()
    low = cleaned.lower()
    if always_broad_alias:
        validate_style_text(cleaned, context=f"{arch}_cpu")
        if is_arm and any(t in low for t in ("neoverse", "aarch64", "arm")):
            return DEFAULT_ARM64_CPU
        if not is_arm and any(t in low for t in ("epyc", "zen", "x86", "amd")):
            return DEFAULT_X64_CPU
        return cleaned
    if allow_hw_alias:
        if is_arm and any(t in low for t in ("neoverse", "maple", "athena", "a" "xion")):
            return DEFAULT_ARM64_CPU
        if not is_arm and any(t in low for t in ("epyc", "zen 5", "zen5", "turin", "9b45", "astoria")):
            return DEFAULT_X64_CPU
    validate_style_text(cleaned, context=f"{arch} CPU label")
    return cleaned


def validate_svg_document(
    svg_text: str,
    max_vertices: int = DEFAULT_MAX_VERTICES,
    *,
    require_white_bg: bool = True,
    style_context: str = "SVG output",
) -> dict[str, Any]:
    """Verify XML well-formedness, `< 40 KB` size, ratio labels, terms, and curve vertex cap."""
    validate_style_text(svg_text, context=style_context)
    root = ET.fromstring(svg_text)
    if require_white_bg and not any(
        el.get("width") == "100%" and el.get("height") == "100%" and el.get("fill") == "#ffffff"
        for el in root.findall(f"{{{SVG_NS}}}rect")
    ):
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


def assert_strict_svg_invariants(
    test: Any,
    svg_text: str,
    *,
    expect_x64_label: bool = True,
    expect_arm64_label: bool = True,
    expect_checker: bool = False,
    expect_dense_min_vertices: int | None = None,
    max_curve_vertices: int = DEFAULT_MAX_VERTICES,
    collect_panels: bool = False,
) -> dict[str, Any]:
    """Shared unittest assertion helper verifying strict survival SVG invariants."""
    info = validate_svg_document(svg_text, max_vertices=max_curve_vertices, require_white_bg=True)
    root = ET.fromstring(svg_text)
    all_text = "\n".join("".join(el.itertext()) for el in root.iter(f"{{{SVG_NS}}}text"))
    if expect_x64_label:
        test.assertIn(DEFAULT_X64_CPU, all_text)
    if expect_arm64_label:
        test.assertIn(DEFAULT_ARM64_CPU, all_text)
    if expect_checker:
        test.assertIn("CheckCoreExt", all_text)
        test.assertIn("Verified Checker", all_text)
    test.assertIn("W-GM", all_text)
    test.assertIn("W-AM", all_text)
    curve_vertices = list(info["curve_vertices"])
    test.assertGreater(len(curve_vertices), 0, "Expected at least one survival curve path")
    if expect_dense_min_vertices is not None:
        for v_cnt in curve_vertices:
            test.assertGreaterEqual(v_cnt, expect_dense_min_vertices, f"Dense curve under-decimated: {v_cnt}")
    out: dict[str, Any] = {"bytes": info["bytes"], "curve_vertices": curve_vertices}
    if collect_panels:
        out["panels"] = {
            el.get("data-panel", "")
            for el in root.iter(f"{{{SVG_NS}}}path")
            if el.get("data-survival-curve") == "1" and el.get("data-panel")
        }
    return out


def sha12_for_id(inst_id: str) -> str:
    """Return deterministic 12-hex-char identifier for an instance ID."""
    return inst_id if _SHA12_RE.fullmatch(inst_id) else hashlib.sha256(inst_id.encode("utf-8")).hexdigest()[:12]


def assign_unique_sha12(
    ids: Sequence[str], *, hash_fn: Callable[[str], str] | None = None
) -> dict[str, str]:
    """Map every unique instance ID to a collision-free 12-hex-char `sha12` key."""
    fn = hash_fn or sha12_for_id
    mapping: dict[str, str] = {}
    rev: dict[str, str] = {}
    for rid in ids:
        if rid in mapping:
            continue
        sh = fn(rid)
        if sh in rev and rev[sh] != rid:
            raise ValueError(f"sha12 collision detected between {rev[sh]!r} and {rid!r}: {sh}")
        rev[sh] = rid
        mapping[rid] = sh
    return mapping


def norm_arch_short(raw: str) -> str:
    """Normalize an architecture string to short `'x64'` or `'arm64'`."""
    low = raw.strip().lower()
    if low in ("x64", "x86_64", "x86-64", "amd64"):
        return "x64"
    if low in ("arm64", "aarch64", "arm"):
        return "arm64"
    raise ValueError(f"Unknown architecture {raw!r}; expected x64/x86_64 or arm64/aarch64")


def split_lane_arch_and_stem(
    lane: str,
    normalize_arch_fn: Callable[[str, str], str],
    raw_arch: str = "",
    *,
    force_raw_arch: bool = True,
) -> tuple[str, str]:
    """Split a benchmark lane like `sun_qbe_x64` into `(arch_short, solver_stem)`."""
    ln = lane.strip()
    if ln.endswith(("_x64", "_x86_64")):
        arch_k, stem = "x64", re.sub(r"_(?:x64|x86_64)$", "", ln)
    elif ln.endswith(("_arm64", "_aarch64")):
        arch_k, stem = "arm64", re.sub(r"_(?:arm64|aarch64)$", "", ln)
    else:
        arch_k, stem = ("arm64" if normalize_arch_fn(raw_arch, ln) == "aarch64" else "x64"), ln
    if raw_arch and (force_raw_arch or arch_k == "x64" and stem == ln or raw_arch):
        arch_k = "arm64" if normalize_arch_fn(raw_arch, ln) == "aarch64" else "x64"
    return arch_k, stem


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
            arch_map[norm_arch_short(arch_raw)][skey.strip()] = rhs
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


def remap_key(
    raw: str, arch: str, global_map: dict[str, str], arch_map: dict[str, dict[str, str]],
    default_aliases: dict[str, str] | None = None,
) -> str:
    """Remap a solver/checker key via per-arch, global, and optional default alias maps."""
    if raw in arch_map.get(arch, {}):
        return arch_map[arch][raw]
    if raw in global_map:
        return global_map[raw]
    return default_aliases.get(raw, raw) if default_aliases else raw


def order_keys(keys: Iterable[str], canonical_order: Sequence[str]) -> list[str]:
    """Order keys canonically, preserving first-seen order for non-canonical extras."""
    seen: list[str] = list(dict.fromkeys(keys))
    canon = [k for k in canonical_order if k in seen]
    return canon + [k for k in seen if k not in canon]


def filter_keys(present: list[str], requested: Sequence[str] | None) -> list[str]:
    """Keep requested subset of keys preserving requested order, raising if none match."""
    if not requested:
        return present
    kept = [k for k in requested if k in present]
    if not kept:
        raise ValueError(f"Requested solvers {requested} not found in available {present}")
    return kept


def style_for_key(
    key: str, idx: int, table: dict[str, dict[str, Any]], *,
    fallback_palette: Sequence[str], fallback_styles: Sequence[Any],
    style_field: str = "dash", default_width: float = 1.9,
    base_zorder: int = 2, zorder_mod: int = 4,
    label_overrides: dict[str, str] | None = None, context_prefix: str = "curve label",
) -> dict[str, Any]:
    """Look up styling for a curve key with deterministic fallback and style validation."""
    if key in table:
        st = dict(table[key])
    else:
        st = {
            "label": key, "color": fallback_palette[idx % len(fallback_palette)],
            style_field: fallback_styles[idx % len(fallback_styles)],
            "linewidth" if style_field == "linestyle" else "width": default_width,
            "zorder": base_zorder + (idx % zorder_mod),
        }
    if label_overrides and key in label_overrides:
        st["label"] = label_overrides[key]
    validate_style_text(str(st["label"]), context=f"{context_prefix} ({key})")
    return st


def register_curve_css_styles(
    keys: Sequence[str], style_fn: Callable[[str, int], dict[str, Any]],
    curve_css_map: dict[tuple[str, str, str], str], curve_css_rules: list[str],
) -> None:
    """Register deduplicated `.cN` CSS stroke rules for curve `(color, dash, width)` triples."""
    for idx, k in enumerate(keys):
        st = style_fn(k, idx)
        ck = (str(st["color"]), str(st["dash"]), str(st.get("width", st.get("linewidth", "1.9"))))
        if ck not in curve_css_map:
            cname = f"c{len(curve_css_map)}"
            curve_css_map[ck] = cname
            dash_css = f";stroke-dasharray:{ck[1]}" if ck[1] else ""
            curve_css_rules.append(f".{cname}{{fill:none;stroke:{ck[0]};stroke-width:{ck[2]}{dash_css}}}")


def decode_maybe_xz_bytes(raw: bytes, name: str) -> str:
    """Decode UTF-8 bytes transparently across `.xz`, `.gz`, and plain text files."""
    if name.endswith(".xz"):
        return lzma.decompress(raw).decode("utf-8")
    if name.endswith(".gz"):
        return gzip.decompress(raw).decode("utf-8")
    return raw.decode("utf-8")


def open_text_maybe_xz(path: Path) -> str:
    """Read UTF-8 text from `.xz`, `.gz`, or uncompressed path."""
    return decode_maybe_xz_bytes(path.read_bytes(), path.name)


def split_csv_comments_and_body(text: str) -> tuple[dict[str, str], str]:
    """Split `# key: value` metadata header comments from the CSV table body."""
    headers: dict[str, str] = {}
    body_lines: list[str] = []
    in_header = True
    for line in text.splitlines():
        if in_header and line.startswith("#"):
            content = line[1:].strip()
            if ":" in content:
                k, v = content.split(":", 1)
                headers[k.strip().lower()] = v.strip()
        elif in_header and not line.strip():
            continue
        else:
            in_header = False
            body_lines.append(line)
    return headers, "\n".join(body_lines)


def iter_dual_csv_columns(
    text: str, *, col_pat: re.Pattern[str] = _COL_PAT_ALL,
    header_unit_override: bool = True, empty_error: str | None = "Empty CSV body",
) -> tuple[dict[str, str], list[str], dict[str, list[tuple[str, str, str]]], csv.DictReader | None]:
    """Parse comment headers, validate CSV fields, and group `(x64|arm64)` timing columns."""
    headers, body = split_csv_comments_and_body(text)
    if not body.strip():
        if empty_error is not None:
            raise ValueError(empty_error)
        return headers, [], {"x64": [], "arm64": []}, None
    reader = csv.DictReader(io.StringIO(body))
    fields = list(reader.fieldnames or [])
    if not fields:
        raise ValueError("CSV missing header row")
    hdr_unit = headers.get("time_unit", "").lower() if header_unit_override else ""
    arch_cols: dict[str, list[tuple[str, str, str]]] = {"x64": [], "arm64": []}
    for f in fields:
        m = col_pat.match(f)
        if m:
            unit = hdr_unit if (hdr_unit in ("ms", "us", "s") and f.endswith(f"_{hdr_unit}")) else m.group(3)
            arch_cols[m.group(1)].append((f, m.group(2), unit))
    return headers, fields, arch_cols, reader


def parse_dual_csv_timing_rows(
    text: str, *, col_pat: re.Pattern[str] = _COL_PAT_ALL, header_unit_override: bool = True,
    empty_error: str | None = "Empty CSV body", missing_cols_error: str | None = None,
    default_cap_ms: float = 10000.0, cap_header_key: str = "timeout_s", cap_header_scale: float = 1000.0,
    cap_override_ms: float | None = None, parse_cap_override: float | None = None,
    round_int: bool = False, omit_none: bool = False,
    remap_fn: Callable[[str, str], str] = lambda s, _: s, order_fn: Callable[[Iterable[str]], list[str]] = list,
) -> tuple[dict[str, str], dict[str, list[str]], dict[str, list[tuple[dict[str, Any], dict[str, Any]]]], float, float]:
    """Parse combined `x64_*/arm64_*` CSV rows once for all dual-arch readers."""
    headers, fields, arch_cols, reader = iter_dual_csv_columns(
        text, col_pat=col_pat, header_unit_override=header_unit_override, empty_error=empty_error
    )
    cap_ms = (
        float(cap_override_ms)
        if cap_override_ms is not None
        else (float(headers[cap_header_key]) * cap_header_scale if cap_header_key in headers else default_cap_ms)
    )
    if reader is None:
        return headers, {"x64": [], "arm64": []}, {"x64": [], "arm64": []}, cap_ms, 0.0
    if missing_cols_error and not arch_cols["x64"] and not arch_cols["arm64"]:
        raise ValueError(f"{missing_cols_error}: {fields}")
    keys = {ak: order_fn(remap_fn(raw_s, ak) for _, raw_s, _ in arch_cols[ak]) for ak in ("x64", "arm64")}
    parse_cap = parse_cap_override if parse_cap_override is not None else cap_ms
    out_rows: dict[str, list[tuple[dict[str, Any], dict[str, Any]]]] = {"x64": [], "arm64": []}
    max_seen = 0.0
    for row in reader:
        for ak in ("x64", "arm64"):
            if not arch_cols[ak]:
                continue
            tm: dict[str, Any] = {} if omit_none else {k: None for k in keys[ak]}
            for col, raw_s, unit in arch_cols[ak]:
                val = parse_time_ms(row.get(col), unit, parse_cap, round_int=round_int)
                if val is not None:
                    tm[remap_fn(raw_s, ak)] = val
                    max_seen = max(max_seen, float(val))
                elif not omit_none:
                    tm[remap_fn(raw_s, ak)] = None
            out_rows[ak].append((row, tm))
    return headers, keys, out_rows, cap_ms, max_seen


def parse_bool(raw: Any, default: bool = False) -> bool:
    """Parse boolean CSV/JSON values flexibly."""
    if isinstance(raw, bool):
        return raw
    if raw is None:
        return default
    s = str(raw).strip().lower()
    if s in ("true", "1", "yes"):
        return True
    return False if s in ("false", "0", "no", "") else default


def parse_time_ms(
    raw: str | None, unit: str, max_ms: float, *, round_int: bool = False
) -> int | float | None:
    """Parse a positive timing value in `us`, `ms`, or `s` capped at `max_ms`."""
    if raw is None or not raw.strip():
        return None
    val = float(raw.strip())
    ms_f = (val / 1000.0) if unit == "us" else (val * 1000.0 if unit == "s" else val)
    if not math.isfinite(ms_f) or ms_f <= 0.0 or ms_f > max_ms + 1e-3:
        return None
    if round_int:
        return max(1, min(int(round(max_ms)), int(round(ms_f))))
    return min(max_ms, ms_f)


def git_run(repo: Path, args: Sequence[str]) -> bytes:
    """Run a `git -C repo` subcommand and return raw stdout bytes."""
    proc = subprocess.run(["git", "-C", str(repo), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"git {' '.join(args)} failed (rc={proc.returncode}): {proc.stderr.decode('utf-8', 'replace').strip()}"
        )
    return proc.stdout


def resolve_split_names(
    manifest: dict[str, Any] | None, available: Sequence[str]
) -> tuple[list[str], list[str]]:
    """Resolve solver and checker `.csv.xz` file lists from a manifest or directory listing."""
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


def load_from_git_ref(
    git_ref: str, git_path: str, git_repo: Path, *, split: bool = False
) -> tuple[list[str], list[str], dict[str, Any] | None]:
    """Load dataset text(s) and optional `manifest.json` from `<git_ref>:<git_path>`."""
    rel = git_path.strip().lstrip("./").rstrip("/")
    if rel.endswith((".csv", ".csv.xz")):
        return [decode_maybe_xz_bytes(git_run(git_repo, ["show", f"{git_ref}:{rel}"]), rel)], [], None
    try:
        manifest = json.loads(git_run(git_repo, ["show", f"{git_ref}:{rel}/manifest.json"]).decode("utf-8"))
    except RuntimeError:
        manifest = None
    candidates = [ln.strip() for ln in git_run(git_repo, ["ls-tree", "--name-only", f"{git_ref}:{rel}"]).decode("utf-8").splitlines() if ln.strip()]
    if split:
        sol_names, chk_names = resolve_split_names(manifest, candidates)
        if not sol_names:
            raise FileNotFoundError(f"No solver dataset found at {git_ref}:{rel}")
    else:
        ds = manifest.get("dataset_file") if manifest else None
        if not ds:
            ds = "survival.csv.xz" if "survival.csv.xz" in candidates else next(
                iter(sorted(c for c in candidates if c.endswith(".csv.xz")) or sorted(c for c in candidates if c.endswith(".csv"))),
                None,
            )
        if not ds:
            raise FileNotFoundError(f"No .csv.xz or .csv dataset found at {git_ref}:{rel}")
        sol_names, chk_names = [str(ds)], []
    return (
        [decode_maybe_xz_bytes(git_run(git_repo, ["show", f"{git_ref}:{rel}/{n}"]), n) for n in sol_names],
        [decode_maybe_xz_bytes(git_run(git_repo, ["show", f"{git_ref}:{rel}/{n}"]), n) for n in chk_names],
        manifest,
    )


def load_from_results_dir(
    results_dir: Path, *, split: bool = False
) -> tuple[list[str], list[str], dict[str, Any] | None]:
    """Load dataset text(s) and optional `manifest.json` from a local directory."""
    if not results_dir.is_dir():
        raise FileNotFoundError(f"Results directory does not exist: {results_dir}")
    mf_path = results_dir / "manifest.json"
    manifest = json.loads(mf_path.read_text(encoding="utf-8")) if mf_path.is_file() else None
    available = sorted(p.name for p in results_dir.iterdir() if p.is_file())
    if split:
        sol_names, chk_names = resolve_split_names(manifest, available)
        if not sol_names:
            raise FileNotFoundError(f"No survival_solver.csv.xz or survival.csv.xz found in {results_dir}")
    else:
        ds_name = manifest.get("dataset_file") if (manifest and manifest.get("dataset_file") and (results_dir / str(manifest["dataset_file"])).is_file()) else None
        if not ds_name:
            ds_name = "survival.csv.xz" if "survival.csv.xz" in available else next(
                iter([a for a in available if a.endswith(".csv.xz")] or [a for a in available if a.endswith(".csv")]),
                None,
            )
        if not ds_name:
            raise FileNotFoundError(f"No .csv.xz or .csv dataset found in {results_dir}")
        sol_names, chk_names = [str(ds_name)], []
    return [open_text_maybe_xz(results_dir / f) for f in sol_names], [open_text_maybe_xz(results_dir / f) for f in chk_names], manifest


def pairwise_ratios(pairs: Sequence[tuple[float, float]], gm_floor_ms: float) -> tuple[float | None, float | None]:
    """Compute floored W-GM and W-AM ratios from `(candidate, reference)` timing pairs."""
    if not pairs:
        return None, None
    w_gm = math.exp(sum(math.log(max(gm_floor_ms, a) / max(gm_floor_ms, b)) for a, b in pairs) / len(pairs))
    sum_b = sum(b for _, b in pairs)
    return w_gm, (sum(a for a, _ in pairs) / sum_b) if sum_b > 0.0 else None


def compute_survival_summary(
    rows: Sequence[dict[str, Any]], keys: Sequence[str], max_ms: float, *,
    ref_key: str | None = None, default_refs: Sequence[str] = (),
    gm_floor_ms: float = DEFAULT_GM_FLOOR_MS, output_unit: str = "ms",
    strict_gt_zero: bool = False, min_clamped_ms: float | None = 0.001,
    include_sat_unsat: bool = True, include_pct: bool = True,
    include_n_mut: bool = True, include_checker_metrics: bool = False,
    exclude_self_pairs: bool = True, empty_behavior: str = "return_empty",
    round_pct: int | None = None, round_par2: int | None = None, round_ratios: int | None = None,
) -> dict[str, dict[str, Any]]:
    """Compute solved/verified counts, PAR-2 (or checker stats), W-GM, and W-AM vs reference."""
    n = len(rows)
    if n == 0:
        if empty_behavior == "raise":
            raise ValueError("Cannot compute survival statistics on empty dataset")
        return {}
    if not keys:
        return {}
    ref = ref_key if (ref_key and ref_key in keys) else next((r for r in default_refs if r in keys), keys[0])
    max_s, use_seconds = max_ms / 1000.0, (output_unit == "s")
    floor_val = (gm_floor_ms / 1000.0) if use_seconds else gm_floor_ms

    def _within(t: Any) -> float | None:
        if t is None:
            return None
        tf = float(t)
        if (strict_gt_zero and tf <= 0.0) or tf > max_ms + 1e-3:
            return None
        if use_seconds:
            return min(max_s, tf / 1000.0)
        return min(max_ms, max(min_clamped_ms, tf)) if min_clamped_ms is not None else min(max_ms, tf)

    out: dict[str, dict[str, Any]] = {}
    for k in keys:
        times: list[float] = []
        sat_cnt = unsat_cnt = cert_bytes_sum = 0
        par2_sum_s = 0.0
        pairs: list[tuple[float, float]] = []
        for row in rows:
            val = _within(row["times_ms"].get(k))
            if val is not None:
                times.append(val)
                par2_sum_s += val if use_seconds else (val / 1000.0)
                if include_sat_unsat:
                    v = row.get("verdict", "unknown")
                    sat_cnt += int(v == "sat")
                    unsat_cnt += int(v == "unsat")
                if include_checker_metrics:
                    cert_bytes_sum += int(row.get("cert_bytes") or 0)
                if k != ref or not exclude_self_pairs:
                    rval = _within(row["times_ms"].get(ref))
                    if rval is not None:
                        pairs.append((val, rval))
            else:
                par2_sum_s += 2.0 * max_s
        times.sort()
        w_gm, w_am = (1.0, 1.0) if k == ref else pairwise_ratios(pairs, floor_val)
        if round_ratios is not None:
            w_gm = round(w_gm, round_ratios) if w_gm is not None else None
            w_am = round(w_am, round_ratios) if w_am is not None else None
        entry: dict[str, Any] = {"n_total": n}
        if include_checker_metrics:
            sum_ms = sum(times)
            tp = ((cert_bytes_sum / (1024.0 * 1024.0)) / (sum_ms / 1000.0)) if (sum_ms > 0.0 and cert_bytes_sum > 0) else None
            pct = 100.0 * len(times) / max(1, n)
            entry.update({
                "verified": len(times),
                "pct": round(pct, round_pct) if round_pct is not None else pct,
                "median_ms": round(statistics.median(times), 4) if times else None,
                "sum_ms": round(sum_ms, 4),
                "total_cert_bytes": cert_bytes_sum,
                "throughput_mb_per_s": round(tp, 2) if tp is not None else None,
            })
        else:
            entry["solved"] = len(times)
            if include_pct:
                pct = 100.0 * len(times) / n
                entry["pct"] = round(pct, round_pct) if round_pct is not None else pct
            if include_sat_unsat:
                entry["sat"], entry["unsat"] = sat_cnt, unsat_cnt
            par2_val = par2_sum_s / n
            entry["par2_s"] = round(par2_val, round_par2) if round_par2 is not None else par2_val
        entry["ref"] = ref
        if include_n_mut:
            entry["n_mut"] = len(pairs) if k != ref else len(times)
        entry["w_gm"], entry["w_am"] = w_gm, w_am
        entry["times_s" if use_seconds else "times_ms"] = times
        out[k] = entry
    return out


def align_dual_arch_rows(
    x64_rows: Sequence[dict[str, Any]] | None, arm64_rows: Sequence[dict[str, Any]] | None, *,
    meta_fields: Sequence[tuple[str, Any]] = (), merge_verdict: bool = True,
) -> tuple[list[str], dict[str, dict[str, Any]]]:
    """Align x86-64 and AArch64 row lists by instance `id`, preserving first-seen order."""
    by_id: dict[str, dict[str, Any]] = {}
    ordered_ids: list[str] = []
    for arch_k, rows in (("x64", x64_rows or ()), ("arm64", arm64_rows or ())):
        for row in rows:
            rid = row["id"]
            if rid not in by_id:
                rec: dict[str, Any] = {"id": rid, "x64": {}, "arm64": {}}
                for fld, default_val in meta_fields:
                    v = row.get(fld)
                    rec[fld] = v if v not in (None, "") else default_val
                by_id[rid] = rec
                ordered_ids.append(rid)
            elif merge_verdict and "verdict" in by_id[rid]:
                if by_id[rid]["verdict"] == "unknown" and row.get("verdict") in ("sat", "unsat"):
                    by_id[rid]["verdict"] = row["verdict"]
                if "suite" in by_id[rid] and not by_id[rid]["suite"] and row.get("suite"):
                    by_id[rid]["suite"] = row["suite"]
            by_id[rid][arch_k] = dict(row["times_ms"])
    return ordered_ids, by_id


def strip_summary_times(summary_map: dict[str, dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Return summary dict without raw per-instance solve-time arrays for manifest serialization."""
    return {k: {fk: fv for fk, fv in d.items() if fk not in ("times_s", "times_ms")} for k, d in summary_map.items()}


def build_hosts_meta(
    x64_rows: Any, arm64_rows: Any, x64_cpu: str, arm64_cpu: str, x64_host: str = "", arm64_host: str = ""
) -> dict[str, dict[str, Any]]:
    """Construct validated `hosts` sub-object for export manifests."""
    hosts: dict[str, dict[str, Any]] = {}
    if x64_rows:
        hosts["x64"] = {"arch": "x86_64", "cpu_label": x64_cpu, **({"hostname": x64_host} if x64_host else {})}
    if arm64_rows:
        hosts["arm64"] = {"arch": "aarch64", "cpu_label": arm64_cpu, **({"hostname": arm64_host} if arm64_host else {})}
    return hosts


def encode_csv_with_raw(
    header_lines: Sequence[str], cols: Sequence[str], rows: Sequence[Sequence[str]]
) -> tuple[bytes, bytes]:
    """Serialize comment headers and CSV rows into `(csv_bytes, xz_bytes)`."""
    buf = io.StringIO()
    for hl in header_lines:
        validate_style_text(hl, "CSV header")
        buf.write(hl + "\n")
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(cols)
    writer.writerows(rows)
    csv_bytes = buf.getvalue().encode("utf-8")
    return csv_bytes, lzma.compress(csv_bytes, preset=9, check=lzma.CHECK_CRC64)


def encode_csv_xz(header_lines: Sequence[str], cols: Sequence[str], rows: Sequence[Sequence[str]]) -> bytes:
    """Serialize comment headers, CSV rows, and LZMA CRC64 payload."""
    return encode_csv_with_raw(header_lines, cols, rows)[1]


def write_maybe_sharded_csv_xz(
    out_dir: Path, stem: str, header_lines: Sequence[str], cols: Sequence[str], rows: list[list[str]], *,
    sort_key: Callable[[list[str]], Any] | None = None, max_dataset_bytes: int = MAX_DATASET_BYTES,
) -> list[dict[str, Any]]:
    """Write `<stem>.csv.xz`, sorting/sharding into `*_partN.csv.xz` if exceeding `max_dataset_bytes`."""
    xz_bytes = encode_csv_xz(header_lines, cols, rows)
    if len(xz_bytes) > max_dataset_bytes and len(rows) > 1 and sort_key is not None:
        rows_sorted = sorted(rows, key=sort_key)
        xz_sorted = encode_csv_xz(header_lines, cols, rows_sorted)
        if len(xz_sorted) <= max_dataset_bytes:
            rows, xz_bytes = rows_sorted, xz_sorted
    if len(xz_bytes) <= max_dataset_bytes:
        fname = f"{stem}.csv.xz"
        (out_dir / fname).write_bytes(xz_bytes)
        return [{"file": fname, "bytes": len(xz_bytes), "sha256": hashlib.sha256(xz_bytes).hexdigest(), "rows": len(rows)}]
    n_parts = max(2, math.ceil(len(xz_bytes) / (max_dataset_bytes * 0.85)))
    while True:
        chunk_sz = math.ceil(len(rows) / n_parts)
        shards, oversized = [], False
        for idx in range(n_parts):
            sub = rows[idx * chunk_sz : (idx + 1) * chunk_sz]
            if not sub:
                continue
            b = encode_csv_xz(header_lines, cols, sub)
            if len(b) > max_dataset_bytes:
                oversized = True
                break
            shards.append((f"{stem}_part{idx + 1}.csv.xz", b, len(sub)))
        if not oversized:
            for fname, b, _ in shards:
                (out_dir / fname).write_bytes(b)
            return [{"file": fn, "bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(), "rows": cnt} for fn, b, cnt in shards]
        n_parts += 1


def write_single_csv_and_manifest(
    out_dir: Path, filename: str, xz_bytes: bytes | None, manifest: dict[str, Any]
) -> tuple[Path, Path]:
    """Validate `manifest.json` style rules and write `.csv.xz` (when supplied) + `manifest.json`."""
    manifest_str = json.dumps(manifest, indent=2) + "\n"
    validate_style_text(manifest_str, "manifest.json")
    out_dir.mkdir(parents=True, exist_ok=True)
    xz_path, manifest_path = out_dir / filename, out_dir / "manifest.json"
    if xz_bytes is not None:
        xz_path.write_bytes(xz_bytes)
    manifest_path.write_text(manifest_str, encoding="utf-8")
    return xz_path, manifest_path


def export_single_csv_dataset(
    out_dir: Path, *, x64_rows: list[dict[str, Any]] | None, arm64_rows: list[dict[str, Any]] | None,
    x64_sols: list[str], arm64_sols: list[str], meta_fields: Sequence[tuple[str, Any]],
    merge_verdict: bool, empty_error: str, header_lines: list[str], unit_suffix: str,
    val_fmt: Callable[[Any], str], summary_fn: Callable[[list[dict[str, Any]], list[str]], dict[str, Any]],
    filename: str, manifest_base: dict[str, Any], hosts_meta: dict[str, dict[str, Any]],
    run_tag: str, commit: str, suite: str, max_dataset_bytes: int = MAX_DATASET_BYTES,
) -> tuple[Path, Path, dict[str, Any]]:
    """Validate metadata, encode single `< 1 MB` `.csv.xz`, and write `manifest.json`."""
    validate_style_text(run_tag, "run_tag")
    validate_style_text(suite, "suite")
    if commit:
        validate_style_text(commit, "commit")
    if not filename.endswith(".csv.xz"):
        raise ValueError(f"Dataset filename must end with .csv.xz, got {filename!r}")
    ordered_ids, by_id = align_dual_arch_rows(x64_rows, arm64_rows, meta_fields=meta_fields, merge_verdict=merge_verdict)
    if not ordered_ids:
        raise ValueError(empty_error)
    mnames = [f for f, _ in meta_fields]
    cols = ["id", *mnames, *(f"x64_{s}_{unit_suffix}" for s in x64_sols), *(f"arm64_{s}_{unit_suffix}" for s in arm64_sols)]
    table_rows = [
        [by_id[rid]["id"], *(by_id[rid][mf] for mf in mnames), *(val_fmt(by_id[rid]["x64"].get(s)) for s in x64_sols), *(val_fmt(by_id[rid]["arm64"].get(s)) for s in arm64_sols)]
        for rid in ordered_ids
    ]
    csv_bytes, xz_bytes = encode_csv_with_raw(header_lines, cols, table_rows)
    if len(xz_bytes) > max_dataset_bytes:
        raise ValueError(f"Exported dataset {filename} exceeds 1 MB cap: {len(xz_bytes)} B > {max_dataset_bytes}")
    summary = {ak: strip_summary_times(summary_fn(rows, sols)) for ak, rows, sols in (("x64", x64_rows, x64_sols), ("arm64", arm64_rows, arm64_sols)) if rows and sols}
    manifest = {
        **manifest_base, "run_tag": run_tag, "commit": commit, "suite": suite, "dataset_file": filename,
        "dataset_sha256": hashlib.sha256(xz_bytes).hexdigest(), "dataset_bytes": len(xz_bytes),
        "row_count": len(ordered_ids), "hosts": hosts_meta, "x64_solvers": x64_sols, "arm64_solvers": arm64_sols,
        "summary": summary,
    }
    if "uncompressed_bytes" in manifest and manifest["uncompressed_bytes"] is None:
        manifest["uncompressed_bytes"] = len(csv_bytes)
    xz_p, mf_p = write_single_csv_and_manifest(out_dir, filename, xz_bytes, manifest)
    return xz_p, mf_p, manifest


def ingest_sundance_records(
    records: Sequence[dict[str, Any]], asb_mod: Any, *,
    default_timeout_s: float = 15.0, timeout_override: float | None = None,
    min_timeout_floor: bool = False, collect_checkers: bool = False,
    prefer_solve_only: bool = False, strict_gt_zero: bool = False,
    require_sat_model_ok: bool = False, include_certified_curve: bool = True,
    remap_fn: Callable[[str, str], str] = lambda s, _: s,
) -> dict[str, Any]:
    """Ingest `sundance_bench_v1` JSONL records into solver (and optional checker) arch tables."""
    deduped = asb_mod._dedup_median_reps(records)
    chk_idx = asb_mod._extract_checker_timings(deduped)
    by_arch: dict[str, dict[str, dict[str, Any]]] = {"x64": {}, "arm64": {}}
    sols_seen: dict[str, list[str]] = {"x64": [], "arm64": []}
    chk_by_arch: dict[str, dict[str, dict[str, Any]]] = {"x64": {}, "arm64": {}}
    chks_seen: dict[str, list[str]] = {"x64": [], "arm64": []}
    cpu_raw = {"x64": "", "arm64": ""}

    raw_tos = [float(r["timeout_s"]) for r in deduped if r.get("timeout_s")]
    if timeout_override is not None:
        timeout_s = float(timeout_override)
    elif min_timeout_floor:
        timeout_s = max([default_timeout_s, *raw_tos])
    else:
        timeout_s = float(max(raw_tos, default=0.0) or default_timeout_s)
    eff_to_ms = timeout_s * 1000.0
    commit, suite = "", ""

    def _rec_chk(ak: str, inst: str, lg: str, th: str, cb: int, stem: str, cval: float) -> None:
        crow = chk_by_arch[ak].setdefault(inst, {"id": inst, "logic": lg, "theory": th, "cert_bytes": 0, "times_ms": {}})
        if cb > crow["cert_bytes"]:
            crow["cert_bytes"] = cb
        crow["times_ms"].setdefault(stem, cval)
        if stem not in chks_seen[ak]:
            chks_seen[ak].append(stem)

    for r in deduped:
        ln = str(r["lane"])
        if not collect_checkers and ln.startswith("sun_chk_"):
            continue
        arch_k, raw_stem = split_lane_arch_and_stem(ln, asb_mod.normalize_arch, str(r.get("arch", "")))
        stem = remap_fn(raw_stem, arch_k)
        norm_arch = "aarch64" if arch_k == "arm64" else "x86_64"
        if not cpu_raw[arch_k] and r.get("cpu_model"):
            cpu_raw[arch_k] = str(r["cpu_model"])
        if not commit and r.get("git_sha"):
            commit = str(r["git_sha"])
        if r.get("suite_tier") and (collect_checkers and not suite or not collect_checkers):
            suite = str(r["suite_tier"])

        inst = asb_mod.canonical_instance_id(r)
        raw_lg = str(r.get("raw_logic") or r.get("theory") or "Unknown")
        th = asb_mod.canonicalize_theory(str(r.get("theory") or raw_lg) if not collect_checkers else raw_lg)
        v = str(r.get("verdict", "unknown")).lower()
        cb = int(r.get("cert_bytes") or 0)

        if ln.startswith("sun_chk_"):
            if r.get("check_rc") == 1:
                fld = asb_mod.CHECKER_LANE_FIELD_MAP.get(stem, "")
                c_ms = r.get("check_ms") if r.get("check_ms") is not None else (r.get(fld) if fld else r.get("solve_ms"))
                if c_ms is not None and float(c_ms) > 0.0:
                    _rec_chk(arch_k, inst, raw_lg, th, cb, stem, float(c_ms))
            continue

        row = by_arch[arch_k].setdefault(inst, {"id": inst, **({"logic": raw_lg} if collect_checkers else {}), "theory": th, "verdict": v, "times_ms": {}})
        if row["verdict"] not in ("sat", "unsat") and v in ("sat", "unsat"):
            row["verdict"] = v
        if stem not in sols_seen[arch_k]:
            sols_seen[arch_k].append(stem)

        solve_val = (r.get("solve_only_ms") if prefer_solve_only and r.get("solve_only_ms") is not None
                     else (r.get("solve_ms") if r.get("solve_ms") is not None else r.get("solve_emit_ms")))
        if v in ("sat", "unsat") and solve_val is not None:
            t_ms = float(solve_val)
            if (not strict_gt_zero or t_ms > 0.0) and t_ms <= eff_to_ms + 1e-3:
                row["times_ms"][stem] = t_ms

        if include_certified_curve and stem == "sun_qbe":
            if "sun_qbe_cert" not in sols_seen[arch_k]:
                sols_seen[arch_k].append("sun_qbe_cert")
            if v == "sat" and (not require_sat_model_ok or r.get("model_ok") is not False):
                sat_c = r.get("total_certified_ms") if r.get("total_certified_ms") is not None else (
                    r.get("solve_emit_ms") if r.get("solve_emit_ms") is not None else solve_val)
                if sat_c is not None and (not strict_gt_zero or float(sat_c) > 0.0) and float(sat_c) <= eff_to_ms + 1e-3:
                    row["times_ms"]["sun_qbe_cert"] = float(sat_c)
            elif v == "unsat" and r.get("check_rc") == 1:
                s_emit = r.get("solve_emit_ms")
                c_nat = chk_idx.get((norm_arch, inst), {}).get("sun_chk_qbe")
                if c_nat is None and r.get("check_native_ms") is not None:
                    c_nat = float(r["check_native_ms"])
                tot_ms = (float(s_emit) + float(c_nat) if (s_emit is not None and c_nat is not None)
                          else (float(r["total_certified_ms"]) if r.get("total_certified_ms") is not None else None))
                if tot_ms is not None and (not strict_gt_zero or tot_ms > 0.0) and tot_ms <= eff_to_ms + 1e-3:
                    row["times_ms"]["sun_qbe_cert"] = tot_ms

        if collect_checkers and v == "unsat" and r.get("check_rc") == 1:
            inline_map = chk_idx.get((norm_arch, inst), {})
            for chk_k, fld in asb_mod.CHECKER_LANE_FIELD_MAP.items():
                val = r.get(fld) if r.get(fld) is not None else inline_map.get(chk_k)
                if val is not None and float(val) > 0.0:
                    _rec_chk(arch_k, inst, raw_lg, th, cb, chk_k, float(val))

    return {
        "deduped": deduped,
        "x64_rows": list(by_arch["x64"].values()), "arm64_rows": list(by_arch["arm64"].values()),
        "x64_solvers": sols_seen["x64"], "arm64_solvers": sols_seen["arm64"],
        "x64_checker_rows": list(chk_by_arch["x64"].values()), "arm64_checker_rows": list(chk_by_arch["arm64"].values()),
        "x64_checkers": chks_seen["x64"], "arm64_checkers": chks_seen["arm64"],
        "cpu_raw": cpu_raw, "timeout_s": timeout_s, "commit": commit, "suite": suite,
    }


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
    stack, eps2 = [(0, len(pts) - 1)], eps * eps
    while stack:
        a, b = stack.pop()
        if b - a <= 1:
            continue
        x1, y1 = pts[a]
        dx, dy = pts[b][0] - x1, pts[b][1] - y1
        len2, max_d2, idx = dx * dx + dy * dy, -1.0, a
        for i in range(a + 1, b):
            px, py = pts[i]
            t = 0.0 if len2 == 0.0 else max(0.0, min(1.0, ((px - x1) * dx + (py - y1) * dy) / len2))
            d2 = (px - (x1 + t * dx)) ** 2 + (py - (y1 + t * dy)) ** 2
            if d2 > max_d2:
                max_d2, idx = d2, i
        if max_d2 > eps2:
            keep[idx] = True
            stack.extend(((a, idx), (idx, b)))
    return [p for p, k in zip(pts, keep) if k]


def dedup_rounded(pts: Sequence[tuple[float, float]]) -> list[tuple[float, float]]:
    """Collapse consecutive duplicate coordinates after 0.1px rounding."""
    rpts: list[tuple[float, float]] = []
    for x, y in pts:
        rx, ry = round(x, 1), round(y, 1)
        if not rpts or (rx != rpts[-1][0] or ry != rpts[-1][1]):
            rpts.append((rx, ry))
    return rpts


def encode_polyline(pts: Sequence[tuple[float, float]]) -> tuple[str, int]:
    """Encode pixel polyline using shortest `M`/`H`/`h`/`V`/`v`/`L`/`l` SVG commands."""
    if not pts:
        return "", 0
    rpts = dedup_rounded(pts)
    out, (cx, cy) = [f"M{fmt1(rpts[0][0])} {fmt1(rpts[0][1])}"], rpts[0]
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


def decimate_points_adaptive(
    pts: Sequence[tuple[float, float]], target_vertices: int, max_vertices: int,
    fixed_eps: float | None = None, *, keep_under_max: bool = False,
    small_smooth_threshold: int | None = 250, small_smooth_eps: float = 0.05,
    lo: float = 0.02, hi: float = 8.0, iters: int = 22, fallback_epsilons: Sequence[float] = (12.0, 20.0, 40.0),
) -> tuple[str, int]:
    """Simplify pixel polyline to `<= target_vertices` (hard cap `max_vertices`) via RDP search."""
    base = dedup_rounded(pts)
    if not base:
        return "", 0
    if fixed_eps is not None:
        return encode_polyline(rdp(base, fixed_eps) if len(base) > 20 and fixed_eps > 0.0 else base)
    if keep_under_max:
        if len(base) <= max_vertices:
            if small_smooth_threshold is not None and len(base) > small_smooth_threshold:
                return encode_polyline(rdp(base, small_smooth_eps))
            return encode_polyline(base)
    elif len(base) <= target_vertices:
        return encode_polyline(base)

    best_d, best_cnt = encode_polyline(rdp(base, hi))
    best_diff = abs(best_cnt - target_vertices)
    for _ in range(iters):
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
        for eps in fallback_epsilons:
            best_d, best_cnt = encode_polyline(rdp(base, eps))
            if best_cnt <= max_vertices:
                break
    return best_d, best_cnt


def decimate_step_points(sorted_times_ms: Sequence[float], max_vertices: int = 280) -> list[tuple[float, int]]:
    """Decimate sorted solve times `(t_ms, solved_count)` into `<= max_vertices` step vertices."""
    n = len(sorted_times_ms)
    if n == 0:
        return []
    max_pts = max(2, (max_vertices - 2) // 2)
    idxs = list(range(n)) if n <= max_pts else sorted({0, n - 1} | {min(n - 1, max(0, int(round(k * (n - 1) / (max_pts - 1))))) for k in range(1, max_pts - 1)})
    verts: list[tuple[float, int]] = [(sorted_times_ms[idxs[0]], 0)]
    prev_y = 0
    for idx in idxs:
        t, y = sorted_times_ms[idx], idx + 1
        if t > verts[-1][0]:
            verts.append((t, prev_y))
        verts.append((t, y))
        prev_y = y
    return verts


def build_step_pixel_points(
    sorted_times_ms: Sequence[float], n_total: int, t_min_ms: float, t_max_ms: float,
    px: float, py: float, pw: float, ph: float,
) -> list[tuple[float, float]]:
    """Map sorted times into exact monotonic pixel step points collapsed at 0.1px resolution."""
    if not sorted_times_ms or n_total <= 0:
        return []
    log_min, log_span = math.log10(t_min_ms), math.log10(t_max_ms) - math.log10(t_min_ms)
    y_of = lambda cnt: round(py + ph - ph * min(1.0, max(0.0, cnt / float(n_total))), 1)
    pts: list[tuple[float, float]] = [(round(px, 1), round(py + ph, 1))]
    prev_y, prev_x = y_of(0), round(px, 1)
    for idx, tm in enumerate(sorted_times_ms, start=1):
        nx = round(px + pw * (math.log10(min(t_max_ms, max(t_min_ms, tm))) - log_min) / log_span, 1)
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


def compact_path_d(
    d: str, is_curve: bool, target_vertices: int, max_vertices: int, fixed_eps: float | None
) -> tuple[str, int | None]:
    """Compact an SVG path `d` attribute, adaptively decimating survival curves."""
    if _ML_RE.match(d):
        pts = [(float(m.group(2)), float(m.group(3))) for m in _NUM_PAIR_RE.finditer(d)]
        if is_curve:
            return decimate_points_adaptive(
                pts, target_vertices, max_vertices, fixed_eps,
                keep_under_max=True, lo=0.01, hi=4.0, iters=20, fallback_epsilons=(8.0,),
            )
        eps = fixed_eps if fixed_eps is not None else 0.45
        enc, _ = encode_polyline(rdp(pts, eps) if len(pts) > 20 and eps > 0.0 else pts)
        return enc, None
    d2 = re.sub(r"\s+", " ", re.sub(r"-?\d+\.\d+", lambda m: fmt1(float(m.group(0))), d)).strip()
    return re.sub(r"\s*([MLHVCSQTAZmlhvcsqtaz])\s*", r"\1", d2), None


def compact_svg_text(
    raw_svg: str, target_vertices: int = DEFAULT_TARGET_VERTICES,
    max_vertices: int = DEFAULT_MAX_VERTICES, rdp_eps: float | None = None,
) -> str:
    """Compact Matplotlib SVG XML into a `< 40 KB` opaque-white self-contained document."""
    ET.register_namespace("", SVG_NS)
    ET.register_namespace("xlink", XLINK_NS)
    root = ET.fromstring(raw_svg)
    for el in [el for el in list(root) if el.tag == f"{{{SVG_NS}}}metadata"]:
        root.remove(el)

    def _ref_ids() -> set[str]:
        refs: set[str] = set()
        for el in root.iter():
            for k, v in el.attrib.items():
                refs.update(m.group(1) for m in re.finditer(r"url\(#([^)]+)\)", v))
                if k.endswith("href") and v.startswith("#"):
                    refs.add(v[1:])
        return refs

    curve_elems = {ch for g in root.iter(f"{{{SVG_NS}}}g") if g.get("id", "").startswith("survival_curve_") for ch in g if ch.tag == f"{{{SVG_NS}}}path"}
    for el in root.iter():
        if el.tag.split("}")[-1] == "path" and "d" in el.attrib:
            is_curve = el in curve_elems
            el.set("d", compact_path_d(el.attrib["d"], is_curve, target_vertices, max_vertices, rdp_eps)[0])
            if is_curve:
                el.set("data-survival-curve", "1")
        if "transform" in el.attrib:
            tr = re.sub(r"-?\d+\.\d+", lambda m: fmt1(float(m.group(0))), re.sub(r"rotate\(-?0(?:\.0+)?(?:\s+[-\d.]+\s+[-\d.]+)?\)", "", el.attrib["transform"].strip()).strip())
            if tr:
                el.set("transform", tr)
            else:
                del el.attrib["transform"]
        for attr in ("x", "y", "width", "height"):
            if attr in el.attrib and re.fullmatch(r"-?\d+\.\d+", el.attrib[attr]):
                el.set(attr, fmt1(float(el.attrib[attr])))

    defs_paths = {c.get("id", ""): c.get("d", "") for d in root.iter(f"{{{SVG_NS}}}defs") for c in d if c.get("id") and c.tag == f"{{{SVG_NS}}}path" and c.get("d")}

    def _set_kids(parent: ET.Element, kids: list[ET.Element]) -> None:
        if len(kids) != len(list(parent)) or any(a is not b for a, b in zip(kids, list(parent))):
            for ch in list(parent):
                parent.remove(ch)
            for ch in kids:
                parent.append(ch)

    def _merge_paths(parent: ET.Element) -> None:
        for ch in list(parent):
            _merge_paths(ch)
        new_ch: list[ET.Element] = []
        for ch in list(parent):
            if (ch.tag.split("}")[-1] == "g" and not ch.get("transform") and not ch.get("clip-path") and not ch.get("style")
                    and (ch.get("id", "").startswith(("xtick_", "ytick_", "line2d_", "patch_", "survival_curve_")) or not ch.get("id"))):
                sub = list(ch)
                if len(sub) == 1 and sub[0].tag.split("}")[-1] in ("path", "use"):
                    new_ch.append(sub[0])
                    continue
                if ch.get("id", "").startswith(("xtick_", "ytick_")) and all(s.tag.split("}")[-1] in ("g", "path", "use", "text") for s in sub):
                    for s in sub:
                        new_ch.extend(list(s) if (s.tag.split("}")[-1] == "g" and not any(s.get(a) for a in ("transform", "clip-path", "style"))) else [s])
                    continue
            new_ch.append(ch)
        _set_kids(parent, new_ch)

        replaced: list[ET.Element] = []
        for ch in list(parent):
            if ch.tag == f"{{{SVG_NS}}}use":
                href = ch.get(f"{{{XLINK_NS}}}href") or ch.get("href") or ""
                mt = re.fullmatch(r"M0 0([HV])([-\d.]+)", defs_paths.get(href[1:], "")) if href.startswith("#") else None
                if mt:
                    p_el = ET.Element(f"{{{SVG_NS}}}path", {"d": f"M{fmt1(float(ch.get('x', '0')))} {fmt1(float(ch.get('y', '0')))}{'v' if mt.group(1) == 'V' else 'h'}{fmt1(float(mt.group(2)))}"})
                    if ch.get("style"):
                        p_el.set("style", ch.get("style", ""))
                    replaced.append(p_el)
                    continue
            replaced.append(ch)
        _set_kids(parent, replaced)

        buckets, final_ch = {}, []
        for ch in list(parent):
            if ch.tag == f"{{{SVG_NS}}}path" and ch.get("data-survival-curve") != "1":
                st, cp, dv = ch.get("style", ""), ch.get("clip-path", ""), ch.get("d", "")
                if ("fill: none" in st or "fill:none" in st or ("stroke:" in st and "fill:" not in st)) and len(dv) <= 32 and "Q" not in dv and "C" not in dv:
                    if (st, cp) in buckets:
                        buckets[(st, cp)].set("d", buckets[(st, cp)].get("d", "") + dv)
                        continue
                    buckets[(st, cp)] = ch
            final_ch.append(ch)
        _set_kids(parent, final_ch)

    _merge_paths(root)
    refs = _ref_ids()
    for p in root.iter():
        for d in [c for c in p if c.tag == f"{{{SVG_NS}}}defs"]:
            for c in [c for c in list(d) if (c.get("id") and c.get("id") not in refs) or c.tag == f"{{{SVG_NS}}}style"]:
                d.remove(c)
            if len(d) == 0:
                p.remove(d)
    refs = _ref_ids()
    for el in root.iter():
        if el.get("id") and el.get("id") not in refs:
            del el.attrib["id"]

    style_counts: Counter[str] = Counter()
    for el in root.iter():
        if el.get("style"):
            st_n = re.sub(r"font:([^;]+)'DejaVu Sans'[^;]*", r"font:\1DejaVu Sans,sans-serif", re.sub(r"\s*;\s*", ";", re.sub(r"\s*:\s*", ":", el.get("style", "").strip())).rstrip(";"))
            el.set("style", st_n)
            style_counts[st_n] += 1
    css_rules, style_to_cls = [], {}
    for st_n, cnt in sorted(style_counts.items(), key=lambda kv: (-kv[1], kv[0])):
        if cnt >= 2 and len(st_n) > 10:
            style_to_cls[st_n] = f"s{len(style_to_cls)}"
            css_rules.append(f".{style_to_cls[st_n]}{{{st_n}}}")
    for el in root.iter():
        if el.get("style") in style_to_cls:
            el.set("class", style_to_cls[el.attrib.pop("style")])

    style_el = root.find(f"{{{SVG_NS}}}style")
    if style_el is None:
        style_el = ET.Element(f"{{{SVG_NS}}}style", {"type": "text/css"})
        root.insert(0, style_el)
    style_el.text = "*{stroke-linejoin:round;stroke-linecap:butt}" + "".join(css_rules)
    root.insert(1, ET.Element(f"{{{SVG_NS}}}rect", {"width": "100%", "height": "100%", "fill": "#ffffff"}))
    for el in root.iter():
        if el.tag not in (f"{{{SVG_NS}}}text", f"{{{SVG_NS}}}style") and el.text and not el.text.strip():
            el.text = None
        if el.tail and not el.tail.strip():
            el.tail = None
    xml_str = "\n".join(line.rstrip() for line in ET.tostring(root, encoding="unicode", xml_declaration=False).replace("><", ">\n<").splitlines()) + "\n"
    ET.fromstring(xml_str)
    return xml_str


def render_dual_arch_panel_svg(
    out: list[str], px: float, py: float, pw: float, ph: float, *,
    panel_id: str, title: str, keys: Sequence[str], summary: dict[str, dict[str, Any]],
    style_fn: Callable[[str, int], dict[str, Any]], n_total: int,
    t_min_ms: float, t_max_ms: float, x_ticks_ms: Sequence[float] | None,
    x_label: str = "", y_steps: int = 5,
    show_left_y: bool = True, show_right_y: bool = False,
    left_y_label: str = "", right_y_label: str = "",
    y_left_mode: str = "pct", show_timeout_line: bool = True,
    show_legend: bool = True, legend_mode: str = "solver", legend_loc: str = "bottom_right",
    draw_endpoints: bool = True, target_vertices: int = DEFAULT_TARGET_VERTICES,
    max_vertices: int = DEFAULT_MAX_VERTICES, rdp_eps: float | None = None,
    curve_css_map: dict[tuple[str, str, str], str] | None = None,
) -> None:
    """Render one log-x survival curve panel with axes, gridlines, decimated curves, and legend."""
    log_min = math.log10(t_min_ms)
    log_span = math.log10(t_max_ms) - log_min
    x_of = lambda tm: px + pw * (math.log10(min(t_max_ms, max(t_min_ms, tm))) - log_min) / log_span
    ticks = list(x_ticks_ms) if x_ticks_ms is not None else [
        10.0 ** e for e in range(int(math.ceil(log_min)), int(math.floor(math.log10(t_max_ms))) + 1)
    ]

    out.append(f'<rect x="{fmt1(px)}" y="{fmt1(py)}" width="{fmt1(pw)}" height="{fmt1(ph)}" class="pnl"/>')
    out.append(f'<text x="{fmt1(px + pw / 2.0)}" y="{fmt1(py - 8.0)}" class="pt">{xml_escape(title)}</text>')
    h_cmds, t_cmds = [], []
    for k in range(y_steps + 1):
        pct = 100.0 * k / y_steps
        yy = py + ph - ph * (pct / 100.0)
        h_cmds.append(f"M{fmt1(px)} {fmt1(yy)}h{fmt1(pw)}")
        if show_left_y:
            t_cmds.append(f"M{fmt1(px)} {fmt1(yy)}h-3.5")
            lbl_l = f"{int(round(n_total * k / y_steps)):,}" if y_left_mode == "count" else f"{pct:g}%"
            out.append(f'<text x="{fmt1(px - 6.0)}" y="{fmt1(yy + 3.0)}" class="tkr">{lbl_l}</text>')
        if show_right_y:
            t_cmds.append(f"M{fmt1(px + pw)} {fmt1(yy)}h3.5")
            out.append(f'<text x="{fmt1(px + pw + 6.0)}" y="{fmt1(yy + 3.0)}" class="tkl">{int(round(n_total * k / y_steps)):,}</text>')
    for tk in ticks:
        xx = x_of(tk)
        h_cmds.append(f"M{fmt1(xx)} {fmt1(py)}v{fmt1(ph)}")
        t_cmds.append(f"M{fmt1(xx)} {fmt1(py + ph)}v3.5")
        lbl = f"{tk:g}ms" if tk < 1000.0 else f"{tk / 1000.0:g}s"
        out.append(f'<text x="{fmt1(xx)}" y="{fmt1(py + ph + 12.0)}" class="tk">{lbl}</text>')
    out.extend([
        f'<path d="{"".join(h_cmds)}" class="g"/>',
        f'<path d="{"".join(t_cmds)}" class="tx"/>',
        f'<path d="M{fmt1(px)} {fmt1(py)}v{fmt1(ph)}h{fmt1(pw)}M{fmt1(px + pw)} {fmt1(py)}v{fmt1(ph)}" class="ax"/>',
    ])
    if show_timeout_line:
        x_to = x_of(t_max_ms)
        out.extend([
            f'<path d="M{fmt1(x_to)} {fmt1(py)}v{fmt1(ph)}" class="to"/>',
            f'<text x="{fmt1(x_to - 4.0)}" y="{fmt1(py + 14.0)}" class="tol" transform="rotate(-90 {fmt1(x_to - 4.0)} {fmt1(py + 14.0)})">{xml_escape(f"timeout ({t_max_ms / 1000.0:g}s)")}</text>',
        ])
    if x_label:
        out.append(f'<text x="{fmt1(px + pw / 2.0)}" y="{fmt1(py + ph + 23.5)}" class="al">{xml_escape(x_label)}</text>')
    if show_left_y and left_y_label:
        cy = py + ph / 2.0
        out.append(f'<text x="14" y="{fmt1(cy)}" class="al" transform="rotate(-90 14 {fmt1(cy)})">{xml_escape(left_y_label)}</text>')
    if show_right_y and right_y_label:
        cy, rx = py + ph / 2.0, px + pw + 50.0
        out.append(f'<text x="{fmt1(rx)}" y="{fmt1(cy)}" class="al" transform="rotate(-90 {fmt1(rx)} {fmt1(cy)})">{xml_escape(right_y_label)}</text>')

    def _cls(st: dict[str, Any]) -> str:
        ck = (str(st["color"]), str(st["dash"]), str(st.get("width", "1.9")))
        return f'class="{curve_css_map[ck]}"' if curve_css_map and ck in curve_css_map else (
            f'fill="none" stroke="{ck[0]}" stroke-width="{ck[2]}"' + (f' stroke-dasharray="{ck[1]}"' if ck[1] else "")
        )

    for idx, key in sorted(enumerate(keys), key=lambda item: style_fn(item[1], item[0]).get("zorder", 2)):
        st, stats = style_fn(key, idx), summary.get(key)
        if not stats or not stats["times_ms"]:
            continue
        pts = build_step_pixel_points(stats["times_ms"], n_total, t_min_ms, t_max_ms, px, py, pw, ph)
        d_str, _ = decimate_points_adaptive(pts, target_vertices, max_vertices, rdp_eps)
        if d_str:
            out.append(f'<path data-survival-curve="1" data-panel="{xml_escape(panel_id)}" data-solver="{xml_escape(key)}" d="{d_str}" {_cls(st)}/>')
            if draw_endpoints:
                out.append(f'<circle cx="{fmt1(pts[-1][0])}" cy="{fmt1(pts[-1][1])}" r="2" fill="{st["color"]}"/>')

    if not show_legend or not keys:
        return
    leg_lines: list[tuple[str, dict[str, Any]]] = []
    for idx, key in enumerate(keys):
        st, stats = style_fn(key, idx), summary.get(key)
        if not stats:
            continue
        if legend_mode == "compact":
            wgm_t = f"W-GM {stats['w_gm']:.2f}x" if stats.get("w_gm") is not None else "W-GM n/a"
            wam_t = f"W-AM {stats['w_am']:.2f}x" if stats.get("w_am") is not None else "W-AM n/a"
            txt = f"{st['label']}: {stats['solved']}/{stats['n_total']} ({wgm_t}, {wam_t})"
        elif legend_mode == "solver":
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
        box_w = min(pw - 8.0, max(205.0, max(len(t) for t, _ in leg_lines) * 3.35 + 24.0))
        box_h = 6.0 + row_h * len(leg_lines)
        lx = (px + 8.0) if legend_loc == "top_left" else (px + pw - box_w - 4.0)
        ly = (py + 8.0) if legend_loc == "top_left" else (py + ph - box_h - 4.0)
        out.append(f'<rect x="{fmt1(lx)}" y="{fmt1(ly)}" width="{fmt1(box_w)}" height="{fmt1(box_h)}" rx="2.5" class="lb"/>')
        for idx, (txt, st) in enumerate(leg_lines):
            ry = ly + 10.5 + idx * row_h
            out.append(f'<path d="M{fmt1(lx + 5.0)} {fmt1(ry - 2.6)}h14" {_cls(st)}/>')
            out.append(f'<text x="{fmt1(lx + 22.0)}" y="{fmt1(ry)}" class="lg">{xml_escape(txt)}</text>')


def tighten_svg_to_budget(
    build_fn: Callable[[int], str], start_val: int, min_val: int, *,
    factor: float = 0.72, max_bytes: int = MAX_SVG_BYTES,
) -> str:
    """Iteratively shrink vertex target until UTF-8 SVG size fits under `max_bytes`."""
    cur = start_val
    while True:
        svg = build_fn(cur)
        if len(svg.encode("utf-8")) <= max_bytes or cur <= min_val:
            return svg
        cur = max(min_val, int(cur * factor))


def verify_survival_roundtrip(
    render_fn: Callable[[dict[str, Any]], str], dataset: dict[str, Any],
    export_load_fn: Callable[[Path, dict[str, Any]], tuple[dict[str, Any], dict[str, Any]]], *,
    require_w_am: bool = True, max_vertices: int = DEFAULT_MAX_VERTICES,
) -> tuple[str, dict[str, Any]]:
    """Verify SVG determinism, strict invariants, and temporary-dir `.csv.xz` round-trip."""
    import tempfile
    svg1, svg2 = render_fn(dataset), render_fn(dataset)
    if svg1 != svg2:
        raise AssertionError("Non-deterministic SVG output across identical renders")
    info = validate_svg_document(svg1, max_vertices=max_vertices)
    if "W-GM" not in svg1 or (require_w_am and "W-AM" not in svg1):
        raise AssertionError("SVG missing explicit W-GM or W-AM ratio label")
    with tempfile.TemporaryDirectory() as td:
        mf, ds_rt = export_load_fn(Path(td), dataset)
        validate_svg_document(render_fn(ds_rt), max_vertices=max_vertices)
    return svg1, mf, info


def handle_svg_invariant_arg(
    svg_path: Path, check_invariants: bool, *, max_vertices: int = DEFAULT_MAX_VERTICES, require_white_bg: bool = True
) -> int:
    """Validate an existing `--svg` file when paired with `--check-invariants`."""
    if not check_invariants:
        raise ValueError("--svg is only supported together with --check-invariants")
    info = validate_svg_document(svg_path.read_text(encoding="utf-8"), max_vertices=max_vertices, require_white_bg=require_white_bg)
    print(json.dumps({"svg": str(svg_path), "invariants_ok": True, **info}))
    return 0


def add_common_solver_map_and_meta_args(
    ap: argparse.ArgumentParser, *, default_x64_cpu: str | None = None, default_arm64_cpu: str | None = None,
    timeout_help: str = "Wall timeout in seconds.", gm_floor_default: float = DEFAULT_GM_FLOOR_MS,
) -> None:
    """Register shared `--solvers`, `--solver-map`, `--solver-label`, CPU, and timeout CLI flags."""
    ap.add_argument("--solvers", nargs="+", default=None, help="Ordered subset of solver keys to include.")
    ap.add_argument("--solver-map", nargs="+", default=None, help="Optional solver rename mappings (`raw=canonical` or `arch:raw=canonical`).")
    ap.add_argument("--solver-label", nargs="+", default=None, help="Optional label overrides (`key=Display Label`).")
    ap.add_argument("--commit", default=None, help="Short commit SHA.")
    ap.add_argument("--suite", default=None, help="Suite title label.")
    ap.add_argument("--x64-cpu", default=default_x64_cpu, help=f"x86-64 CPU label (default: {DEFAULT_X64_CPU!r}).")
    ap.add_argument("--arm64-cpu", default=default_arm64_cpu, help=f"AArch64 CPU label (default: {DEFAULT_ARM64_CPU!r}).")
    ap.add_argument("--timeout", type=float, default=None, help=timeout_help)
    ap.add_argument("--gm-floor-ms", type=float, default=gm_floor_default, help="W-GM floor in ms.")


def add_common_plot_output_args(
    ap: argparse.ArgumentParser, *, default_git_ref: str = DEFAULT_GIT_REF,
    target_vertices_default: int = DEFAULT_TARGET_VERTICES, max_vertices_default: int = DEFAULT_MAX_VERTICES,
    out_required: bool = False, out_flags: tuple[str, ...] = ("-o", "--out", "--output"),
) -> None:
    """Register shared `--results-dir`, `--git-*`, vertex cap, and `-o/--out` plot CLI flags."""
    ap.add_argument("--results-dir", type=Path, default=None, help="Directory containing manifest.json + `.csv.xz` / `.csv`.")
    ap.add_argument("--git-ref", default=default_git_ref, help=f"Git ref holding artifacts (default: {default_git_ref!r}).")
    ap.add_argument("--git-path", default=None, help="Path under `--git-ref`, read via `git show`.")
    ap.add_argument("--git-repo", type=Path, default=Path("."), help="Git repository root.")
    ap.add_argument("--title", default=None, help="Optional main title override.")
    ap.add_argument("--target-vertices", type=int, default=target_vertices_default, help="Target vertices per curve.")
    ap.add_argument("--max-vertices", type=int, default=max_vertices_default, help="Hard vertex cap (<= 400).")
    ap.add_argument("--rdp-tol", type=float, default=None, help="Optional fixed RDP tolerance in points.")
    ap.add_argument(*out_flags, dest="out", type=Path, required=out_required, default=None, help="Output SVG file path.")
