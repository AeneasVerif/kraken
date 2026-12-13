"""Core data models and cached import-loading helper for the firewall linter."""

from __future__ import annotations

import os
import sys
from dataclasses import dataclass, field
from pathlib import Path

_SCRIPTS_DIR = str(Path(__file__).resolve().parent.parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from lean_imports import ImportStmt, _map_fork_or_inline, parse_imports  # noqa: E402

_PREWARM_ROOT_PFX: str = ""


def _parse_imports_worker(rel: str) -> list[ImportStmt]:
    _, imps = parse_imports(_PREWARM_ROOT_PFX + rel)
    return imps


def prewarm_import_cache(
    pfx: str,
    rel_files: list[str],
    cache: dict[str, list[ImportStmt]],
    *,
    threshold: int = 256,
) -> None:
    """Populate `cache` for uncached files, using fork parallelism for large batches."""
    global _PREWARM_ROOT_PFX
    missing = [
        r
        for r in rel_files
        if (pfx + r) not in cache and r != "lakefile.lean" and not r.endswith("/lakefile.lean")
    ]
    if not missing:
        return
    if len(missing) < threshold:
        for rel in missing:
            load_imports(pfx + rel, cache)
        return
    prev_pfx = _PREWARM_ROOT_PFX
    _PREWARM_ROOT_PFX = pfx
    try:
        parsed = _map_fork_or_inline(
            _parse_imports_worker, missing, threshold=threshold, chunksize=128
        )
    finally:
        _PREWARM_ROOT_PFX = prev_pfx
    for rel, imps in zip(missing, parsed):
        cache[pfx + rel] = imps


@dataclass
class Violation:
    """Single firewall leak violation within a leak group."""

    leak_id: str
    file: str
    line: int
    module: str
    kind: str
    detail: str


@dataclass
class LeakGroupReport:
    """Summary of one firewall leak category (L1-L5, D1-D2, P-Ref/P-Spec, H1, M1-M6)."""

    leak_id: str
    label: str
    files: list[str]
    missing_files: list[str] = field(default_factory=list)
    violations: list[Violation] = field(default_factory=list)
    report_only: bool = False


def root_prefix(root: Path | str) -> str:
    """Return `str` prefix matching `os.fspath(Path(root) / rel)` when concatenated with `rel`."""
    root_str = root if isinstance(root, str) else os.fspath(root)
    if not root_str or root_str == ".":
        return ""
    return root_str if root_str.endswith("/") else root_str + "/"


def rel_stem(rel: str) -> str:
    """Return the filename stem of POSIX relative path `rel` without creating a `Path`."""
    base = rel.rsplit("/", 1)[-1]
    if base.endswith(".lean"):
        return base[:-5]
    dot = base.rfind(".")
    return base[:dot] if dot > 0 else base


def load_imports(
    path: Path | str, cache: dict[str, list[ImportStmt]]
) -> list[ImportStmt]:
    """Read and cache parsed Lean imports for `path` using `str` keys."""
    key = path if isinstance(path, str) else os.fspath(path)
    imps = cache.get(key)
    if imps is None:
        _, imps = parse_imports(key)
        cache[key] = imps
    return imps


def load_module_imports(
    root_pfx: str,
    mod: str,
    cache: dict[str, list[ImportStmt]],
    path_exists: dict[str, bool] | None = None,
) -> list[ImportStmt] | None:
    """Resolve `mod` under `root_pfx` and return its cached imports, or `None` if absent."""
    path_str = root_pfx + mod.replace(".", "/") + ".lean"
    imps = cache.get(path_str)
    if imps is not None:
        return imps
    if path_exists is not None:
        exists = path_exists.get(path_str)
        if exists is None:
            exists = os.path.isfile(path_str)
            path_exists[path_str] = exists
        if not exists:
            return None
    elif not os.path.isfile(path_str):
        return None
    _, imps = parse_imports(path_str)
    cache[path_str] = imps
    return imps
