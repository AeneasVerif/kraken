"""Core data models and cached import-loading helper for the firewall linter."""

from __future__ import annotations

import sys
from dataclasses import dataclass, field
from pathlib import Path

_SCRIPTS_DIR = str(Path(__file__).resolve().parent.parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from lean_imports import ImportStmt, parse_imports  # noqa: E402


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


def load_imports(path: Path, cache: dict[Path, list[ImportStmt]]) -> list[ImportStmt]:
    """Read and cache parsed Lean imports for `path`."""
    if path not in cache:
        _, imps = parse_imports(path)
        cache[path] = imps
    return cache[path]
