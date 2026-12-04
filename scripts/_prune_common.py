#!/usr/bin/env python3
"""Shared git-root, CLI, pruning-loop, and output helpers for `prune_*.py`."""

from __future__ import annotations

import argparse
from collections.abc import Callable, Iterable
import json
from pathlib import Path
import subprocess
from typing import TypeVar

MIB = float(1024**2)
GIB = float(1024**3)

_T = TypeVar("_T")


def is_bare_git_dir(repo: Path) -> bool:
    """Return True if `repo` is a bare git directory (without `.git` subdir)."""
    return (
        (repo / "objects").is_dir()
        and (repo / "HEAD").is_file()
        and not (repo / ".git").exists()
    )


def git_base_cmd(repo: Path, *args: str) -> list[str]:
    """Build `git` argv handling bare repos under `safe.bareRepository=explicit`."""
    if is_bare_git_dir(repo):
        return ["git", "--git-dir", str(repo), *args]
    return ["git", "-C", str(repo), *args]


def resolve_repo_root(
    raw_root: str | None,
    *,
    allow_bare: bool = False,
    require_worktree: bool = True,
) -> Path:
    """Resolve git worktree top-level (or bare git dir when `allow_bare=True`)."""
    start = Path(raw_root).resolve() if raw_root else Path.cwd().resolve()
    if allow_bare and is_bare_git_dir(start):
        return start
    res = subprocess.run(
        ["git", "-C", str(start), "rev-parse", "--show-toplevel"],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode == 0 and res.stdout.strip():
        return Path(res.stdout.strip()).resolve()
    if not require_worktree:
        return start
    msg = res.stderr.strip() or f"not a git worktree: {start}"
    raise RuntimeError(msg)


def path_variants(path: Path) -> list[Path]:
    """Return `[path]` plus `path.resolve()` when `path` exists."""
    variants = [path]
    if path.exists():
        resolved = path.resolve()
        if resolved != path:
            variants.append(resolved)
    return variants


def apply_prune_actions(
    items: Iterable[_T],
    action_fn: Callable[[_T], None],
    *,
    path_fn: Callable[[_T], str],
) -> tuple[list[_T], list[dict[str, str]]]:
    """Apply `action_fn` across `items`, returning `(succeeded, errors)`."""
    succeeded: list[_T] = []
    errors: list[dict[str, str]] = []
    for item in items:
        try:
            action_fn(item)
            succeeded.append(item)
        except (OSError, ValueError, RuntimeError) as exc:
            errors.append({"path": path_fn(item), "error": str(exc)})
    return succeeded, errors


def build_prune_parser(
    description: str,
    *,
    root_help: str,
    dry_run_help: str,
    apply_help: str,
) -> argparse.ArgumentParser:
    """Build an `ArgumentParser` pre-populated with `--root`, `--dry-run`/`--apply`, `--json`."""
    ap = argparse.ArgumentParser(description=description)
    ap.add_argument("--root", default=None, help=root_help)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help=dry_run_help)
    mode.add_argument("--apply", action="store_true", help=apply_help)
    ap.add_argument("--json", action="store_true", help="Emit machine-readable JSON output.")
    return ap


def build_summary_base(
    *,
    apply: bool,
    errors: list[dict[str, str]],
    **fields: object,
) -> dict[str, object]:
    """Assemble common summary fields (`mode`, caller fields, `errors`)."""
    return {"mode": "apply" if apply else "dry-run", **fields, "errors": errors}


def emit_prune_output(
    summary: dict[str, object],
    human_fn: Callable[[], str],
    *,
    as_json: bool,
) -> int:
    """Print JSON or human report and return non-zero iff `summary['errors']` is non-empty."""
    print(json.dumps(summary, indent=2) if as_json else human_fn())
    errors = summary.get("errors")
    return 1 if errors else 0
