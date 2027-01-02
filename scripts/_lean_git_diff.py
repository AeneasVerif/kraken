"""Git-diff Lean edit-kind classification helpers extracted from `lean_imports.py`."""

from __future__ import annotations

import subprocess
from collections.abc import Callable, Sequence
from pathlib import Path


def classify_git_edit_kind_with(
    root: Path,
    rel_str: str,
    base: str | None,
    run_git: Callable[..., subprocess.CompletedProcess],
    classify_diff: Callable[[str, str], str],
) -> str:
    """Classify a workspace `.lean` file against `base` as `'proof'` or `'olean'`."""
    if not base:
        return "olean"
    base_ref = base
    if run_git(root, "rev-parse", "--verify", f"{base}^{{commit}}").returncode != 0:
        return "olean"
    mb = run_git(root, "merge-base", base, "HEAD")
    if mb.returncode == 0 and mb.stdout.strip():
        base_ref = mb.stdout.strip()
    old = run_git(root, "show", f"{base_ref}:{rel_str}")
    if old.returncode != 0:
        return "olean"
    p = root / rel_str
    if not p.is_file():
        return "olean"
    return classify_diff(old.stdout, p.read_text(encoding="utf-8"))


def classify_git_edit_kinds_with(
    root: Path,
    rel_strs: Sequence[str],
    base: str | None,
    run_git: Callable[..., subprocess.CompletedProcess],
    classify_diff: Callable[[str, str], str],
) -> dict[str, str]:
    """Batch-classify workspace `.lean` files against `base` as `'proof'` or `'olean'`."""
    rels = list(rel_strs)
    out: dict[str, str] = {r: "olean" for r in rels}
    if not rels or not base:
        return out
    if run_git(root, "rev-parse", "--verify", f"{base}^{{commit}}").returncode != 0:
        return out
    base_ref = base
    mb = run_git(root, "merge-base", base, "HEAD")
    if mb.returncode == 0 and mb.stdout.strip():
        base_ref = mb.stdout.strip()
    payload = ("\n".join(f"{base_ref}:{r}" for r in rels) + "\n").encode("utf-8")
    proc = subprocess.run(
        ["git", "-C", str(root), "cat-file", "--batch"],
        input=payload,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        return out
    raw = proc.stdout
    pos = 0
    for rel in rels:
        nl = raw.find(b"\n", pos)
        if nl == -1:
            break
        hdr = raw[pos:nl]
        pos = nl + 1
        if hdr.endswith(b" missing") or hdr.endswith(b" ambiguous"):
            continue
        parts = hdr.rsplit(b" ", 2)
        if len(parts) != 3:
            break
        obj_type, size_b = parts[1], parts[2]
        try:
            size = int(size_b)
        except ValueError:
            break
        body = raw[pos : pos + size]
        pos += size + 1
        if obj_type != b"blob":
            continue
        p = root / rel
        if not p.is_file():
            continue
        out[rel] = classify_diff(
            body.decode("utf-8", errors="replace"), p.read_text(encoding="utf-8")
        )
    return out
