#!/usr/bin/env python3
"""Safe stale `.lake/build` artifact pruning tool (G5-A3).

Default mode is strictly `--dry-run` (`0` filesystem mutations).
With `--apply`, removes ONLY orphaned per-module build artifacts under
`<root>/.lake/build/{lib/lean,ir}` whose corresponding source `.lean` file
no longer exists in `git ls-files --cached -- '*.lean'`:

  - `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.ir.sig`,
    `.trace`, and their `.hash` / `.olean.private.tmp.<pid>` siblings under
    `.lake/build/lib/lean/`
  - `.c`, `.c.hash`, `.c.o.export*`, `.c.o.noexport*`, and `.setup.json` under
    `.lake/build/ir/`

Safety guards:
  - Fails closed (`0` deletions) if `git ls-files` fails or returns 0 files.
  - NEVER touches `bv_decide_qbe/` (or any `--build-dir` inside it).
  - NEVER touches `.lake/packages/`, `.lake/manifest.json`, `.lake/build/bin/`,
    `.lake/build/lib/*.a*`, or unrecognized non-module files.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _prune_common import (  # noqa: E402
    MIB,
    apply_prune_actions,
    build_prune_parser,
    build_summary_base,
    emit_prune_output,
    resolve_repo_root as _resolve_repo_root,
)

LIB_LEAN_SUFFIXES: tuple[str, ...] = tuple(
    sorted(
        (
            ".olean.private.hash",
            ".olean.private",
            ".olean.server.hash",
            ".olean.server",
            ".olean.hash",
            ".olean",
            ".ilean.hash",
            ".ilean",
            ".ir.sig.hash",
            ".ir.sig",
            ".ir.hash",
            ".ir",
            ".trace",
        ),
        key=len,
        reverse=True,
    )
)

IR_SUFFIXES: tuple[str, ...] = tuple(
    sorted(
        (
            ".c.o.export.hash",
            ".c.o.export.trace",
            ".c.o.export",
            ".c.o.noexport.hash",
            ".c.o.noexport.trace",
            ".c.o.noexport",
            ".c.hash",
            ".c",
            ".setup.json",
        ),
        key=len,
        reverse=True,
    )
)

TMP_PRIVATE_RE = re.compile(r"\.olean\.private\.tmp\.\d+$")


@dataclass
class StaleArtifact:
    """Single orphaned per-module artifact under `.lake/build`."""

    area: str  # "lib/lean" | "ir"
    rel_path: str
    module_stem: str
    suffix: str
    size_bytes: int
    untracked_on_disk: bool


def resolve_repo_root(raw_root: str | None) -> Path:
    """Resolve the git worktree top-level directory from `raw_root` or cwd."""
    return _resolve_repo_root(raw_root, allow_bare=False, require_worktree=True)


def validate_build_dir(repo_root: Path, raw_build_dir: str | None) -> Path:
    """Resolve `.lake/build` and guard against `bv_decide_qbe/` or repo escape."""
    build_dir = (
        Path(raw_build_dir).resolve()
        if raw_build_dir
        else (repo_root / ".lake" / "build").resolve()
    )
    for sub_name in ("bv_decide_qbe", "sundance_tactic", "tier1", "attest", "native"):
        sub_dir = (repo_root / sub_name).resolve()
        if build_dir == sub_dir or build_dir.is_relative_to(sub_dir):
            raise ValueError(
                f"refusing to scan protected subproject build dir: {build_dir}"
            )
    if build_dir.name != "build" and not (build_dir / "lib").exists():
        raise ValueError(
            f"build-dir does not look like a Lake build dir: {build_dir}"
        )
    return build_dir


def load_tracked_lean_sources(repo_root: Path) -> set[str]:
    """Return tracked `.lean` paths (POSIX relative) excluding `bv_decide_qbe/`."""
    res = subprocess.run(
        ["git", "-C", str(repo_root), "ls-files", "--cached", "-z", "--", "*.lean"],
        capture_output=True,
        check=False,
    )
    if res.returncode != 0:
        err = res.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"git ls-files failed: {err}")
    entries = [
        e for e in res.stdout.decode("utf-8", errors="replace").split("\0") if e
    ]
    tracked = {
        e
        for e in entries
        if not e.startswith(("bv_decide_qbe/", "sundance_tactic/", "tier1/", "attest/", "native/"))
    }
    if not tracked:
        raise RuntimeError(
            f"git ls-files returned zero tracked .lean sources under {repo_root}"
        )
    return tracked


def strip_artifact_suffix(
    rel_posix: str,
    suffixes: tuple[str, ...],
    *,
    allow_tmp: bool,
) -> tuple[str, str] | None:
    """Split `<ModPath><suffix>` into `(ModPath, suffix)` or `None`."""
    for sfx in suffixes:
        if rel_posix.endswith(sfx) and len(rel_posix) > len(sfx):
            return rel_posix[: -len(sfx)], sfx
    if allow_tmp:
        match = TMP_PRIVATE_RE.search(rel_posix)
        if match and match.start() > 0:
            return rel_posix[: match.start()], match.group(0)
    return None


def scan_area(
    repo_root: Path,
    area_dir: Path,
    area_name: str,
    suffixes: tuple[str, ...],
    tracked: set[str],
    *,
    allow_tmp: bool,
    keep_untracked: bool,
) -> tuple[list[StaleArtifact], list[str], int]:
    """Scan `lib/lean` or `ir` for orphaned module artifacts without mutating."""
    stale: list[StaleArtifact] = []
    skipped_unknown: list[str] = []
    scanned_count = 0
    if not area_dir.is_dir():
        return stale, skipped_unknown, scanned_count

    area_resolved = area_dir.resolve()
    repo_root_str = os.fspath(repo_root)
    # Walk from area_resolved skipping all symlinks so every visited path stays within area_resolved.
    stack: list[tuple[str, str]] = [(os.fspath(area_resolved), "")]
    while stack:
        dir_path, rel_prefix = stack.pop()
        with os.scandir(dir_path) as it:
            for entry in it:
                if entry.is_symlink():
                    continue
                rel = f"{rel_prefix}/{entry.name}" if rel_prefix else entry.name
                if entry.is_dir(follow_symlinks=False):
                    stack.append((entry.path, rel))
                    continue
                if not entry.is_file(follow_symlinks=False):
                    continue
                scanned_count += 1
                parsed = strip_artifact_suffix(rel, suffixes, allow_tmp=allow_tmp)
                if parsed is None:
                    skipped_unknown.append(f"{area_name}/{rel}")
                    continue
                mod_stem, sfx = parsed
                src_rel = f"{mod_stem}.lean"
                if src_rel in tracked:
                    continue
                untracked_on_disk = os.path.isfile(os.path.join(repo_root_str, src_rel))
                if keep_untracked and untracked_on_disk:
                    continue
                stale.append(
                    StaleArtifact(
                        area=area_name,
                        rel_path=f"{area_name}/{rel}",
                        module_stem=mod_stem,
                        suffix=sfx,
                        size_bytes=entry.stat(follow_symlinks=False).st_size,
                        untracked_on_disk=untracked_on_disk,
                    )
                )
    stale.sort(key=lambda item: item.rel_path.split("/"))
    skipped_unknown.sort(key=lambda rel: rel.split("/"))
    return stale, skipped_unknown, scanned_count


def _prune_empty_children(dir_path: str) -> int:
    removed = 0
    try:
        with os.scandir(dir_path) as it:
            entries = list(it)
    except OSError:
        return 0
    for entry in entries:
        if not entry.is_symlink() and entry.is_dir(follow_symlinks=False):
            removed += _prune_empty_children(entry.path)
            try:
                with os.scandir(entry.path) as sub:
                    is_empty = next(sub, None) is None
                if is_empty:
                    os.rmdir(entry.path)
                    removed += 1
            except OSError:
                continue
    return removed


def remove_empty_subdirs(area_dir: Path) -> int:
    """Remove empty directories strictly beneath `area_dir` (bottom-up)."""
    if not area_dir.is_dir():
        return 0
    return _prune_empty_children(os.fspath(area_dir))


def apply_pruning(
    build_dir: Path, stale: list[StaleArtifact]
) -> tuple[int, int, list[dict[str, str]]]:
    """Delete approved orphaned artifact files and empty subdirs."""
    build_resolved = build_dir.resolve()
    allowed_roots = (
        (build_dir / "lib" / "lean").resolve(),
        (build_dir / "ir").resolve(),
    )

    def unlink_stale(item: StaleArtifact) -> None:
        target = build_dir / item.rel_path
        resolved = target.resolve()
        if not resolved.is_relative_to(build_resolved):
            raise ValueError(f"path escaped build dir: {target}")
        if not any(resolved.is_relative_to(r) for r in allowed_roots):
            raise ValueError(f"path outside lib/lean or ir: {target}")
        target.unlink()

    removed, errors = apply_prune_actions(
        stale, unlink_stale, path_fn=lambda item: str(build_dir / item.rel_path)
    )
    remove_empty_subdirs(build_dir / "lib" / "lean")
    remove_empty_subdirs(build_dir / "ir")
    return len(removed), sum(item.size_bytes for item in removed), errors


def build_summary(
    *,
    repo_root: Path,
    build_dir: Path,
    apply: bool,
    keep_untracked: bool,
    tracked_count: int,
    scanned_count: int,
    stale: list[StaleArtifact],
    skipped_unknown: list[str],
    deleted_files: int,
    deleted_bytes: int,
    errors: list[dict[str, str]],
) -> dict[str, object]:
    """Build structured JSON/human summary report."""
    total_bytes = sum(s.size_bytes for s in stale)
    stale_modules = sorted({s.module_stem for s in stale})
    by_prefix: Counter[str] = Counter()
    bytes_by_prefix: Counter[str] = Counter()
    by_suffix: Counter[str] = Counter()
    untracked_hits = sorted(
        {s.module_stem for s in stale if s.untracked_on_disk}
    )

    for item in stale:
        top = item.module_stem.split("/", 1)[0]
        by_prefix[top] += 1
        bytes_by_prefix[top] += item.size_bytes
        sfx_key = ".olean.private.tmp.*" if ".tmp." in item.suffix else item.suffix
        by_suffix[sfx_key] += 1

    return build_summary_base(
        apply=apply,
        errors=errors,
        repo_root=str(repo_root),
        build_dir=str(build_dir),
        build_dir_exists=build_dir.is_dir(),
        keep_untracked=keep_untracked,
        tracked_lean_count=tracked_count,
        scanned_file_count=scanned_count,
        stale_file_count=len(stale),
        stale_module_count=len(stale_modules),
        stale_bytes=total_bytes,
        stale_mib=round(total_bytes / MIB, 2),
        untracked_on_disk_modules=untracked_hits,
        skipped_unknown_count=len(skipped_unknown),
        skipped_unknown_sample=skipped_unknown[:20],
        by_prefix_files=dict(sorted(by_prefix.items())),
        by_prefix_mib={
            k: round(v / MIB, 2) for k, v in sorted(bytes_by_prefix.items())
        },
        by_suffix_files=dict(sorted(by_suffix.items())),
        sample_stale_modules=stale_modules[:30],
        deleted_files=deleted_files,
        deleted_bytes=deleted_bytes,
        deleted_mib=round(deleted_bytes / MIB, 2),
    )


def format_human(summary: dict[str, object], stale: list[StaleArtifact], verbose: bool) -> str:
    """Format concise human-readable report."""
    lines = [
        f"prune_lake_stale ({summary['mode']}, build_dir={summary['build_dir']}):",
        f"  tracked .lean={summary['tracked_lean_count']}, "
        f"scanned={summary['scanned_file_count']}, "
        f"skipped_unknown={summary['skipped_unknown_count']}",
        f"  stale: {summary['stale_file_count']} files across "
        f"{summary['stale_module_count']} orphaned modules "
        f"({summary['stale_mib']:.2f} MiB)",
    ]
    by_prefix = summary["by_prefix_files"]
    by_prefix_mib = summary["by_prefix_mib"]
    if isinstance(by_prefix, dict) and by_prefix:
        parts = [
            f"{k}: {v} files ({by_prefix_mib[k]:.2f} MiB)"  # type: ignore[index]
            for k, v in by_prefix.items()
        ]
        lines.append("  by prefix: " + ", ".join(parts))
    untracked = summary["untracked_on_disk_modules"]
    if isinstance(untracked, list) and untracked:
        lines.append(
            f"  note: {len(untracked)} stale module(s) have untracked .lean on disk "
            f"(pass --keep-untracked to preserve): {untracked[:10]}"
        )
    if summary["mode"] == "apply":
        lines.append(
            f"  deleted: {summary['deleted_files']} files "
            f"({summary['deleted_mib']:.2f} MiB), "
            f"errors={len(summary['errors'])}"  # type: ignore[arg-type]
        )
    if verbose:
        for item in stale:
            lines.append(f"  - {item.rel_path} ({item.size_bytes} B)")
    else:
        sample = summary["sample_stale_modules"]
        if isinstance(sample, list) and sample:
            lines.append("  sample modules: " + ", ".join(sample[:10]))
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint for `scripts/prune_lake_stale.py`."""
    ap = build_prune_parser(
        "Find and optionally prune orphaned .lake/build module artifacts "
        "whose source .lean file no longer exists in git tracked files.",
        root_help="Git repository/worktree root (default: resolved from cwd).",
        dry_run_help="Report stale artifacts without deleting anything (default).",
        apply_help="Delete orphaned module artifacts under .lake/build/{lib/lean,ir}.",
    )
    ap.add_argument(
        "--build-dir",
        default=None,
        help="Lake build dir to inspect (default: <root>/.lake/build).",
    )
    ap.add_argument(
        "--keep-untracked",
        action="store_true",
        help="Keep artifacts if an untracked .lean source exists on disk.",
    )
    ap.add_argument(
        "--verbose",
        "-v",
        action="store_true",
        help="List every matched stale artifact in human output.",
    )
    args = ap.parse_args(argv)

    try:
        repo_root = resolve_repo_root(args.root)
        build_dir = validate_build_dir(repo_root, args.build_dir)
        tracked = load_tracked_lean_sources(repo_root)
    except (RuntimeError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    lib_stale, lib_unk, lib_scanned = scan_area(
        repo_root,
        build_dir / "lib" / "lean",
        "lib/lean",
        LIB_LEAN_SUFFIXES,
        tracked,
        allow_tmp=True,
        keep_untracked=bool(args.keep_untracked),
    )
    ir_stale, ir_unk, ir_scanned = scan_area(
        repo_root,
        build_dir / "ir",
        "ir",
        IR_SUFFIXES,
        tracked,
        allow_tmp=False,
        keep_untracked=bool(args.keep_untracked),
    )

    stale = lib_stale + ir_stale
    skipped_unknown = lib_unk + ir_unk
    scanned_count = lib_scanned + ir_scanned

    deleted_files = 0
    deleted_bytes = 0
    errors: list[dict[str, str]] = []
    if args.apply and stale:
        deleted_files, deleted_bytes, errors = apply_pruning(build_dir, stale)

    summary = build_summary(
        repo_root=repo_root,
        build_dir=build_dir,
        apply=bool(args.apply),
        keep_untracked=bool(args.keep_untracked),
        tracked_count=len(tracked),
        scanned_count=scanned_count,
        stale=stale,
        skipped_unknown=skipped_unknown,
        deleted_files=deleted_files,
        deleted_bytes=deleted_bytes,
        errors=errors,
    )
    return emit_prune_output(
        summary,
        lambda: format_human(summary, stale, verbose=bool(args.verbose)),
        as_json=bool(args.json),
    )


if __name__ == "__main__":
    sys.exit(main())
