#!/usr/bin/env bash
# Fast (<1s) confidentiality guard for the Baochip-1x BIO netlist placeholder.
#
# Enforces:
#   1. Both HEAD and the git index contain the one-line placeholder at
#      LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v
#      (single line, < 1024 bytes, starting with PLACEHOLDER_REPLACE_ME).
#   2. Neither the index (`git ls-files`) nor HEAD tracks any non-public companion
#      (stdcells_rtl.v, mbdff.v, oss_replacements.v, bio_bdma_netlist_wrapper.v)
#      or a second bio_netlist_redacted.v anywhere else in the repository.
#   3. No tracked file (in index or HEAD) under Bio/ or tier1/Bao1xBioNetlist/
#      exceeds 1 MiB (1,048,576 bytes).
#   4. Prints a non-fatal warning on stderr if the working-tree copy of the
#      placeholder differs from the index, reminding the user not to stage it
#      and suggesting BAOCHIP_BIO_NETLIST_DIR instead.
#
# Usage: scripts/check_bio_netlist_placeholder.sh [--root <repo_root>]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
while [ $# -gt 0 ]; do
  case "$1" in
    --root)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "ERROR: --root requires a directory" >&2; exit 2; }
      ROOT="$2"
      shift 2
      ;;
    --root=*)
      ROOT="${1#--root=}"
      shift
      ;;
    -h|--help)
      sed -n '2,18p' "${BASH_SOURCE[0]}"
      exit 0
      ;;
    *)
      echo "ERROR: unexpected argument: $1" >&2
      exit 2
      ;;
  esac
done

export GIT_OPTIONAL_LOCKS=0

exec python3 -B - "$ROOT" <<'PY'
from __future__ import annotations

import os
import posixpath
import subprocess
import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve()

PLACEHOLDER_REL = "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v"
PLACEHOLDER_PREFIX = b"PLACEHOLDER_REPLACE_ME"
PLACEHOLDER_MAX_BYTES = 1024
BIO_MAX_TRACKED_BYTES = 1024 * 1024  # 1 MiB
FORBIDDEN_COMPANIONS = frozenset(
    {
        "stdcells_rtl.v",
        "mbdff.v",
        "oss_replacements.v",
        "bio_bdma_netlist_wrapper.v",
    }
)
NETLIST_BASENAME = "bio_netlist_redacted.v"


def run_git(*args: str, stdin_bytes: bytes | None = None) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        ["git", "-C", str(root), *args],
        input=stdin_bytes,
        capture_output=True,
        check=False,
    )


def is_bio_guarded_path(rel: str) -> bool:
    return (
        rel.startswith("LeanQbe/T/Examples/Quartz/Bao1x/Bio/")
        or rel.startswith("tier1/Bao1xBioNetlist/")
        or rel.startswith("Bio/")
        or "/Bio/" in rel
    )


def check_placeholder_blob(label: str, spec: str) -> tuple[bytes | None, list[str]]:
    errs: list[str] = []
    ty = run_git("cat-file", "-t", spec)
    if ty.returncode != 0 or ty.stdout.strip() != b"blob":
        errs.append(
            f"{label}: missing or non-blob placeholder at `{PLACEHOLDER_REL}` "
            f"(git spec `{spec}`)"
        )
        return None, errs
    sz_res = run_git("cat-file", "-s", spec)
    if sz_res.returncode != 0 or not sz_res.stdout.strip().isdigit():
        errs.append(f"{label}: could not determine blob size for `{spec}`")
        return None, errs
    size = int(sz_res.stdout.strip())
    if size == 0 or size >= PLACEHOLDER_MAX_BYTES:
        errs.append(
            f"{label}: `{PLACEHOLDER_REL}` blob size is {size} B "
            f"(must be 1..{PLACEHOLDER_MAX_BYTES - 1} B single-line placeholder; "
            "NEVER commit the real netlist)"
        )
        return None, errs
    blob = run_git("cat-file", "-p", spec)
    if blob.returncode != 0:
        errs.append(f"{label}: failed to read blob `{spec}`")
        return None, errs
    data = blob.stdout
    if not data.startswith(PLACEHOLDER_PREFIX):
        errs.append(
            f"{label}: `{PLACEHOLDER_REL}` does not start with "
            f"`{PLACEHOLDER_PREFIX.decode('ascii')}`"
        )
    if b"\r" in data or data.count(b"\n") > 1 or len(data.splitlines()) != 1:
        errs.append(
            f"{label}: `{PLACEHOLDER_REL}` must be a single line "
            f"(found {len(data.splitlines())} lines, {data.count(b'\\n')} newlines)"
        )
    return data, errs


def collect_index_entries() -> tuple[list[tuple[str, str]], list[str]]:
    """Return `(rel_path, blob_sha)` for all staged/tracked files in the index."""
    res = run_git("-c", "core.quotepath=false", "ls-files", "-s", "-z")
    if res.returncode != 0:
        return [], [f"git ls-files -s failed: {res.stderr.decode('utf-8', errors='replace').strip()}"]
    entries: list[tuple[str, str]] = []
    for raw in res.stdout.split(b"\0"):
        if not raw:
            continue
        meta, sep, path_b = raw.partition(b"\t")
        if not sep:
            continue
        parts = meta.split()
        if len(parts) < 2:
            continue
        sha = parts[1].decode("ascii", errors="ignore")
        rel = path_b.decode("utf-8", errors="surrogateescape")
        entries.append((rel, sha))
    return entries, []


def collect_head_entries() -> tuple[list[tuple[str, int]], list[str]]:
    """Return `(rel_path, byte_size)` for all blobs in HEAD."""
    res = run_git("-c", "core.quotepath=false", "ls-tree", "-r", "-l", "-z", "HEAD")
    if res.returncode != 0:
        return [], [f"git ls-tree HEAD failed: {res.stderr.decode('utf-8', errors='replace').strip()}"]
    entries: list[tuple[str, int]] = []
    for raw in res.stdout.split(b"\0"):
        if not raw:
            continue
        meta, sep, path_b = raw.partition(b"\t")
        if not sep:
            continue
        parts = meta.split()
        if len(parts) < 4 or parts[1] != b"blob":
            continue
        size = int(parts[3]) if parts[3].isdigit() else -1
        rel = path_b.decode("utf-8", errors="surrogateescape")
        entries.append((rel, size))
    return entries, []


def batch_blob_sizes(shas: list[str]) -> dict[str, int]:
    if not shas:
        return {}
    unique = sorted(set(shas))
    payload = ("\n".join(unique) + "\n").encode("ascii")
    res = run_git("cat-file", "--batch-check=%(objecttype) %(objectsize)", stdin_bytes=payload)
    sizes: dict[str, int] = {}
    if res.returncode == 0:
        lines = res.stdout.decode("ascii", errors="replace").splitlines()
        for sha, line in zip(unique, lines):
            parts = line.rsplit(" ", 1)
            if len(parts) == 2 and parts[0] == "blob" and parts[1].isdigit():
                sizes[sha] = int(parts[1])
    return sizes


errors: list[str] = []

head_blob, head_errs = check_placeholder_blob("HEAD", f"HEAD:{PLACEHOLDER_REL}")
errors.extend(head_errs)

idx_blob, idx_errs = check_placeholder_blob("index", f":{PLACEHOLDER_REL}")
errors.extend(idx_errs)

idx_entries, idx_ls_errs = collect_index_entries()
errors.extend(idx_ls_errs)

head_entries, head_ls_errs = collect_head_entries()
errors.extend(head_ls_errs)

# Check forbidden companion basenames & duplicate bio_netlist_redacted.v in index and HEAD.
for scope_lbl, paths in (
    ("index", [rel for rel, _ in idx_entries]),
    ("HEAD", [rel for rel, _ in head_entries]),
):
    seen_bad: set[str] = set()
    for rel in paths:
        base = posixpath.basename(rel)
        if base in FORBIDDEN_COMPANIONS:
            if rel not in seen_bad:
                seen_bad.add(rel)
                errors.append(
                    f"{scope_lbl}: forbidden non-public BIO companion `{rel}` is tracked; "
                    "remove from git and keep outside the repository (use BAOCHIP_BIO_NETLIST_DIR)"
                )
        elif base == NETLIST_BASENAME and rel != PLACEHOLDER_REL:
            if rel not in seen_bad:
                seen_bad.add(rel)
                errors.append(
                    f"{scope_lbl}: duplicate `{NETLIST_BASENAME}` tracked at `{rel}` "
                    f"(only `{PLACEHOLDER_REL}` is permitted)"
                )

# Check 1 MiB tracked-file cap under Bio/ and tier1/Bao1xBioNetlist/ (index + HEAD).
bio_idx = [(rel, sha) for rel, sha in idx_entries if is_bio_guarded_path(rel)]
idx_sizes = batch_blob_sizes([sha for _, sha in bio_idx])
for rel, sha in bio_idx:
    sz = idx_sizes.get(sha)
    if sz is not None and sz > BIO_MAX_TRACKED_BYTES:
        errors.append(
            f"index: tracked file `{rel}` is {sz} B (> {BIO_MAX_TRACKED_BYTES} B 1 MiB limit "
            "under Bio/ or tier1/Bao1xBioNetlist/)"
        )

for rel, sz in head_entries:
    if is_bio_guarded_path(rel) and sz > BIO_MAX_TRACKED_BYTES:
        errors.append(
            f"HEAD: tracked file `{rel}` is {sz} B (> {BIO_MAX_TRACKED_BYTES} B 1 MiB limit "
            "under Bio/ or tier1/Bao1xBioNetlist/)"
        )

if errors:
    print("FAIL: BIO netlist placeholder & confidentiality guard rejected repository state:", file=sys.stderr)
    for err in errors[:30]:
        print(f"  {err}", file=sys.stderr)
    sys.exit(1)

# Non-fatal warning if working-tree placeholder copy differs from the index.
wt_path = root / PLACEHOLDER_REL
if idx_blob is not None:
    if not wt_path.is_file():
        print(
            f"WARNING: working-tree `{PLACEHOLDER_REL}` is missing (index has {len(idx_blob)} B placeholder). "
            "Do NOT stage deletions or a real netlist; prefer `export BAOCHIP_BIO_NETLIST_DIR=<dir>`.",
            file=sys.stderr,
        )
    else:
        try:
            wt_bytes = wt_path.read_bytes()
        except OSError as exc:
            print(f"WARNING: could not read working-tree `{PLACEHOLDER_REL}`: {exc}", file=sys.stderr)
        else:
            if wt_bytes != idx_blob:
                print(
                    f"WARNING: working-tree `{PLACEHOLDER_REL}` differs from the index placeholder "
                    f"(working tree: {len(wt_bytes)} B, index: {len(idx_blob)} B).\n"
                    "  Do NOT stage or commit it (never run `git add` on the real netlist).\n"
                    "  Prefer `export BAOCHIP_BIO_NETLIST_DIR=<dir>` and restore the placeholder with "
                    f"`git checkout -- {PLACEHOLDER_REL}`.",
                    file=sys.stderr,
                )

print(
    f"check_bio_netlist_placeholder: OK "
    f"(placeholder={len(idx_blob or b'')} B in HEAD & index, "
    f"bio_tracked={len(bio_idx)}, 0 forbidden companions)"
)
PY
