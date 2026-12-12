#!/usr/bin/env bash
# Fast (<1s) confidentiality guard for the Baochip-1x BIO netlist placeholder.
#
# Enforces (fail-closed):
#   1. Both HEAD and the git index contain the exact canonical one-line placeholder at
#      LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v
#      with git mode 100644, exact size 293 bytes, and canonical SHA-256
#      855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad.
#   2. Across the index, HEAD, and commit history (<base>..HEAD):
#      - Rejects any tracked file under Bio/Netlist/ (case-insensitive) carrying a
#        Verilog/netlist/archive extension (.v, .sv, .vh, .svh, .blif, .json, .gz)
#        other than exact PLACEHOLDER_REL.
#      - Rejects any tracked file anywhere in the repo whose case-insensitive stem
#        matches any of the 5 non-public BIO stems (bio_netlist_redacted,
#        stdcells_rtl, mbdff, oss_replacements, bio_bdma_netlist_wrapper) outside
#        exact PLACEHOLDER_REL.
#      - Rejects any tracked blob anywhere in the repo whose (size, SHA-256) matches
#        any of the 5 pinned confidential BIO artifacts from BioArtifacts.lean.
#      - Rejects any tracked 120000 symlink, 160000 gitlink, or > 1 MiB blob under
#        Bio/ or tier1/Bao1xBioNetlist/ (case-insensitive).
#      - Rejects any intermediate commit in <base>..HEAD that introduced a
#        non-canonical placeholder blob or non-100644 mode at PLACEHOLDER_REL.
#   3. Prints a non-fatal warning on stderr if the working-tree copy of the
#      placeholder differs from the index (or is a symlink / missing), reminding
#      the user not to stage it and suggesting BAOCHIP_BIO_NETLIST_DIR instead.
#
# Usage:
#   scripts/check_bio_netlist_placeholder.sh [--root <repo_root>] [--base <ref>]
#     [--extra-forbidden-digest <bytes>:<sha256hex>]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BASE_REF=""
EXTRA_DIGESTS=()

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
    --base)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "ERROR: --base requires a git ref" >&2; exit 2; }
      BASE_REF="$2"
      shift 2
      ;;
    --base=*)
      BASE_REF="${1#--base=}"
      shift
      ;;
    --extra-forbidden-digest)
      [ $# -ge 2 ] && [ -n "$2" ] || {
        echo "ERROR: --extra-forbidden-digest requires <bytes>:<sha256hex>" >&2
        exit 2
      }
      EXTRA_DIGESTS+=("$2")
      shift 2
      ;;
    --extra-forbidden-digest=*)
      EXTRA_DIGESTS+=("${1#--extra-forbidden-digest=}")
      shift
      ;;
    -h|--help)
      sed -n '2,29p' "${BASH_SOURCE[0]}"
      exit 0
      ;;
    *)
      echo "ERROR: unexpected argument: $1" >&2
      exit 2
      ;;
  esac
done

export GIT_OPTIONAL_LOCKS=0

exec python3 -B - "$ROOT" "$BASE_REF" "${EXTRA_DIGESTS[@]}" <<'PY'
from __future__ import annotations

import hashlib
import posixpath
import re
import subprocess
import sys
from pathlib import Path

root = Path(sys.argv[1]).resolve()
explicit_base = sys.argv[2]
extra_digest_args = sys.argv[3:]

PLACEHOLDER_REL = "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v"
PLACEHOLDER_PREFIX = b"PLACEHOLDER_REPLACE_ME"
PLACEHOLDER_EXACT_BYTES = 293
PLACEHOLDER_CANONICAL_SHA256 = (
    "855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad"
)
BIO_MAX_TRACKED_BYTES = 1024 * 1024  # 1 MiB
REGULAR_FILE_MODES = frozenset({"100644", "100755"})
FORBIDDEN_STEMS = frozenset(
    {
        "bio_netlist_redacted",
        "stdcells_rtl",
        "mbdff",
        "oss_replacements",
        "bio_bdma_netlist_wrapper",
    }
)
FORBIDDEN_SUBSTR_STEMS = (
    "bio_netlist_redacted",
    "stdcells_rtl",
    "oss_replacements",
    "bio_bdma_netlist_wrapper",
)
FORBIDDEN_NETLIST_DIR_EXTS = frozenset({"v", "sv", "vh", "svh", "blif", "json", "gz"})
FORBIDDEN_BIO_TREE_EXTS = frozenset({"v", "sv", "vh", "svh", "blif", "gz"})
BIO_NETLIST_DIR_PREFIX_LOWER = "leanqbe/t/examples/quartz/bao1x/bio/netlist/"

# Pinned confidential external BIO artifacts from BioArtifacts.lean: byte_size -> {sha256: name}.
CONFIDENTIAL_DIGESTS: dict[int, dict[str, str]] = {
    9992158: {
        "1e56326254cdbbb3218a21307ce172ca7f48705a3fd8f6a84440d6435004c7ef": "bio_netlist_redacted.v"
    },
    78181: {
        "652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531": "stdcells_rtl.v"
    },
    4658: {
        "a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff": "mbdff.v"
    },
    11019: {
        "215393d6693735afe1697259da5d76aeb09ba663c430835f46ebcfb2725c9699": "oss_replacements.v"
    },
    78377: {
        "b93c4155473c00a7a78b31e61a575518deaf2e1d20aae5fd09ab40cb76bde28c": "bio_bdma_netlist_wrapper.v"
    },
}

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
for spec in extra_digest_args:
    sz_s, sep, digest = spec.partition(":")
    digest_low = digest.lower()
    if not sep or not sz_s.isdigit() or int(sz_s) <= 0 or not _HEX64_RE.match(digest_low):
        print(
            f"ERROR: invalid --extra-forbidden-digest `{spec}` "
            "(expected `<positive_bytes>:<64_hex_chars>`)",
            file=sys.stderr,
        )
        sys.exit(2)
    CONFIDENTIAL_DIGESTS.setdefault(int(sz_s), {})[digest_low] = f"extra-pin({digest_low[:12]})"


def run_git(*args: str, stdin_bytes: bytes | None = None) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        ["git", "-C", str(root), *args],
        input=stdin_bytes,
        capture_output=True,
        check=False,
    )


def is_bio_guarded_path(rel: str) -> bool:
    low = rel.lower()
    return (
        low.startswith("leanqbe/t/examples/quartz/bao1x/bio/")
        or low.startswith("tier1/bao1xbionetlist/")
        or low.startswith("bio/")
        or "/bio/" in low
    )


def is_bio_netlist_dir_path(rel: str) -> bool:
    low = rel.lower()
    return (
        low.startswith(BIO_NETLIST_DIR_PREFIX_LOWER)
        or low.startswith("bio/netlist/")
        or "/bio/netlist/" in low
    )


def check_forbidden_path(scope: str, rel: str) -> list[str]:
    if rel == PLACEHOLDER_REL:
        return []
    errs: list[str] = []
    base_low = posixpath.basename(rel).lower()
    parts = base_low.split(".")
    stem = parts[0]
    if stem in FORBIDDEN_STEMS or any(s in base_low for s in FORBIDDEN_SUBSTR_STEMS):
        errs.append(
            f"{scope}: forbidden BIO netlist/companion stem in tracked path `{rel}` "
            "(keep confidential files outside the repo and use BAOCHIP_BIO_NETLIST_DIR)"
        )
    if is_bio_netlist_dir_path(rel):
        exts = [p for p in parts[1:] if p in FORBIDDEN_NETLIST_DIR_EXTS]
        if exts:
            errs.append(
                f"{scope}: forbidden Verilog/netlist/archive file `{rel}` under Bio/Netlist/ "
                f"(matched extension(s) {exts}; only `{PLACEHOLDER_REL}` is permitted)"
            )
    elif is_bio_guarded_path(rel):
        exts = [p for p in parts[1:] if p in FORBIDDEN_BIO_TREE_EXTS]
        if exts:
            errs.append(
                f"{scope}: forbidden Verilog/netlist/archive file `{rel}` under Bio/ "
                f"(matched extension(s) {exts}; only `{PLACEHOLDER_REL}` is permitted)"
            )
    return errs


def check_bio_mode(scope: str, mode: str, rel: str) -> list[str]:
    if not is_bio_guarded_path(rel):
        return []
    if mode == "120000":
        return [f"{scope}: forbidden symlink (mode 120000) under Bio path `{rel}`"]
    if mode == "160000":
        return [f"{scope}: forbidden gitlink/submodule (mode 160000) under Bio path `{rel}`"]
    if mode not in REGULAR_FILE_MODES:
        return [
            f"{scope}: forbidden non-regular git mode `{mode}` under Bio path `{rel}` "
            "(only 100644/100755 allowed)"
        ]
    return []


def read_blob_bytes(scope: str, sha: str, rel: str) -> tuple[bytes | None, list[str]]:
    res = run_git("cat-file", "blob", sha)
    if res.returncode != 0:
        msg = res.stderr.decode("utf-8", errors="replace").strip()
        return None, [f"{scope}: failed to read blob `{sha}` for `{rel}`: {msg}"]
    return res.stdout, []


def validate_canonical_placeholder(
    scope: str, mode: str, sha: str, blob_cache: dict[str, bytes]
) -> tuple[bytes | None, list[str]]:
    errs: list[str] = []
    if mode != "100644":
        errs.append(
            f"{scope}: `{PLACEHOLDER_REL}` has git mode `{mode}` (must be `100644`; "
            "symlinks, executables, and gitlinks are forbidden)"
        )
        if mode == "160000":
            return None, errs
    data = blob_cache.get(sha)
    if data is None:
        data, r_errs = read_blob_bytes(scope, sha, PLACEHOLDER_REL)
        if r_errs or data is None:
            errs.extend(r_errs)
            return None, errs
        blob_cache[sha] = data
    digest = hashlib.sha256(data).hexdigest()
    if len(data) != PLACEHOLDER_EXACT_BYTES or digest != PLACEHOLDER_CANONICAL_SHA256:
        errs.append(
            f"{scope}: `{PLACEHOLDER_REL}` is not the canonical placeholder "
            f"(got {len(data)} B, sha256={digest}; expected {PLACEHOLDER_EXACT_BYTES} B, "
            f"sha256={PLACEHOLDER_CANONICAL_SHA256}; NEVER commit modified or real netlist bytes)"
        )
    elif not data.startswith(PLACEHOLDER_PREFIX) or data.count(b"\n") != 1 or b"\r" in data:
        errs.append(f"{scope}: `{PLACEHOLDER_REL}` failed structural single-line check")
    return data, errs


def batch_object_info(
    shas: list[str],
    cache: dict[str, tuple[str, int]],
) -> list[str]:
    """Populate `cache[sha] = (objtype, size)` fail-closed for all requested SHAs."""
    missing = sorted({s for s in shas if s not in cache})
    if not missing:
        return []
    payload = ("\n".join(missing) + "\n").encode("ascii")
    res = run_git("cat-file", "--batch-check=%(objecttype) %(objectsize)", stdin_bytes=payload)
    if res.returncode != 0:
        msg = res.stderr.decode("utf-8", errors="replace").strip()
        return [f"git cat-file --batch-check failed (rc={res.returncode}): {msg}"]
    lines = res.stdout.decode("ascii", errors="replace").splitlines()
    if len(lines) != len(missing):
        return [
            f"git cat-file --batch-check returned {len(lines)} lines for {len(missing)} objects"
        ]
    errs: list[str] = []
    for sha, line in zip(missing, lines):
        parts = line.rsplit(" ", 1)
        if len(parts) != 2 or parts[0] not in ("blob", "tree", "commit", "tag") or not parts[1].isdigit():
            errs.append(f"git cat-file --batch-check invalid/missing object `{sha}`: `{line}`")
            continue
        cache[sha] = (parts[0], int(parts[1]))
    return errs


def collect_index_entries() -> tuple[list[tuple[str, str, str, str]], list[str]]:
    """Return `(mode, sha, stage, rel_path)` for all entries in the index."""
    res = run_git("-c", "core.quotepath=false", "ls-files", "-s", "-z")
    if res.returncode != 0:
        msg = res.stderr.decode("utf-8", errors="replace").strip()
        return [], [f"git ls-files -s failed: {msg}"]
    entries: list[tuple[str, str, str, str]] = []
    for raw in res.stdout.split(b"\0"):
        if not raw:
            continue
        meta, sep, path_b = raw.partition(b"\t")
        if not sep:
            return [], [f"git ls-files -s malformed entry: {raw!r}"]
        parts = meta.decode("ascii", errors="replace").split()
        if len(parts) < 3:
            return [], [f"git ls-files -s malformed metadata: {meta!r}"]
        mode, sha, stage = parts[0], parts[1], parts[2]
        rel = path_b.decode("utf-8", errors="surrogateescape")
        entries.append((mode, sha, stage, rel))
    return entries, []


def collect_head_entries() -> tuple[list[tuple[str, str, str, int | None, str]], list[str]]:
    """Return `(mode, objtype, sha, size_or_none, rel_path)` for ALL entries in HEAD
    (including blobs, symlinks `120000`, and gitlinks `160000`)."""
    res = run_git("-c", "core.quotepath=false", "ls-tree", "-r", "-l", "-z", "HEAD")
    if res.returncode != 0:
        msg = res.stderr.decode("utf-8", errors="replace").strip()
        return [], [f"git ls-tree HEAD failed: {msg}"]
    entries: list[tuple[str, str, str, int | None, str]] = []
    for raw in res.stdout.split(b"\0"):
        if not raw:
            continue
        meta, sep, path_b = raw.partition(b"\t")
        if not sep:
            return [], [f"git ls-tree HEAD malformed entry: {raw!r}"]
        parts = meta.decode("ascii", errors="replace").split()
        if len(parts) < 4:
            return [], [f"git ls-tree HEAD malformed metadata: {meta!r}"]
        mode, objtype, sha, sz_tok = parts[0], parts[1], parts[2], parts[3]
        size: int | None
        if objtype == "blob":
            if not sz_tok.isdigit():
                return [], [f"git ls-tree HEAD non-numeric blob size `{sz_tok}` for `{path_b!r}`"]
            size = int(sz_tok)
        else:
            size = None
        rel = path_b.decode("utf-8", errors="surrogateescape")
        entries.append((mode, objtype, sha, size, rel))
    return entries, []


def resolve_history_range() -> tuple[str | None, str, list[str]]:
    """Return `(rev_range_or_none, description, errors)` for history scanning (`P1-2`)."""
    head_res = run_git("rev-parse", "--verify", "HEAD^{commit}")
    if head_res.returncode != 0:
        return None, "no-head", ["HEAD does not resolve to a valid commit"]
    head_sha = head_res.stdout.decode("ascii", errors="replace").strip()

    if explicit_base:
        base_res = run_git("rev-parse", "--verify", f"{explicit_base}^{{commit}}")
        if base_res.returncode != 0:
            return None, f"bad-base({explicit_base})", [
                f"--base ref `{explicit_base}` does not resolve to a valid commit"
            ]
        base_sha = base_res.stdout.decode("ascii", errors="replace").strip()
        if base_sha == head_sha:
            return None, f"empty({explicit_base}==HEAD)", []
        return f"{base_sha}..HEAD", f"{explicit_base}..HEAD", []

    # Default (no --base): prefer branch diff relative to `andreser/experimental/lqbewip`
    # whenever HEAD has commits not yet in that ref.
    for cand in ("andreser/experimental/lqbewip", "origin/andreser/experimental/lqbewip"):
        cand_res = run_git("rev-parse", "--verify", f"{cand}^{{commit}}")
        if cand_res.returncode == 0:
            cand_sha = cand_res.stdout.decode("ascii", errors="replace").strip()
            if cand_sha != head_sha:
                anc = run_git("merge-base", "--is-ancestor", head_sha, cand_sha)
                if anc.returncode != 0:
                    return f"{cand_sha}..HEAD", f"{cand}..HEAD", []
            break

    # On the base branch itself or in a standalone repo: scan last 20 commits (or all if <= 20).
    h20 = run_git("rev-parse", "--verify", "HEAD~20^{commit}")
    if h20.returncode == 0:
        return "HEAD~20..HEAD", "HEAD~20..HEAD", []

    shallow = run_git("rev-parse", "--is-shallow-repository")
    if shallow.returncode == 0 and shallow.stdout.strip() == b"true":
        h1 = run_git("rev-parse", "--verify", "HEAD~1^{commit}")
        if h1.returncode == 0:
            return "HEAD~1..HEAD", "HEAD~1..HEAD(shallow)", []
        return None, "shallow-single-commit", []

    return "HEAD", "HEAD(<=20 commits)", []


def check_confidential_digest(
    scope: str,
    rel: str,
    sha: str,
    size: int,
    sha256_cache: dict[str, str],
    blob_cache: dict[str, bytes],
) -> list[str]:
    targets = CONFIDENTIAL_DIGESTS.get(size)
    if not targets:
        return []
    digest = sha256_cache.get(sha)
    if digest is None:
        data = blob_cache.get(sha)
        if data is None:
            data, r_errs = read_blob_bytes(scope, sha, rel)
            if r_errs or data is None:
                return r_errs
            blob_cache[sha] = data
        digest = hashlib.sha256(data).hexdigest()
        sha256_cache[sha] = digest
    matched_name = targets.get(digest)
    if matched_name is not None:
        return [
            f"{scope}: blob `{sha[:12]}` at `{rel}` matches pinned confidential BIO artifact "
            f"`{matched_name}` ({size} B, sha256={digest}); NEVER commit confidential netlist "
            "or companion bytes under any filename"
        ]
    return []


errors: list[str] = []
obj_info: dict[str, tuple[str, int]] = {}
blob_cache: dict[str, bytes] = {}
sha256_cache: dict[str, str] = {}

head_entries, head_ls_errs = collect_head_entries()
errors.extend(head_ls_errs)

idx_entries, idx_ls_errs = collect_index_entries()
errors.extend(idx_ls_errs)

for mode, objtype, sha, size, rel in head_entries:
    if objtype == "blob" and size is not None:
        obj_info[sha] = ("blob", size)

# Populate sizes fail-closed for all index blob entries (non-160000).
idx_blob_shas = [sha for mode, sha, _stage, _rel in idx_entries if mode != "160000"]
errors.extend(batch_object_info(idx_blob_shas, obj_info))

# 1. Validate canonical placeholder (mode 100644 + exact SHA-256) in HEAD and index.
head_ph = [(m, ot, s) for m, ot, s, _sz, r in head_entries if r == PLACEHOLDER_REL]
if len(head_ph) != 1:
    errors.append(f"HEAD: missing or non-unique placeholder at `{PLACEHOLDER_REL}` (found {len(head_ph)})")
else:
    h_mode, h_ot, h_sha = head_ph[0]
    if h_ot != "blob":
        errors.append(f"HEAD: `{PLACEHOLDER_REL}` has object type `{h_ot}` (expected `blob`)")
    else:
        _, ph_errs = validate_canonical_placeholder("HEAD", h_mode, h_sha, blob_cache)
        errors.extend(ph_errs)

idx_blob: bytes | None = None
idx_ph = [(m, s, stg) for m, s, stg, r in idx_entries if r == PLACEHOLDER_REL]
if len(idx_ph) != 1:
    errors.append(
        f"index: missing or conflicted placeholder at `{PLACEHOLDER_REL}` (found {len(idx_ph)} entries)"
    )
else:
    i_mode, i_sha, i_stage = idx_ph[0]
    if i_stage != "0":
        errors.append(f"index: `{PLACEHOLDER_REL}` is in unmerged conflict stage `{i_stage}`")
    idx_blob, ph_errs = validate_canonical_placeholder("index", i_mode, i_sha, blob_cache)
    errors.extend(ph_errs)

# 2. Validate ALL HEAD entries (paths, Bio modes, Bio 1 MiB cap, repo-wide confidential digests).
bio_head_count = 0
for mode, objtype, sha, size, rel in head_entries:
    errors.extend(check_forbidden_path("HEAD", rel))
    errors.extend(check_bio_mode("HEAD", mode, rel))
    if is_bio_guarded_path(rel):
        bio_head_count += 1
        if objtype == "blob":
            if size is None:
                errors.append(f"HEAD: missing blob size for Bio path `{rel}` (fail-closed)")
            elif size > BIO_MAX_TRACKED_BYTES:
                errors.append(
                    f"HEAD: tracked file `{rel}` is {size} B (> {BIO_MAX_TRACKED_BYTES} B 1 MiB limit "
                    "under Bio/ or tier1/Bao1xBioNetlist/)"
                )
    if objtype == "blob" and size is not None:
        errors.extend(check_confidential_digest("HEAD", rel, sha, size, sha256_cache, blob_cache))

# 3. Validate ALL index entries (paths, Bio modes, Bio 1 MiB cap, repo-wide confidential digests).
bio_idx_count = 0
for mode, sha, _stage, rel in idx_entries:
    errors.extend(check_forbidden_path("index", rel))
    errors.extend(check_bio_mode("index", mode, rel))
    if mode == "160000":
        continue
    info = obj_info.get(sha)
    if info is None or info[0] != "blob":
        errors.append(
            f"index: fail-closed missing or non-blob object `{sha}` for `{rel}` (got {info!r})"
        )
        continue
    _, sz = info
    if is_bio_guarded_path(rel):
        bio_idx_count += 1
        if sz > BIO_MAX_TRACKED_BYTES:
            errors.append(
                f"index: tracked file `{rel}` is {sz} B (> {BIO_MAX_TRACKED_BYTES} B 1 MiB limit "
                "under Bio/ or tier1/Bao1xBioNetlist/)"
            )
    errors.extend(check_confidential_digest("index", rel, sha, sz, sha256_cache, blob_cache))

# 4. Scan commit history (<base>..HEAD) for commit-then-revert leaks (`P1-2`).
hist_range, hist_desc, range_errs = resolve_history_range()
errors.extend(range_errs)
hist_blobs_checked = 0
if hist_range is not None:
    # 4a. Object-graph scan (`git rev-list --objects <range>`).
    rl_res = run_git("rev-list", "--objects", hist_range)
    if rl_res.returncode != 0:
        msg = rl_res.stderr.decode("utf-8", errors="replace").strip()
        errors.append(f"history({hist_desc}): git rev-list --objects failed: {msg}")
    else:
        hist_objs: list[tuple[str, str]] = []
        for raw_ln in rl_res.stdout.splitlines():
            if not raw_ln:
                continue
            sha_b, sep, path_b = raw_ln.partition(b" ")
            if not sep or not path_b:
                continue
            sha = sha_b.decode("ascii", errors="replace")
            rel = path_b.decode("utf-8", errors="surrogateescape")
            hist_objs.append((sha, rel))
        errors.extend(batch_object_info([sha for sha, _ in hist_objs], obj_info))
        for sha, rel in hist_objs:
            info = obj_info.get(sha)
            if info is None:
                errors.append(
                    f"history({hist_desc}): fail-closed missing object info for `{sha}` (`{rel}`)"
                )
                continue
            otype, sz = info
            if otype != "blob":
                continue
            hist_blobs_checked += 1
            errors.extend(check_forbidden_path(f"history({hist_desc})", rel))
            if rel == PLACEHOLDER_REL:
                _, ph_errs = validate_canonical_placeholder(
                    f"history({hist_desc})", "100644", sha, blob_cache
                )
                errors.extend(ph_errs)
            if is_bio_guarded_path(rel) and sz > BIO_MAX_TRACKED_BYTES:
                errors.append(
                    f"history({hist_desc}): historical blob `{sha[:12]}` at `{rel}` is {sz} B "
                    f"(> {BIO_MAX_TRACKED_BYTES} B 1 MiB limit; commit-then-revert leak blocked)"
                )
            errors.extend(
                check_confidential_digest(
                    f"history({hist_desc})", rel, sha, sz, sha256_cache, blob_cache
                )
            )

    # 4b. Mode & path-delta scan (`git log -m --root --raw -z`) catches symlinks/gitlinks and
    #     copy-of-existing-blob-to-forbidden-path-then-revert even when the blob pre-existed base.
    raw_res = run_git(
        "-c", "core.quotepath=false",
        "log", "-m", "--root", "--format=", "--raw", "-z", "--no-abbrev", "--no-renames",
        hist_range,
    )
    if raw_res.returncode != 0:
        msg = raw_res.stderr.decode("utf-8", errors="replace").strip()
        errors.append(f"history({hist_desc}): git log --raw failed: {msg}")
    else:
        toks = raw_res.stdout.split(b"\0")
        i = 0
        seen_hist_mode_checks: set[tuple[str, str, str]] = set()
        while i < len(toks):
            tok = toks[i]
            i += 1
            if not tok:
                continue
            # Leading newlines may appear between commit sections.
            tok_s = tok.lstrip(b"\n").decode("ascii", errors="replace")
            if not tok_s.startswith(":"):
                continue
            if i >= len(toks):
                errors.append(f"history({hist_desc}): malformed git log --raw trailing header")
                break
            rel = toks[i].decode("utf-8", errors="surrogateescape")
            i += 1
            parts = tok_s[1:].split()
            if len(parts) < 5:
                errors.append(f"history({hist_desc}): malformed git log --raw header `{tok_s}`")
                continue
            _old_mode, new_mode, _old_sha, new_sha, status = (
                parts[0], parts[1], parts[2], parts[3], parts[4]
            )
            if status == "D" or new_mode == "000000":
                continue
            key = (new_mode, new_sha, rel)
            if key in seen_hist_mode_checks:
                continue
            seen_hist_mode_checks.add(key)
            errors.extend(check_forbidden_path(f"history({hist_desc})", rel))
            errors.extend(check_bio_mode(f"history({hist_desc})", new_mode, rel))
            if rel == PLACEHOLDER_REL:
                _, ph_errs = validate_canonical_placeholder(
                    f"history({hist_desc})", new_mode, new_sha, blob_cache
                )
                errors.extend(ph_errs)

if errors:
    # Deduplicate while preserving order.
    deduped = list(dict.fromkeys(errors))
    print(
        "FAIL: BIO netlist placeholder & confidentiality guard rejected repository state:",
        file=sys.stderr,
    )
    for err in deduped[:40]:
        print(f"  {err}", file=sys.stderr)
    if len(deduped) > 40:
        print(f"  ... ({len(deduped) - 40} more errors omitted)", file=sys.stderr)
    sys.exit(1)

# Non-fatal warning if working-tree placeholder copy differs from the index.
wt_path = root / PLACEHOLDER_REL
if idx_blob is not None:
    if wt_path.is_symlink():
        print(
            f"WARNING: working-tree `{PLACEHOLDER_REL}` is a symlink (index has canonical "
            f"{len(idx_blob)} B placeholder). Do NOT stage symlinks; prefer "
            "`export BAOCHIP_BIO_NETLIST_DIR=<dir>`.",
            file=sys.stderr,
        )
    elif not wt_path.is_file():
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
    f"(placeholder={len(idx_blob or b'')} B mode=100644 sha256={PLACEHOLDER_CANONICAL_SHA256[:12]}... "
    f"in HEAD & index, bio_tracked={bio_idx_count}, history={hist_desc}:{hist_blobs_checked} blobs, "
    "0 forbidden companions/digests)"
)
PY
