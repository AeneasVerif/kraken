#!/usr/bin/env bash
# Fast (<1s on feature branches; ~3s even across 2,800+ unpushed commits) confidentiality guard
# for the Baochip-1x BIO netlist placeholder.
#
# Enforces (fail-closed):
#   1. Both HEAD and the git index contain the exact canonical one-line placeholder at
#      LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v
#      with git mode 100644, exact size 293 bytes, and canonical SHA-256
#      855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad.
#   2. Across the index, HEAD, and commit history (<base>..HEAD, or --all-refs):
#      - Enforces an allowlist under Bio/Netlist/ (case-insensitive): ONLY exact
#        PLACEHOLDER_REL and non-hidden `.lean`/`.md` files (with no forbidden stems or
#        embedded EDA/archive extensions) are permitted.
#      - Rejects Verilog/EDA/archive extensions (.v, .sv, .vh, .svh, .vg, .vp, .vlg,
#        .verilog, .lib, .sdf, .sdc, .edif, .aig, .il, .rtlil, .blif, .gz, .xz, .zst,
#        .bz2, .zip, .tar, .7z, .lz4, .b64) anywhere under Bio/ or tier1/Bao1xBioNetlist/.
#      - Rejects any tracked file anywhere in the repo whose case-insensitive stem or
#        basename substring (after stripping leading dots) matches any of the 5 non-public
#        BIO stems (bio_netlist_redacted, stdcells_rtl, mbdff, oss_replacements,
#        bio_bdma_netlist_wrapper) outside exact PLACEHOLDER_REL.
#      - Rejects any tracked blob anywhere in the repo whose (size, SHA-256) matches
#        any of the 5 pinned confidential BIO artifacts from BioArtifacts.lean.
#      - Runs lightweight content-marker scanning (plus archive magic / decompression scan)
#        on non-.lean/non-.md EDA/archive blobs repo-wide, all non-.lean/non-.md Bio blobs,
#        and newly added/modified/historical non-.lean/non-.md blobs to catch 1-byte-modified
#        or compressed leaks.
#      - Rejects any tracked 120000 symlink, 160000 gitlink, or > 1 MiB blob under
#        Bio/ or tier1/Bao1xBioNetlist/ (case-insensitive) in index, HEAD, and both
#        object-graph (rev-list) and per-path delta (git log --raw) history scans.
#      - Rejects any intermediate commit that introduced a non-canonical placeholder blob
#        or non-100644 mode at PLACEHOLDER_REL.
#   3. Prints a non-fatal warning on stderr if the working-tree copy of the placeholder
#      differs from the index (or is a symlink / missing), reminding the user not to stage
#      it and suggesting BAOCHIP_BIO_NETLIST_DIR instead.
#
# Usage:
#   scripts/check_bio_netlist_placeholder.sh [--root <repo_root>] [--base <ref>]
#     [--all-refs] [--extra-forbidden-digest <bytes>:<sha256hex>]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BASE_REF=""
ALL_REFS=0
EXTRA_DIGESTS=()

while [ $# -gt 0 ]; do
  case "$1" in
    --root)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "ERROR: --root requires a non-empty directory" >&2; exit 2; }
      ROOT="$2"
      shift 2
      ;;
    --root=*)
      ROOT="${1#--root=}"
      [ -n "$ROOT" ] || { echo "ERROR: --root requires a non-empty directory" >&2; exit 2; }
      shift
      ;;
    --base)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "ERROR: --base requires a non-empty git ref" >&2; exit 2; }
      BASE_REF="$2"
      shift 2
      ;;
    --base=*)
      BASE_REF="${1#--base=}"
      [ -n "$BASE_REF" ] || { echo "ERROR: --base requires a non-empty git ref" >&2; exit 2; }
      shift
      ;;
    --all-refs)
      ALL_REFS=1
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
      val="${1#--extra-forbidden-digest=}"
      [ -n "$val" ] || {
        echo "ERROR: --extra-forbidden-digest requires <bytes>:<sha256hex>" >&2
        exit 2
      }
      EXTRA_DIGESTS+=("$val")
      shift
      ;;
    -h|--help)
      sed -n '2,39p' "${BASH_SOURCE[0]}"
      exit 0
      ;;
    *)
      echo "ERROR: unexpected argument: $1" >&2
      exit 2
      ;;
  esac
done

export GIT_OPTIONAL_LOCKS=0

exec python3 -B - "$ROOT" "$BASE_REF" "$ALL_REFS" "${EXTRA_DIGESTS[@]}" <<'PY'
from __future__ import annotations

import bz2
import gzip
import hashlib
import io
import lzma
import posixpath
import re
import subprocess
import sys
import zipfile
from pathlib import Path

root = Path(sys.argv[1]).resolve()
explicit_base = sys.argv[2]
all_refs = sys.argv[3] == "1"
extra_digest_args = sys.argv[4:]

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
    "mbdff",
    "oss_replacements",
    "bio_bdma_netlist_wrapper",
)
FORBIDDEN_BIO_TREE_EXTS = frozenset(
    {
        "v", "sv", "vh", "svh", "vg", "vp", "vlg", "verilog",
        "lib", "sdf", "sdc", "edif", "aig", "il", "rtlil", "blif",
        "gz", "xz", "zst", "bz2", "zip", "tar", "7z", "lz4", "b64",
    }
)
BIO_NETLIST_ALLOWLIST_EXTS = frozenset({"lean", "md"})
BIO_NETLIST_DIR_PREFIX_LOWER = "leanqbe/t/examples/quartz/bao1x/bio/netlist/"

# Paths of the guard & its self-test (contain regex/test fixtures for these markers).
GUARD_SCRIPT_ALLOWLIST = frozenset(
    {
        PLACEHOLDER_REL,
        "scripts/check_bio_netlist_placeholder.sh",
        "scripts/test_check_bio_netlist_placeholder.py",
    }
)

# Public main-chip Bao1x wrapper files (SHA-256 pinned in CellLibAudit.lean / Sha256Attest.lean,
# including their pre-move historical path under Bao1x/Silicon/Cells/). Exempt ONLY when both
# path AND exact SHA-256 match so overwriting them with BIO netlist bytes is still caught.
PINNED_PUBLIC_WRAPPER_SHA256: dict[str, str] = {
    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Cells/tsmc_seq_wrappers.v": (
        "7c61b69aec448544e062cc0621c55b6819072ec5312855985d6e69a7ce08e157"
    ),
    "LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers.v": (
        "7c61b69aec448544e062cc0621c55b6819072ec5312855985d6e69a7ce08e157"
    ),
    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Cells/tsmc_seq_wrappers_vendor_sync.v": (
        "3d3c02931891ef1fc501455935ad40f2ab39cf51d2c5ba00d06c63f6deb93e8f"
    ),
    "LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers_vendor_sync.v": (
        "3d3c02931891ef1fc501455935ad40f2ab39cf51d2c5ba00d06c63f6deb93e8f"
    ),
}

# Public structural/cell markers identifying all 5 confidential external BIO artifacts even if
# modified (e.g. 1-byte append), truncated, or renamed outside Bio/.
CONFIDENTIAL_CONTENT_RE = re.compile(
    rb"\b(?:bio_bdma_I_rbif|CM7AAB_DW_640|MB4SRLSDF|MB2SRLSDF|CKLNQD)\b"
    rb"|\bmodule\s+(?:bio_bdma(?:_I_rbif|_netlist_wrapper)?|MB[24]SRLSDF[A-Za-z0-9_]*"
    rb"|CKLNQD\b|SDF[A-Z0-9_]*D\b|AN[234]D\b|OR[234]D\b|INVD\b|ND[234]D\b|NR[234]D\b|CM7AAB_DW_640\b)"
)

ARCHIVE_MAGIC_SIGNATURES: tuple[tuple[bytes, str], ...] = (
    (b"\xfd7zXZ\x00", "xz"),
    (b"\x1f\x8b", "gzip"),
    (b"\x28\xb5\x2f\xfd", "zstd"),
    (b"BZh", "bzip2"),
    (b"PK\x03\x04", "zip"),
    (b"7z\xbc\xaf\x27\x1c", "7z"),
    (b"\x04\x22\x4d\x18", "lz4"),
)

MAX_DECOMPRESS_SAMPLE_BYTES = 1024 * 1024  # 1 MiB decompressed sample for archive inspection
MAX_ARCHIVE_BLOB_BYTES = 4 * 1024 * 1024
MAX_FULL_TEXT_SCAN_BYTES = 16 * 1024 * 1024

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


def _basename_parts(rel: str) -> tuple[str, str, list[str]]:
    base_low = posixpath.basename(rel).lower()
    stripped = base_low.lstrip(".")
    parts = stripped.split(".") if stripped else [""]
    return base_low, parts[0], parts[1:]


def has_forbidden_eda_ext(rel: str) -> bool:
    _, _, exts = _basename_parts(rel)
    return any(e in FORBIDDEN_BIO_TREE_EXTS for e in exts)


def check_forbidden_path(scope: str, rel: str) -> list[str]:
    if rel == PLACEHOLDER_REL:
        return []
    errs: list[str] = []
    base_low, stem, exts = _basename_parts(rel)
    if stem in FORBIDDEN_STEMS or any(s in base_low for s in FORBIDDEN_SUBSTR_STEMS):
        errs.append(
            f"{scope}: forbidden BIO netlist/companion stem in tracked path `{rel}` "
            "(keep confidential files outside the repo and use BAOCHIP_BIO_NETLIST_DIR)"
        )
    if is_bio_netlist_dir_path(rel):
        final_ext = exts[-1] if exts else ""
        embedded_bad = [e for e in exts if e in FORBIDDEN_BIO_TREE_EXTS or e == "json"]
        if base_low.startswith(".") or final_ext not in BIO_NETLIST_ALLOWLIST_EXTS or embedded_bad:
            errs.append(
                f"{scope}: `{rel}` violates Bio/Netlist/ allowlist "
                f"(only `{PLACEHOLDER_REL}` and non-hidden `.lean`/`.md` files are permitted)"
            )
    elif is_bio_guarded_path(rel):
        bad_exts = [e for e in exts if e in FORBIDDEN_BIO_TREE_EXTS]
        if bad_exts:
            errs.append(
                f"{scope}: forbidden Verilog/EDA/archive file `{rel}` under Bio/ "
                f"(matched extension(s) {bad_exts}; only `{PLACEHOLDER_REL}` is permitted)"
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


def resolve_history_range() -> tuple[list[str] | None, str, list[str]]:
    """Return `(rev_args_or_none, description, errors)` for history scanning (`P1-2`/`P1-4`)."""
    head_res = run_git("rev-parse", "--verify", "HEAD^{commit}")
    if head_res.returncode != 0:
        return None, "no-head", ["HEAD does not resolve to a valid commit"]
    head_sha = head_res.stdout.decode("ascii", errors="replace").strip()

    if all_refs:
        if explicit_base:
            base_res = run_git("rev-parse", "--verify", f"{explicit_base}^{{commit}}")
            if base_res.returncode != 0:
                return None, f"bad-base({explicit_base})", [
                    f"--base ref `{explicit_base}` does not resolve to a valid commit"
                ]
            base_sha = base_res.stdout.decode("ascii", errors="replace").strip()
            return ["--all", f"^{base_sha}"], f"--all ^({explicit_base})", []
        return ["--all"], "--all", []

    if explicit_base:
        base_res = run_git("rev-parse", "--verify", f"{explicit_base}^{{commit}}")
        if base_res.returncode != 0:
            return None, f"bad-base({explicit_base})", [
                f"--base ref `{explicit_base}` does not resolve to a valid commit"
            ]
        base_sha = base_res.stdout.decode("ascii", errors="replace").strip()
        if base_sha == head_sha:
            return None, f"empty({explicit_base}==HEAD)", []
        return [f"{base_sha}..HEAD"], f"{explicit_base}..HEAD", []

    # Default (no --base): check base refs in order WITHOUT premature `break` when local == HEAD
    # so commits on local `lqbewip` still scan against `origin/andreser/experimental/lqbewip`
    # or `@{upstream}` (`P1-4`).
    for cand in (
        "andreser/experimental/lqbewip",
        "origin/andreser/experimental/lqbewip",
        "@{upstream}",
    ):
        cand_res = run_git("rev-parse", "--verify", f"{cand}^{{commit}}")
        if cand_res.returncode == 0:
            cand_sha = cand_res.stdout.decode("ascii", errors="replace").strip()
            if cand_sha != head_sha:
                anc = run_git("merge-base", "--is-ancestor", head_sha, cand_sha)
                if anc.returncode != 0:
                    return [f"{cand_sha}..HEAD"], f"{cand}..HEAD", []

    # Fallback: scan last 20 commits if reachable, otherwise scan ALL reachable commits in HEAD
    # (including shallow clones such as --depth=5; never truncate to HEAD~1..HEAD, `P1-4`).
    h20 = run_git("rev-parse", "--verify", "HEAD~20^{commit}")
    if h20.returncode == 0:
        return ["HEAD~20..HEAD"], "HEAD~20..HEAD", []

    return ["HEAD"], "HEAD(all reachable)", []


def should_scan_content(rel: str) -> bool:
    if rel in GUARD_SCRIPT_ALLOWLIST:
        return False
    low = rel.lower()
    if low.endswith(".lean") or low.endswith(".md"):
        return False
    return True


def _detect_archive_magic(data: bytes) -> str | None:
    for magic, kind in ARCHIVE_MAGIC_SIGNATURES:
        if data.startswith(magic):
            return kind
    return None


def _decompress_sample(kind: str, data: bytes) -> bytes | None:
    if len(data) > MAX_ARCHIVE_BLOB_BYTES:
        return None
    try:
        if kind == "xz":
            return lzma.LZMADecompressor().decompress(data, max_length=MAX_DECOMPRESS_SAMPLE_BYTES)
        if kind == "gzip":
            with gzip.GzipFile(fileobj=io.BytesIO(data)) as gz:
                return gz.read(MAX_DECOMPRESS_SAMPLE_BYTES)
        if kind == "bzip2":
            return bz2.BZ2Decompressor().decompress(data, max_length=MAX_DECOMPRESS_SAMPLE_BYTES)
        if kind == "zip":
            chunks: list[bytes] = []
            remaining = MAX_DECOMPRESS_SAMPLE_BYTES
            with zipfile.ZipFile(io.BytesIO(data)) as zf:
                for info in zf.infolist():
                    if remaining <= 0:
                        break
                    with zf.open(info) as member:
                        part = member.read(remaining)
                    chunks.append(part)
                    remaining -= len(part)
            return b"".join(chunks)
    except Exception:
        return None
    return None


def _scan_blob_data(
    sha: str,
    size: int,
    data: bytes,
    contexts: list[tuple[str, str, bool, bool]],
) -> list[str]:
    """Check one loaded blob against confidential SHA-256 pins and content/archive markers."""
    errs: list[str] = []
    digest_hex: str | None = None

    need_sha = (size in CONFIDENTIAL_DIGESTS) or any(
        rel in PINNED_PUBLIC_WRAPPER_SHA256 for _sc, rel, _dig, _cnt in contexts
    )
    if need_sha:
        digest_hex = hashlib.sha256(data).hexdigest()

    # 1. Exact confidential SHA-256 pin check (all contexts where size matched).
    targets = CONFIDENTIAL_DIGESTS.get(size)
    if targets and digest_hex is not None:
        matched_name = targets.get(digest_hex)
        if matched_name is not None:
            for scope, rel, want_dig, _want_cnt in contexts:
                if want_dig:
                    errs.append(
                        f"{scope}: blob `{sha[:12]}` at `{rel}` matches pinned confidential BIO "
                        f"artifact `{matched_name}` ({size} B, sha256={digest_hex}); NEVER commit "
                        "confidential netlist or companion bytes under any filename"
                    )

    # 2. Content-marker & compressed-archive scan (non-.lean/non-.md contexts).
    content_contexts = []
    for scope, rel, _want_dig, want_cnt in contexts:
        if not want_cnt:
            continue
        pinned_pub = PINNED_PUBLIC_WRAPPER_SHA256.get(rel)
        if pinned_pub is not None and digest_hex == pinned_pub:
            continue
        content_contexts.append((scope, rel))
    if not content_contexts or size == 0:
        return errs

    arch_kind = _detect_archive_magic(data)
    arch_marker: str | None = None
    if arch_kind is not None:
        sample = _decompress_sample(arch_kind, data)
        if sample is not None:
            m_arch = CONFIDENTIAL_CONTENT_RE.search(sample)
            if m_arch is not None:
                arch_marker = m_arch.group(0).decode("ascii", errors="replace")

    scan_view = (
        data if len(data) <= MAX_FULL_TEXT_SCAN_BYTES else data[:65536] + b"\n" + data[-65536:]
    )
    m_txt = CONFIDENTIAL_CONTENT_RE.search(scan_view)
    txt_marker = m_txt.group(0).decode("ascii", errors="replace") if m_txt is not None else None

    for scope, rel in content_contexts:
        if arch_kind is not None and is_bio_guarded_path(rel):
            errs.append(
                f"{scope}: `{rel}` (blob `{sha[:12]}`) contains forbidden compressed/archive "
                f"payload ({arch_kind}) under Bio path"
            )
        elif arch_marker is not None and arch_kind is not None:
            errs.append(
                f"{scope}: `{rel}` (blob `{sha[:12]}`) compressed {arch_kind} payload matches "
                f"confidential BIO netlist/cell marker `{arch_marker}`"
            )
        elif txt_marker is not None:
            errs.append(
                f"{scope}: `{rel}` (blob `{sha[:12]}`) matches confidential BIO netlist/cell "
                f"marker `{txt_marker}`"
            )
    return errs


def batch_scan_queued_blobs(
    scan_queue: dict[str, tuple[int, list[tuple[str, str, bool, bool]]]],
) -> list[str]:
    """Stream all queued blobs in ONE `git cat-file --batch` subprocess (fail-closed)."""
    if not scan_queue:
        return []
    shas = sorted(scan_queue.keys())
    payload = ("\n".join(shas) + "\n").encode("ascii")
    proc = subprocess.Popen(
        ["git", "-C", str(root), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert proc.stdin is not None and proc.stdout is not None and proc.stderr is not None
    # Feed SHAs via a short-lived writer or small input (max ~100 KB even for 2500 SHAs);
    # use threads-free non-blocking approach only when needed, or write in a background thread.
    import threading

    write_err: list[str] = []

    def _writer() -> None:
        try:
            proc.stdin.write(payload)
            proc.stdin.close()
        except OSError as exc:
            write_err.append(str(exc))

    wt = threading.Thread(target=_writer, daemon=True)
    wt.start()

    errs: list[str] = []
    for sha in shas:
        hdr = proc.stdout.readline()
        if not hdr:
            errs.append(f"git cat-file --batch truncated stream before blob `{sha}`")
            break
        hdr_s = hdr.decode("ascii", errors="replace").strip()
        parts = hdr_s.split()
        if len(parts) != 3 or parts[1] != "blob" or not parts[2].isdigit():
            errs.append(f"git cat-file --batch invalid/missing blob `{sha}`: `{hdr_s}`")
            break
        blob_sz = int(parts[2])
        data = proc.stdout.read(blob_sz)
        nl = proc.stdout.read(1)
        if len(data) != blob_sz or nl != b"\n":
            errs.append(f"git cat-file --batch short read on blob `{sha}` ({len(data)}/{blob_sz})")
            break
        expected_sz, contexts = scan_queue[sha]
        errs.extend(_scan_blob_data(sha, blob_sz if expected_sz < 0 else expected_sz, data, contexts))

    wt.join(timeout=10)
    stderr_b = proc.stderr.read()
    rc = proc.wait()
    if write_err:
        errs.append(f"git cat-file --batch stdin error: {write_err[0]}")
    if rc != 0:
        msg = stderr_b.decode("utf-8", errors="replace").strip()
        errs.append(f"git cat-file --batch failed (rc={rc}): {msg}")
    return errs


errors: list[str] = []
obj_info: dict[str, tuple[str, int]] = {}
blob_cache: dict[str, bytes] = {}
# sha -> (size, [(scope, rel, check_digest, check_content), ...])
scan_queue: dict[str, tuple[int, list[tuple[str, str, bool, bool]]]] = {}


def queue_blob_scan(scope: str, rel: str, sha: str, size: int) -> None:
    want_dig = size in CONFIDENTIAL_DIGESTS
    want_cnt = should_scan_content(rel)
    if not want_dig and not want_cnt:
        return
    entry = scan_queue.get(sha)
    if entry is None:
        scan_queue[sha] = (size, [(scope, rel, want_dig, want_cnt)])
    else:
        entry[1].append((scope, rel, want_dig, want_cnt))


head_entries, head_ls_errs = collect_head_entries()
errors.extend(head_ls_errs)

idx_entries, idx_ls_errs = collect_index_entries()
errors.extend(idx_ls_errs)

head_path_sha: dict[str, str] = {}
for mode, objtype, sha, size, rel in head_entries:
    head_path_sha[rel] = sha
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

# 2. Validate ALL HEAD entries (paths, Bio modes, Bio 1 MiB cap, digests, content markers).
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
        queue_blob_scan("HEAD", rel, sha, size)

# 3. Validate ALL index entries (paths, Bio modes, Bio 1 MiB cap, digests, content markers).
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
    queue_blob_scan("index", rel, sha, sz)

# 4. Scan commit history (<base>..HEAD or --all-refs) for commit-then-revert leaks (`P1-2`/`P1-4`/`P1-7`).
hist_args, hist_desc, range_errs = resolve_history_range()
errors.extend(range_errs)
hist_blobs_checked = 0
if hist_args is not None:
    scope_h = f"history({hist_desc})"

    # 4a. Object-graph scan (`git rev-list --objects <range>`).
    rl_res = run_git("rev-list", "--objects", *hist_args)
    if rl_res.returncode != 0:
        msg = rl_res.stderr.decode("utf-8", errors="replace").strip()
        errors.append(f"{scope_h}: git rev-list --objects failed: {msg}")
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
                errors.append(f"{scope_h}: fail-closed missing object info for `{sha}` (`{rel}`)")
                continue
            otype, sz = info
            if otype != "blob":
                continue
            hist_blobs_checked += 1
            errors.extend(check_forbidden_path(scope_h, rel))
            if rel == PLACEHOLDER_REL:
                _, ph_errs = validate_canonical_placeholder(scope_h, "100644", sha, blob_cache)
                errors.extend(ph_errs)
            if is_bio_guarded_path(rel) and sz > BIO_MAX_TRACKED_BYTES:
                errors.append(
                    f"{scope_h}: historical blob `{sha[:12]}` at `{rel}` is {sz} B "
                    f"(> {BIO_MAX_TRACKED_BYTES} B 1 MiB limit; commit-then-revert leak blocked)"
                )
            queue_blob_scan(scope_h, rel, sha, sz)

    # 4b. Mode & per-path delta scan (`git log -m --root --raw -z`) catches symlinks/gitlinks,
    #     copy-of-existing-blob-to-forbidden-path-then-revert, AND duplicate/pre-base >1 MiB or
    #     confidential blobs that `rev-list --objects` deduplicated or excluded (`P1-7`).
    raw_res = run_git(
        "-c", "core.quotepath=false",
        "log", "-m", "--root", "--format=", "--raw", "-z", "--no-abbrev", "--no-renames",
        *hist_args,
    )
    if raw_res.returncode != 0:
        msg = raw_res.stderr.decode("utf-8", errors="replace").strip()
        errors.append(f"{scope_h}: git log --raw failed: {msg}")
    else:
        toks = raw_res.stdout.split(b"\0")
        i = 0
        raw_entries: list[tuple[str, str, str]] = []
        seen_raw: set[tuple[str, str, str]] = set()
        while i < len(toks):
            tok = toks[i]
            i += 1
            if not tok:
                continue
            tok_s = tok.lstrip(b"\n").decode("ascii", errors="replace")
            if not tok_s.startswith(":"):
                continue
            if i >= len(toks):
                errors.append(f"{scope_h}: malformed git log --raw trailing header")
                break
            rel = toks[i].decode("utf-8", errors="surrogateescape")
            i += 1
            parts = tok_s[1:].split()
            if len(parts) < 5:
                errors.append(f"{scope_h}: malformed git log --raw header `{tok_s}`")
                continue
            _old_mode, new_mode, _old_sha, new_sha, status = (
                parts[0], parts[1], parts[2], parts[3], parts[4]
            )
            if status == "D" or new_mode == "000000":
                continue
            key = (new_mode, new_sha, rel)
            if key in seen_raw:
                continue
            seen_raw.add(key)
            raw_entries.append(key)

        raw_blob_shas = [sha for mode, sha, _ in raw_entries if mode != "160000"]
        errors.extend(batch_object_info(raw_blob_shas, obj_info))
        for new_mode, new_sha, rel in raw_entries:
            errors.extend(check_forbidden_path(scope_h, rel))
            errors.extend(check_bio_mode(scope_h, new_mode, rel))
            if rel == PLACEHOLDER_REL:
                _, ph_errs = validate_canonical_placeholder(scope_h, new_mode, new_sha, blob_cache)
                errors.extend(ph_errs)
            if new_mode == "160000":
                continue
            info = obj_info.get(new_sha)
            if info is None or info[0] != "blob":
                errors.append(
                    f"{scope_h}: fail-closed missing or non-blob object `{new_sha}` for `{rel}` "
                    f"(got {info!r})"
                )
                continue
            _, sz = info
            if is_bio_guarded_path(rel) and sz > BIO_MAX_TRACKED_BYTES:
                errors.append(
                    f"{scope_h}: historical blob `{new_sha[:12]}` at `{rel}` is {sz} B "
                    f"(> {BIO_MAX_TRACKED_BYTES} B 1 MiB limit; commit-then-revert leak blocked)"
                )
            queue_blob_scan(scope_h, rel, new_sha, sz)

# 5. Execute all queued SHA-256 pin & content-marker scans in ONE batched `git cat-file --batch`.
errors.extend(batch_scan_queued_blobs(scan_queue))

if errors:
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
    f"scanned={len(scan_queue)} blobs, 0 forbidden companions/digests)"
)
PY
