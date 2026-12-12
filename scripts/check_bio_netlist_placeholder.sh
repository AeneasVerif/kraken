#!/usr/bin/env bash
# Fast confidentiality guard for the Baochip-1x BIO netlist placeholder.
#
# Enforces (fail-closed):
#   1. Both HEAD and the git index contain the exact canonical one-line placeholder at
#      LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v
#      with git mode 100644, exact size 293 bytes, and canonical SHA-256
#      855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad.
#   2. Across the index, HEAD, and commit/object history (<base>..HEAD, or --all-refs):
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
#      - Rejects any tracked or pathless-tag blob anywhere in the repo whose (size, SHA-256)
#        matches any of the 5 pinned confidential BIO artifacts from BioArtifacts.lean.
#      - Rejects ANY non-allowlisted compressed/archive blob repo-wide — both offset-0 AND
#        offset-padded/embedded (xz, gzip, zstd, bzip2, zip, 7z, lz4, rar, ar, cpio, lzip,
#        lzop, cab, squashfs, xar, tar ustar/v7, zlib) — NEVER exempting `.lean`/`.md` files
#        and failing closed on opaque, padded, large, encrypted, or corrupted archives.
#      - Decodes and inspects pure AND wrapped/fenced/commented/PEM/JSON/quoted/URL-safe/
#        unpadded/nested base64, hex-encoded (`xxd -p`), and UTF-16 payloads against archive
#        magic, confidential SHA-256 digests, and confidential BIO netlist/cell markers.
#      - Scans full plaintext blobs (no size truncation) for confidential BIO netlist/cell
#        markers (including suffixed identifiers, escaped `\` identifiers, `/* */` comments,
#        and all BIO stdcell families); scans `.lean`/`.md` blobs for unanchored Verilog
#        module-body dumps (covering all BIO submodule & stdcell families) and unanchored
#        gate-level instantiations (`>= 1` in `.md`, `>= 40` in `.lean`, supporting positional
#        ports and multi-gate single lines).
#      - Rejects any tracked 120000 symlink, 160000 gitlink, or > 1 MiB blob under
#        Bio/ or tier1/Bao1xBioNetlist/ (case-insensitive) in index, HEAD, and both
#        object-graph (rev-list, incl. pathless tag-to-blob SHAs) and per-path delta
#        (git log --raw) history scans.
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
      sed -n '2,47p' "${BASH_SOURCE[0]}"
      exit 0
      ;;
    *)
      echo "ERROR: unexpected argument: $1" >&2
      exit 2
      ;;
  esac
done

export GIT_OPTIONAL_LOCKS=0

SCRIPT_SELF="${BASH_SOURCE[0]}"
exec python3 -B - "$ROOT" "$BASE_REF" "$ALL_REFS" "$SCRIPT_SELF" ${EXTRA_DIGESTS[@]+"${EXTRA_DIGESTS[@]}"} <<'PY'
from __future__ import annotations

import base64
import hashlib
import json
import multiprocessing
import os
import posixpath
import re
import stat
import subprocess
import sys
import threading
import zlib
from pathlib import Path

root = Path(sys.argv[1]).resolve()
explicit_base = sys.argv[2]
all_refs = sys.argv[3] == "1"
script_self = Path(sys.argv[4]).resolve()
extra_digest_args = sys.argv[5:]

PLACEHOLDER_REL = "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v"
PATHLESS_BLOB_LABEL = "<pathless-ref-blob>"
PLACEHOLDER_PREFIX = b"PLACEHOLDER_REPLACE_ME"
PLACEHOLDER_EXACT_BYTES = 293
PLACEHOLDER_CANONICAL_SHA256 = (
    "855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad"
)
BIO_MAX_TRACKED_BYTES = 1024 * 1024  # 1 MiB
GUARD_SCRIPT_MAX_BYTES = 128 * 1024  # 128 KiB cap on allowlisted guard scripts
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

# Paths of the guard & its self-test: exempt ONLY from plain CONFIDENTIAL_CONTENT_RE text
# scanning (NEVER from archive-magic, confidential SHA-256 digests, size cap, or bulk gate
# dump checks).
GUARD_SELF_SCRIPTS = frozenset(
    {
        "scripts/check_bio_netlist_placeholder.sh",
        "scripts/test_check_bio_netlist_placeholder.py",
    }
)
GUARD_TEXT_REGEX_ALLOWLIST = GUARD_SELF_SCRIPTS | {PLACEHOLDER_REL}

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

# Explicit SHA-256 allowlist for legitimate tracked archives (0 exist across all 61,020 blobs).
PINNED_PUBLIC_ARCHIVE_SHA256: dict[str, str] = {}

_MOD_SEP = rb"(?:\s+|/\*[^*]*\*/)+\\?"
_MOD_PUNCT = rb"(?:\s+|/\*[^*]*\*/)*(?:\(|#\s*\(|;)"
_BIO_AND_STDCELL_MOD_NAMES = (
    rb"(?:bio_bdma[A-Za-z0-9_]*|MB[24]SRLSDF[A-Za-z0-9_]*|CKLNQD[A-Za-z0-9_]*"
    rb"|CM7AAB_DW_640[A-Za-z0-9_]*|SNPS_CLOCK_GATE_HIGH_[A-Za-z0-9_]*"
    rb"|picorv32_0_[A-Za-z0-9_]*|picorv32_regs_bio[0-9]+|picorv32_pcpi_fast_mul[0-9]+"
    rb"|apb_sfr2_[0-9A-Za-z_]+|axil_crossbar_[0-9A-Za-z_]+|axil_cdc_[0-9A-Za-z_]+"
    rb"|axil_register_[0-9A-Za-z_]+|regfifo[0-3]|pio_divider[0-3]|Ram_1rw_s_[0-9A-Za-z_]+"
    rb"|rbspmux_[0-9A-Za-z_]+|scc_ff_[0-9A-Za-z_]+"
    rb"|SDF[A-Z0-9_]*D|DF[A-Z0-9_]*D|LNQ[A-Z0-9_]*D|AN[234][A-Z0-9_]*D|OR[234][A-Z0-9_]*D"
    rb"|INVD|BUFFD|DCCKB[A-Z0-9_]*D|CKBD|CKND|ND[234][A-Z0-9_]*D|NR[234][A-Z0-9_]*D"
    rb"|AOI[0-9A-Z_]*D|OAI[0-9A-Z_]*D|AO[0-9]{2,}[A-Z0-9_]*D|OA[0-9]{2,}[A-Z0-9_]*D"
    rb"|MUX[24][A-Z0-9_]*D|INR[234][A-Z0-9_]*D|IND[234][A-Z0-9_]*D"
    rb"|XOR[234][A-Z0-9_]*D|XNR[234][A-Z0-9_]*D|FA1D|HA1D|MAOI[0-9A-Z_]*D|MOAI[0-9A-Z_]*D|TIE[HL])"
)
_GATE_CELL_NAMES = (
    rb"(?:MB[24]SRLSDF[A-Za-z0-9_]*|CKLNQD[A-Za-z0-9_]*|SDF[A-Z0-9_]*D|DF[A-Z0-9_]*D|LNQ[A-Z0-9_]*D"
    rb"|AOI[0-9A-Z_]+D|OAI[0-9A-Z_]+D|AO[0-9]{2,}[A-Z0-9_]*D|OA[0-9]{2,}[A-Z0-9_]*D"
    rb"|MAOI[0-9A-Z_]+D|MOAI[0-9A-Z_]+D|INR[234][A-Z0-9_]*D|IND[234][A-Z0-9_]*D"
    rb"|MUX[24][A-Z0-9_]*D|XOR[234][A-Z0-9_]*D|XNR[234][A-Z0-9_]*D"
    rb"|FA1D|HA1D|BUFFD|DCCKB[A-Z0-9_]*D|CKBD|CKND|INVD|AN[234]D|OR[234]D|ND[234]D|NR[234]D|TIE[HL])"
)

# Fast split non-.lean/non-.md BIO netlist & stdcell content matchers (R95 P1-9 + R96):
# Splitting direct tokens / `module` decls / cell insts gives a 25x speedup over one 50-branch
# regex while matching the exact same language (note `\b` matches right after escaped `\`).
CONFIDENTIAL_DIRECT_RE = re.compile(
    rb"\b(?:bio_bdma_I_rbif[A-Za-z0-9_]*|CM7AAB_DW_640[A-Za-z0-9_]*"
    rb"|SNPS_CLOCK_GATE_HIGH_[A-Za-z0-9_]*|MB[24]SRLSDF[A-Za-z0-9_]*|CKLNQD[A-Za-z0-9_]*)\b"
    rb"|/\*\s*Generated by Yosys\b"
)
CONFIDENTIAL_MOD_RE = re.compile(
    rb"\bmodule" + _MOD_SEP + _BIO_AND_STDCELL_MOD_NAMES + rb"\b"
)

# Unanchored high-precision Verilog module-header & gate-dump patterns for `.lean`/`.md` (R96):
# catches `(* attr *) module ...`, `/* c */ module ...`, `module \escaped`, ALL 968 BIO
# netlist submodule families, positional ports, and single-line multi-gate dumps, while
# requiring Verilog module header punctuation `(`, `#(`, or `;` to avoid Lean string literals.
LEAN_MD_MODULE_HDR_RE = re.compile(
    rb"\bmodule" + _MOD_SEP + _BIO_AND_STDCELL_MOD_NAMES + rb"\b" + _MOD_PUNCT
)
# Unanchored gate-level cell instantiation (works on named, positional, escaped, and 1-line packed):
LEAN_MD_GATE_INST_RE = re.compile(
    rb"\b" + _GATE_CELL_NAMES + rb"\s+[\\A-Za-z_][A-Za-z0-9_$/\\]*\s*\("
)
# Literal-anchored `D ` prefilter (SIMD `memmem` jump; 8x faster than `(?:D|TIE[HL])` alternation).
LEAN_MD_GATE_D_PRE_RE = re.compile(rb"D [\\A-Za-z_][A-Za-z0-9_$/\\]*[ \t]*\(")
MD_MAX_GATE_INSTS = 1     # 0 legitimate .md files contain gate instantiations
LEAN_MAX_GATE_INSTS = 40  # synthetic tests: BioModuleCecTest=26, BioElabTest=17
GUARD_MAX_GATE_INSTS = 40

# Base64 / Hex / UTF-16 extraction constants (R96).
_B64_CHARS = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/_-="
_B64_WS = _B64_CHARS + b"\r\n\t "
_HEX_CHARS = b"0123456789abcdefABCDEF"
_HEX_WS = _HEX_CHARS + b"\r\n\t "
# NOTE: NEVER include `/` or `+` or `-` or `_` or `=` in _LINE_TRIM (they are valid base64 chars!).
_LINE_TRIM = b" \t\r\"'`,;()[]{}"
MIN_B64_LINE_LEN = 16
MIN_B64_BLOCK_LEN = 48
MIN_HEX_BLOCK_LEN = 64
MAX_B64_RECURSION = 3
_QUOTED_B64_RE = re.compile(rb'"([A-Za-z0-9+/_-]{48,}={0,2})"')
# Fast literal-anchored C `memchr`/`memmem` prechecks (NO leading `[ \t]*` wildcards).
_ENC_PRE_WRAP_RE = re.compile(
    rb"\n[A-Za-z0-9+/_-]{16,}={0,2}\r?\n[A-Za-z0-9+/_-]{16,}={0,2}\r?(?:\n|$)"
)
_ENC_PRE_IND_WRAP_RE = re.compile(
    rb"\n  [A-Za-z0-9+/_-]{16,}={0,2}\r?\n  [A-Za-z0-9+/_-]{16,}={0,2}\r?(?:\n|$)"
)
_ENC_PRE_LINE48_RE = re.compile(rb"\n[A-Za-z0-9+/_-]{48,}={0,2}\r?(?:\n|$)")
_ENC_PRE_CMT_RE = re.compile(rb"(?:#|//|--)[ \t]?[A-Za-z0-9+/_-]{32,}={0,2}\r?(?:\n|$)")
_V7_TAR_CHK_RE = re.compile(rb"^[0-7 ]{5,7}[\x00 ]+$")

# Offset-0 archive/compression magic signatures (split byte literals so this script never
# embeds raw magic sequences in its own source blob).
OFFSET0_ARCHIVE_MAGICS: tuple[tuple[bytes, str], ...] = (
    (b"\xfd" + b"7zXZ\x00", "xz"),
    (b"\x1f" + b"\x8b", "gzip"),
    (b"\x28" + b"\xb5\x2f\xfd", "zstd"),
    (b"BZ" + b"h", "bzip2"),
    (b"PK" + b"\x03\x04", "zip"),
    (b"7z" + b"\xbc\xaf\x27\x1c", "7z"),
    (b"\x04" + b"\x22\x4d\x18", "lz4"),
    (b"Rar" + b"!\x1a\x07", "rar"),
    (b"!<ar" + b"ch>\n", "ar"),
    (b"070" + b"701", "cpio"),
    (b"070" + b"702", "cpio"),
    (b"070" + b"707", "cpio"),
    (b"LZ" + b"IP", "lzip"),
    (b"\x89LZ" + b"O\x00\r\n\x1a\n", "lzop"),
    (b"MS" + b"CF\x00\x00\x00\x00", "cab"),
    (b"hs" + b"qs", "squashfs"),
    (b"xa" + b"r!", "xar"),
)
# Unambiguous embedded archive/compression signatures anywhere in a blob (blocks 1-byte/SFX
# prefix bypasses; verified 0 false positives across all 61,020 repo blobs).
EMBEDDED_ARCHIVE_MAGICS: tuple[tuple[bytes, str], ...] = (
    (b"\xfd" + b"7zXZ\x00", "xz"),
    (b"7z" + b"\xbc\xaf\x27\x1c", "7z"),
    (b"\x28" + b"\xb5\x2f\xfd", "zstd"),
    (b"\x04" + b"\x22\x4d\x18", "lz4"),
    (b"Rar" + b"!\x1a\x07", "rar"),
    (b"\x89LZ" + b"O\x00\r\n\x1a\n", "lzop"),
    (b"!<ar" + b"ch>\n", "ar"),
    (b"ust" + b"ar\x0000", "tar"),
    (b"ust" + b"ar  \x00", "tar"),
)
_TAR_USTAR0 = b"ust" + b"ar\x00"
_TAR_USTARSP = b"ust" + b"ar "
_EMB_ARCHIVE_SINGLE_RE = re.compile(
    rb"\xfd" + rb"7zXZ\x00"
    + rb"|7z" + rb"\xbc\xaf\x27\x1c"
    + rb"|\x28" + rb"\xb5\x2f\xfd"
    + rb"|\x04" + rb"\x22\x4d\x18"
    + rb"|Rar" + rb"!\x1a\x07"
    + rb"|\x89LZ" + rb"O\x00\r\n\x1a\n"
    + rb"|!<ar" + rb"ch>\n"
    + rb"|ust" + rb"ar\x0000"
    + rb"|ust" + rb"ar  \x00"
    + rb"|PK" + rb"\x03\x04"
    + rb"|\x1f" + rb"\x8b\x08"
    + rb"|BZh[1-9]1AY" + rb"&SY"
)
_ZIP_LFH = b"PK" + b"\x03\x04"
_ZIP_EOCD = b"PK" + b"\x05\x06"
_GZIP_DEFLATE = b"\x1f" + b"\x8b\x08"
_BZIP2_BLK = b"1AY" + b"&SY"
BZIP2_EMBEDDED_RE = re.compile(rb"BZh[1-9]1AY" + rb"&SY")
_PNG_MAGIC = b"\x89P" + b"NG\r\n\x1a\n"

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


def check_forbidden_path(scope: str, rel: str) -> list[str]:
    if rel in (PLACEHOLDER_REL, PATHLESS_BLOB_LABEL):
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

    h20 = run_git("rev-parse", "--verify", "HEAD~20^{commit}")
    if h20.returncode == 0:
        return ["HEAD~20..HEAD"], "HEAD~20..HEAD", []

    return ["HEAD"], "HEAD(all reachable)", []


def _is_v7_tar_header(data: bytes) -> bool:
    if len(data) < 512:
        return False
    chk = data[148:156]
    if not _V7_TAR_CHK_RE.match(chk):
        return False
    try:
        stored = int(chk.rstrip(b"\x00 ").strip(), 8)
    except ValueError:
        return False
    if stored == 0:
        return False
    computed = sum(data[:148]) + 8 * 32 + sum(data[156:512])
    return computed == stored


def _detect_archive_magic(data: bytes) -> str | None:
    """Detect offset-0 AND offset-padded/embedded archive/compression payloads (R96)."""
    for magic, kind in OFFSET0_ARCHIVE_MAGICS:
        if data.startswith(magic):
            return kind
    if len(data) >= 6 and data[0] == 0x78 and data[1] in (0x01, 0x5E, 0x9C, 0xDA):
        try:
            out = zlib.decompressobj().decompress(data, 64)
            if out:
                return "zlib"
        except Exception:
            pass
    if len(data) >= 265 and data[257:263] in (_TAR_USTAR0, _TAR_USTARSP):
        return "tar"
    if _is_v7_tar_header(data):
        return "tar-v7"
    # Single-pass C regex across all embedded archive signatures (5x faster than 12 `in` loops).
    m_emb = _EMB_ARCHIVE_SINGLE_RE.search(data)
    if m_emb is not None:
        hit = m_emb.group(0)
        for magic, kind in EMBEDDED_ARCHIVE_MAGICS:
            if hit == magic:
                return f"{kind}(embedded)"
        if hit == _ZIP_LFH:
            if _ZIP_EOCD in data:
                return "zip(embedded)"
        elif hit == _GZIP_DEFLATE:
            return "gzip(embedded)"
        else:
            return "bzip2(embedded)"
    if not data.startswith(_PNG_MAGIC) and len(data) >= 8:
        head = data[:512]
        for zmag in (b"\x78\x9c", b"\x78\xda", b"\x78\x01", b"\x78\x5e"):
            pos = head.find(zmag)
            if pos > 0:
                try:
                    out = zlib.decompressobj().decompress(data[pos:], 64)
                    if len(out) >= 16:
                        return "zlib(embedded)"
                except Exception:
                    pass
    return None


def _decode_b64_chunk(raw: bytes) -> bytes | None:
    norm = raw.replace(b"-", b"+").replace(b"_", b"/")
    pad = (-len(norm)) % 4
    if pad == 3 or len(norm) < MIN_B64_BLOCK_LEN:
        return None
    try:
        return base64.b64decode(norm + (b"=" * pad), validate=True)
    except Exception:
        return None


def _strip_comment_prefix(ln: bytes) -> bytes:
    """Strip one optional comment/quote prefix (`# `, `// `, `-- `, `> `) without touching `/`
    when it is the start of a base64 token (e.g. `/Td6WFo...`)."""
    s = ln.lstrip(b" \t")
    if s.startswith(b"//"):
        return s[2:].lstrip(b" \t")
    if s.startswith(b"--"):
        return s[2:].lstrip(b" \t")
    if s.startswith((b"#", b">")):
        return s[1:].lstrip(b" \t")
    return s


def _extract_encoded_payloads(data: bytes) -> list[tuple[str, bytes]]:
    """Extract decoded payloads from pure/wrapped/fenced/commented/PEM/quoted/URL-safe/unpadded
    base64 (up to 3 nested layers), hex (`xxd -p`), and UTF-16LE/BE encodings (R96)."""
    out: list[tuple[str, bytes]] = []
    if len(data) < 16:
        return out

    # 1. UTF-16 BOM or NUL-interleaved UTF-16 ASCII.
    if data.startswith((b"\xff\xfe", b"\xfe\xff")):
        try:
            out.append(("utf-16", data.decode("utf-16").encode("utf-8")))
        except UnicodeDecodeError:
            pass
    elif b"\x00" in data[:64] and data[:64].count(b"\x00") >= 16:
        for enc in ("utf-16-le", "utf-16-be"):
            try:
                txt = data.decode(enc)
                if sum(1 for ch in txt[:64] if 9 <= ord(ch) < 127) >= 24:
                    out.append((enc, txt.encode("utf-8")))
                    break
            except UnicodeDecodeError:
                pass

    if len(data) < MIN_B64_BLOCK_LEN:
        return out

    # Fast C-level `memchr` gate: skip Python line splitting on >97% of blobs that have no
    # first-line base64/hex, no wrapped/long base64/hex lines, no quoted >=48B b64, and no hex.
    head_probe = b"\n" + data[:512]
    has_candidate = (
        (not data[:64].translate(None, _HEX_WS))
        or (_ENC_PRE_LINE48_RE.search(head_probe) is not None)
        or (_ENC_PRE_WRAP_RE.search(head_probe) is not None)
        or (_ENC_PRE_IND_WRAP_RE.search(head_probe) is not None)
        or (b'"' in data and _QUOTED_B64_RE.search(data) is not None)
        or (_ENC_PRE_WRAP_RE.search(data) is not None)
        or (_ENC_PRE_LINE48_RE.search(data) is not None)
        or (_ENC_PRE_IND_WRAP_RE.search(data) is not None)
        or (_ENC_PRE_CMT_RE.search(data) is not None)
    )
    if not has_candidate:
        return out

    # 2. Collect candidate base64 & hex blocks from lines and double-quoted strings.
    b64_runs: list[bytes] = []
    hex_runs: list[bytes] = []
    cur_b64: list[bytes] = []
    cur_hex: list[bytes] = []

    def _flush_hex() -> None:
        if cur_hex:
            joined = b"".join(cur_hex)
            if len(joined) >= MIN_HEX_BLOCK_LEN and len(joined) % 2 == 0:
                hex_runs.append(joined)
            cur_hex.clear()

    def _flush() -> None:
        if cur_b64:
            joined = b"".join(cur_b64)
            if len(joined) >= MIN_B64_BLOCK_LEN:
                b64_runs.append(joined)
            cur_b64.clear()
        _flush_hex()

    # Fast check for space-separated pure hex dumps (e.g. `6d 6f 64 75 6c 65 ...`):
    if len(data) >= MIN_HEX_BLOCK_LEN and not data[:64].translate(None, _HEX_WS):
        if not data.translate(None, _HEX_WS):
            compact_hex = b"".join(data.split())
            if len(compact_hex) >= MIN_HEX_BLOCK_LEN and len(compact_hex) % 2 == 0:
                hex_runs.append(compact_hex)

    # Fast C-level extraction of quoted single-line base64/hex literals (JSON/Lean/Python/C).
    if b'"' in data:
        for m in _QUOTED_B64_RE.finditer(data):
            qpart = m.group(1)
            b64_runs.append(qpart)
            if (
                len(qpart) >= MIN_HEX_BLOCK_LEN
                and len(qpart) % 2 == 0
                and not qpart.translate(None, _HEX_CHARS)
            ):
                hex_runs.append(qpart)

    for ln in data.splitlines():
        if len(ln) < MIN_B64_LINE_LEN:
            if cur_b64:
                s_tail = ln.strip(_LINE_TRIM)
                if s_tail and b" " not in s_tail and not s_tail.translate(None, _B64_CHARS):
                    cur_b64.append(s_tail)
                    if not s_tail.translate(None, _HEX_CHARS):
                        cur_hex.append(s_tail)
                    else:
                        _flush_hex()
                    continue
            _flush()
            continue

        s = ln.strip()
        if not s:
            _flush()
            continue
        if b" " in s:
            # Only comment-prefixed base64 (`# <b64>`, `// <b64>`, `-- <b64>`, `> <b64>`) can
            # contain a space before a single space-free base64 token.
            if s[0] in (35, 47, 45, 62):  # '#', '/', '-', '>'
                cand = _strip_comment_prefix(s)
                if not cand.startswith((b"-----", b"```")):
                    sc = cand.strip(_LINE_TRIM)
                    if len(sc) >= MIN_B64_LINE_LEN and b" " not in sc and not sc.translate(None, _B64_CHARS):
                        cur_b64.append(sc)
                        if not sc.translate(None, _HEX_CHARS):
                            cur_hex.append(sc)
                        else:
                            _flush_hex()
                        continue
            _flush()
            continue
        if s.startswith((b"-----", b"```")):
            _flush()
            continue
        sc = s.strip(_LINE_TRIM)
        if len(sc) >= MIN_B64_LINE_LEN and not sc.translate(None, _B64_CHARS):
            cur_b64.append(sc)
            if not sc.translate(None, _HEX_CHARS):
                cur_hex.append(sc)
            else:
                _flush_hex()
            continue
        _flush()
    _flush()

    # Decode base64 runs (up to MAX_B64_RECURSION nested layers).
    # Skip all-lowercase / all-uppercase identifiers (real >=48-char base64 of ASCII/binary
    # always contains mixed case; hex-only runs are decoded in the hex loop below).
    for run in b64_runs:
        if run.islower() or run.isupper():
            continue
        cur = run
        for depth in range(1, MAX_B64_RECURSION + 1):
            dec = _decode_b64_chunk(cur)
            if dec is None:
                break
            lbl = "base64" if depth == 1 else f"base64(depth={depth})"
            out.append((lbl, dec))
            nxt = b"".join(dec.split())
            if len(nxt) >= MIN_B64_BLOCK_LEN and not nxt.translate(None, _B64_CHARS):
                cur = nxt
            else:
                break

    # Decode hex runs (skipping bare 64-char SHA-256 hex literals and zero-only runs).
    for hrun in hex_runs:
        if len(hrun) == 64:
            continue
        try:
            out.append(("hex", bytes.fromhex(hrun.decode("ascii"))))
        except ValueError:
            pass

    return out


def _has_gate_inst_candidate(data: bytes) -> bool:
    if b"(" not in data:
        return False
    return (
        LEAN_MD_GATE_D_PRE_RE.search(data) is not None
        or b"D\t" in data
        or b"TIEH" in data
        or b"TIEL" in data
    )


def _match_confidential_content(data: bytes) -> bytes | None:
    """Fast 3-stage equivalent of `CONFIDENTIAL_CONTENT_RE` (25x faster on non-.lean/.md blobs)."""
    m = CONFIDENTIAL_DIRECT_RE.search(data)
    if m is not None:
        return m.group(0)
    if b"module" in data:
        m2 = CONFIDENTIAL_MOD_RE.search(data)
        if m2 is not None:
            return m2.group(0)
    if _has_gate_inst_candidate(data):
        m3 = LEAN_MD_GATE_INST_RE.search(data)
        if m3 is not None:
            return m3.group(0)
    return None


def _scan_decoded_payload(
    enc_label: str,
    dec: bytes,
    sha: str,
    contexts: list[tuple[str, str]],
) -> list[str]:
    errs: list[str] = []
    if not dec:
        return errs
    dec_arch = _detect_archive_magic(dec)
    if dec_arch is not None:
        for scope, rel in contexts:
            errs.append(
                f"{scope}: `{rel}` (blob `{sha[:12]}`) {enc_label}-decodes to forbidden "
                f"compressed/archive payload ({dec_arch})"
            )
    dec_targets = CONFIDENTIAL_DIGESTS.get(len(dec))
    if dec_targets:
        dec_sha = hashlib.sha256(dec).hexdigest()
        dec_match = dec_targets.get(dec_sha)
        if dec_match is not None:
            for scope, rel in contexts:
                errs.append(
                    f"{scope}: `{rel}` (blob `{sha[:12]}`) {enc_label}-decodes to pinned "
                    f"confidential BIO artifact `{dec_match}` (sha256={dec_sha})"
                )
    m_dec = _match_confidential_content(dec)
    if m_dec is not None:
        tok = m_dec.decode("ascii", errors="replace")
        for scope, rel in contexts:
            errs.append(
                f"{scope}: `{rel}` (blob `{sha[:12]}`) {enc_label}-decodes to confidential BIO "
                f"netlist/cell marker `{tok}`"
            )
    return errs


def _scan_blob_data(
    sha: str,
    size: int,
    data: bytes,
    contexts: list[tuple[str, str]],
) -> list[str]:
    """Scan one loaded blob fail-closed across ALL contexts (`.lean`/`.md`, non-`.lean`,
    guard scripts, and pathless tag blobs)."""
    errs: list[str] = []
    if size == 0:
        return errs

    arch_kind = _detect_archive_magic(data)
    digest_hex: str | None = None
    need_sha = (
        (size in CONFIDENTIAL_DIGESTS)
        or (arch_kind is not None)
        or any(rel in PINNED_PUBLIC_WRAPPER_SHA256 for _sc, rel in contexts)
    )
    if need_sha:
        digest_hex = hashlib.sha256(data).hexdigest()

    # 1. Exact confidential SHA-256 pin check (all contexts, never exempted).
    targets = CONFIDENTIAL_DIGESTS.get(size)
    if targets and digest_hex is not None:
        matched_name = targets.get(digest_hex)
        if matched_name is not None:
            for scope, rel in contexts:
                errs.append(
                    f"{scope}: blob `{sha[:12]}` at `{rel}` matches pinned confidential BIO "
                    f"artifact `{matched_name}` ({size} B, sha256={digest_hex}); NEVER commit "
                    "confidential netlist or companion bytes under any filename"
                )

    # 2. Repo-wide fail-closed archive-magic ban (offset-0 AND embedded/offset-padded;
    #    never exempt `.lean`/`.md` and do not early-return if a context is allowlisted).
    active_contexts = contexts
    if arch_kind is not None:
        kept: list[tuple[str, str]] = []
        for scope, rel in contexts:
            pinned_arch = PINNED_PUBLIC_ARCHIVE_SHA256.get(rel)
            if pinned_arch is not None and digest_hex == pinned_arch:
                kept.append((scope, rel))
            else:
                errs.append(
                    f"{scope}: `{rel}` (blob `{sha[:12]}`) contains forbidden compressed/archive "
                    f"payload ({arch_kind}, {size} B); non-allowlisted archives are forbidden repo-wide"
                )
        active_contexts = kept
        if not active_contexts:
            return errs

    # 3. Encoded-payload inspection (wrapped/fenced/URL-safe/unpadded/nested base64, hex, UTF-16).
    non_guard_contexts = [(sc, r) for sc, r in active_contexts if r not in GUARD_TEXT_REGEX_ALLOWLIST]
    if non_guard_contexts:
        for enc_lbl, dec in _extract_encoded_payloads(data):
            errs.extend(_scan_decoded_payload(enc_lbl, dec, sha, non_guard_contexts))

    # Partition contexts into guard self-scripts, `.md`, `.lean`, and general non-`.lean`/non-`.md`.
    guard_contexts: list[tuple[str, str]] = []
    md_contexts: list[tuple[str, str]] = []
    lean_contexts: list[tuple[str, str]] = []
    other_contexts: list[tuple[str, str]] = []
    for scope, rel in active_contexts:
        if rel == PLACEHOLDER_REL:
            continue
        if rel in GUARD_SELF_SCRIPTS:
            guard_contexts.append((scope, rel))
            continue
        pinned_pub = PINNED_PUBLIC_WRAPPER_SHA256.get(rel)
        if pinned_pub is not None and digest_hex == pinned_pub:
            continue
        low = rel.lower()
        if low.endswith(".md"):
            md_contexts.append((scope, rel))
        elif low.endswith(".lean"):
            lean_contexts.append((scope, rel))
        else:
            other_contexts.append((scope, rel))

    # 3b. Guard self-scripts: cap size & block bulk gate dumps so allowlist cannot hide companions.
    if guard_contexts:
        if size > GUARD_SCRIPT_MAX_BYTES:
            for scope, rel in guard_contexts:
                errs.append(
                    f"{scope}: `{rel}` is {size} B (> {GUARD_SCRIPT_MAX_BYTES} B guard-script cap)"
                )
        if _has_gate_inst_candidate(data):
            g_hits = LEAN_MD_GATE_INST_RE.findall(data)
            if len(g_hits) >= GUARD_MAX_GATE_INSTS:
                for scope, rel in guard_contexts:
                    errs.append(
                        f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {len(g_hits)} gate-level "
                        f"stdcell instantiations (>= {GUARD_MAX_GATE_INSTS} guard-script cap)"
                    )

    # 4. Full plaintext confidential BIO netlist/cell marker scan for non-`.lean`/non-`.md` blobs.
    if other_contexts:
        m_txt = _match_confidential_content(data)
        if m_txt is not None:
            tok = m_txt.decode("ascii", errors="replace")
            for scope, rel in other_contexts:
                errs.append(
                    f"{scope}: `{rel}` (blob `{sha[:12]}`) matches confidential BIO netlist/cell "
                    f"marker `{tok}`"
                )

    # 5. Unanchored Verilog module-body & gate-dump scan for `.md` and `.lean` blobs (R95+R96).
    if md_contexts or lean_contexts:
        mod_reason: str | None = None
        if b"endmodule" in data and b"module" in data:
            m_hdr = LEAN_MD_MODULE_HDR_RE.search(data)
            if m_hdr is not None:
                tok = m_hdr.group(0).strip().decode("ascii", errors="replace")
                mod_reason = f"contains Verilog module dump (`{tok}` .. `endmodule`)"
            elif b"Generated by Yosys" in data:
                mod_reason = "contains Yosys-generated Verilog dump (`Generated by Yosys` .. `endmodule`)"
        gate_count = 0
        if mod_reason is None and _has_gate_inst_candidate(data):
            gate_count = len(LEAN_MD_GATE_INST_RE.findall(data))

        for scope, rel in md_contexts:
            if mod_reason is not None:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) {mod_reason}")
            elif gate_count >= MD_MAX_GATE_INSTS:
                errs.append(
                    f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {gate_count} gate-level "
                    f"stdcell instantiation(s) in Markdown (>= {MD_MAX_GATE_INSTS} threshold)"
                )
        for scope, rel in lean_contexts:
            if mod_reason is not None:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) {mod_reason}")
            elif gate_count >= LEAN_MAX_GATE_INSTS:
                errs.append(
                    f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {gate_count} gate-level "
                    f"stdcell instantiations in Lean (>= {LEAN_MAX_GATE_INSTS} threshold)"
                )

    return errs


def _blob_cache_key(sha: str, contexts: list[tuple[str, str]]) -> str | None:
    """Content-addressed cache key for clean immutable blobs (never caches special allowlisted
    paths, confidential sizes, or extra-digest test runs; separates md/lean/other modes)."""
    if extra_digest_args:
        return None
    modes: set[str] = set()
    for _scope, rel in contexts:
        if rel in GUARD_TEXT_REGEX_ALLOWLIST or rel in PINNED_PUBLIC_WRAPPER_SHA256:
            return None
        if rel in PINNED_PUBLIC_ARCHIVE_SHA256:
            return None
        low = rel.lower()
        if low.endswith(".md"):
            modes.add("md")
        elif low.endswith(".lean"):
            modes.add("lean")
        else:
            modes.add("other")
    if not modes:
        return None
    return "+".join(sorted(modes)) + ":" + sha


def _load_clean_blob_cache(script_key: str) -> tuple[Path | None, set[str]]:
    if os.environ.get("LEANQBE_NO_SCAN_CACHE") == "1" or extra_digest_args:
        return None, set()
    cache_home = Path(os.environ.get("XDG_CACHE_HOME") or (Path.home() / ".cache"))
    cache_dir = cache_home / "lean-qbe"
    cache_path = cache_dir / "bio_guard_scan_v2.json"
    if cache_home.is_symlink() or cache_dir.is_symlink() or cache_path.is_symlink():
        return None, set()
    if not cache_path.is_file():
        return cache_path, set()
    try:
        st = os.lstat(cache_path)
        if not stat.S_ISREG(st.st_mode) or st.st_uid != os.getuid() or (st.st_mode & 0o022) != 0:
            return None, set()
        loaded = json.loads(cache_path.read_text(encoding="utf-8"))
        if isinstance(loaded, dict) and loaded.get("script_key") == script_key:
            items = loaded.get("clean_blobs", [])
            if isinstance(items, list):
                return cache_path, {x for x in items if isinstance(x, str)}
    except (OSError, json.JSONDecodeError):
        pass
    return cache_path, set()


def _save_clean_blob_cache(cache_path: Path | None, script_key: str, clean: set[str]) -> None:
    if cache_path is None or cache_path.is_symlink() or cache_path.parent.is_symlink():
        return
    try:
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        items = sorted(clean)
        if len(items) > 100000:
            items = items[-100000:]
        tmp = cache_path.with_name(f"{cache_path.name}.tmp.{os.getpid()}")
        fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(
                json.dumps({"script_key": script_key, "clean_blobs": items}, separators=(",", ":"))
            )
        os.replace(tmp, cache_path)
    except OSError:
        pass


def _scan_shard_items(
    items: list[tuple[str, str | None, int, list[tuple[str, str]]]],
) -> tuple[list[str], list[str]]:
    """Stream one shard of blobs through `git cat-file --batch` (fail-closed)."""
    if not items:
        return [], []
    shas = [sha for sha, _ckey, _sz, _ctx in items]
    payload = ("\n".join(shas) + "\n").encode("ascii")
    proc = subprocess.Popen(
        ["git", "-C", str(root), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert proc.stdin is not None and proc.stdout is not None and proc.stderr is not None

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
    newly_clean: list[str] = []
    for sha, ckey, expected_sz, contexts in items:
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
        if expected_sz >= 0 and blob_sz != expected_sz:
            errs.append(
                f"git cat-file --batch size mismatch for blob `{sha}` "
                f"(got {blob_sz} B, expected {expected_sz} B)"
            )
            continue
        blob_errs = _scan_blob_data(sha, blob_sz, data, contexts)
        if blob_errs:
            errs.extend(blob_errs)
        elif ckey is not None:
            newly_clean.append(ckey)

    wt.join(timeout=10)
    stderr_b = proc.stderr.read()
    rc = proc.wait()
    if write_err:
        errs.append(f"git cat-file --batch stdin error: {write_err[0]}")
    if rc != 0:
        msg = stderr_b.decode("utf-8", errors="replace").strip()
        errs.append(f"git cat-file --batch failed (rc={rc}): {msg}")
    return errs, newly_clean


def batch_scan_queued_blobs(
    scan_queue: dict[str, tuple[int, list[tuple[str, str]]]],
) -> tuple[list[str], int]:
    """Stream all uncached queued blobs via `git cat-file --batch` (fail-closed, 4-way forked
    workers for >= 2,000-blob cold sweeps so cold scans finish well within preflight timeouts).
    Clean immutable blob verdicts may be cached under `$XDG_CACHE_HOME/lean-qbe/bio_guard_scan_v2.json`
    (disabled by `LEANQBE_NO_SCAN_CACHE=1`)."""
    if not scan_queue:
        return [], 0
    if script_self.is_file() and (root / "scripts" / "check_bio_netlist_placeholder.sh").is_file():
        script_key = hashlib.sha256(script_self.read_bytes()).hexdigest()
    else:
        script_key = ""
    cache_path, clean_cache = _load_clean_blob_cache(script_key) if script_key else (None, set())

    to_scan: list[tuple[str, str | None, int, list[tuple[str, str]]]] = []
    for sha, (sz, contexts) in scan_queue.items():
        if sz in CONFIDENTIAL_DIGESTS:
            to_scan.append((sha, None, sz, contexts))
            continue
        ckey = _blob_cache_key(sha, contexts)
        if ckey is not None and ckey in clean_cache:
            continue
        to_scan.append((sha, ckey, sz, contexts))

    if not to_scan:
        return [], 0

    errs: list[str] = []
    newly_clean: list[str] = []
    if len(to_scan) >= 2000 and hasattr(os, "fork"):
        n_workers = min(4, os.cpu_count() or 1)
        if n_workers > 1:
            # Slice into contiguous chunks to preserve git packfile delta-chain locality.
            chunk_sz = (len(to_scan) + n_workers - 1) // n_workers
            shards = [to_scan[k : k + chunk_sz] for k in range(0, len(to_scan), chunk_sz)]
            ctx = multiprocessing.get_context("fork")
            with ctx.Pool(processes=len(shards)) as pool:
                for s_errs, s_clean in pool.map(_scan_shard_items, shards):
                    errs.extend(s_errs)
                    newly_clean.extend(s_clean)
        else:
            errs, newly_clean = _scan_shard_items(to_scan)
    else:
        errs, newly_clean = _scan_shard_items(to_scan)

    if not errs and newly_clean and cache_path is not None and script_key:
        clean_cache.update(newly_clean)
        _save_clean_blob_cache(cache_path, script_key, clean_cache)
    return errs, len(to_scan)


errors: list[str] = []
obj_info: dict[str, tuple[str, int]] = {}
blob_cache: dict[str, bytes] = {}
# sha -> (size, [(scope, rel), ...])
scan_queue: dict[str, tuple[int, list[tuple[str, str]]]] = {}


def queue_blob_scan(scope: str, rel: str, sha: str, size: int) -> None:
    entry = scan_queue.get(sha)
    if entry is None:
        scan_queue[sha] = (size, [(scope, rel)])
    else:
        entry[1].append((scope, rel))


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

# 2. Validate ALL HEAD entries (paths, Bio modes, Bio 1 MiB cap, digests, archives, content).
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

# 3. Validate ALL index entries (paths, Bio modes, Bio 1 MiB cap, digests, archives, content).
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

# 4. Scan commit/object history (<base>..HEAD or --all-refs) for leaks (`P1-2`/`P1-4`/`P1-7`/`P1-11`).
hist_args, hist_desc, range_errs = resolve_history_range()
errors.extend(range_errs)
hist_blobs_checked = 0
if hist_args is not None:
    scope_h = f"history({hist_desc})"

    # 4a. Object-graph scan (`git rev-list --objects <range>`), INCLUDING pathless SHAs
    #     so `git tag leak <blob-sha>` is never skipped under `--all-refs` (`P1-11`).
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
            sha = sha_b.decode("ascii", errors="replace")
            if not sha:
                continue
            rel = (
                path_b.decode("utf-8", errors="surrogateescape")
                if (sep and path_b)
                else PATHLESS_BLOB_LABEL
            )
            hist_objs.append((sha, rel))
        errors.extend(batch_object_info([sha for sha, _ in hist_objs], obj_info))
        for sha, rel in hist_objs:
            info = obj_info.get(sha)
            if info is None:
                errors.append(f"{scope_h}: fail-closed missing object info for `{sha}` (`{rel}`)")
                continue
            otype, sz = info
            if otype == "tag":
                tag_res = run_git("cat-file", "tag", sha)
                if tag_res.returncode != 0:
                    errors.append(f"{scope_h}: fail-closed failed to read tag `{sha}` (`{rel}`)")
                else:
                    errors.extend(
                        _scan_blob_data(
                            sha,
                            len(tag_res.stdout),
                            tag_res.stdout,
                            [(scope_h, f"<annotated-tag:{rel}>")],
                        )
                    )
                continue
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

# 5. Execute all queued SHA-256 pin, archive-magic, encoded-payload & content-marker scans.
scan_errs, scanned_live = batch_scan_queued_blobs(scan_queue)
errors.extend(scan_errs)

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
    f"scanned={scanned_live}/{len(scan_queue)} blobs, 0 forbidden companions/digests)"
)
PY
