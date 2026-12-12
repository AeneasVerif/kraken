#!/usr/bin/env bash
# Fast fail-closed confidentiality guard for the Baochip-1x BIO netlist placeholder.
#
# Enforces (fail-closed across HEAD, index, commit/tag/tree history, and --all-refs):
#   1. Both HEAD and index (stage 0) — plus any historical commit touching it — hold the
#      exact canonical placeholder at
#      LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v
#      (git mode 100644, exact size 293 bytes, SHA-256 855a0010...faf54ad).
#   2. History range (`P0-3`): even when `--base <ref>` is passed (e.g. `HEAD~1` or `HEAD`),
#      unions `<base>..HEAD` with the branch base (`andreser/experimental/lqbewip`,
#      `origin/andreser/experimental/lqbewip`, `@{upstream}`) and never narrows a 2-commit
#      leak-then-revert away; also checks `refs/notes/*` & `refs/stash` if present, and
#      under `--all-refs` checks `tag -> blob`, `tag -> tree` modes, and annotated tags.
#   3. Scans commit objects (`otype == "commit"`, `P0-8`) and annotated tag objects
#      (`otype == "tag"`) for confidential SHA-256 digests, archives, encoded payloads,
#      Verilog module/gate dumps, and > 64 KiB commit messages.
#   4. Allowlist-only under Bio/Netlist/ (only exact PLACEHOLDER_REL + non-hidden .lean/.md);
#      expanded Verilog/EDA/archive extensions banned under Bio/ and tier1/Bao1xBioNetlist/;
#      case-insensitive 5-stem ban (incl. hidden dotfiles) repo-wide; 120000 symlink, 160000
#      gitlink, and > 1 MiB cap under Bio paths (case-insensitive) in HEAD, index, history,
#      and `tag -> tree` objects (`P1-15`).
#   5. Fail-closed repo-wide archive/compression ban (offset-0 AND embedded/offset-padded):
#      xz, gzip, zstd, bzip2, zip, 7z, lz4, rar, ar, cpio, lzip, lzop, cab, squashfs, xar,
#      tar (POSIX/GNU ustar & v7), all RFC 1950 zlib (`wbits=8..15` across full blob, past
#      decoys), raw deflate, LZMA-alone, and strict PNG chunk/CRC/IEND/IDAT/zTXt validation
#      (`P0-4`, `P0-5`). Never exempts `.lean`/`.md` or guard self-scripts.
#   6. Encoded-payload recursive decoding (`P0-6`): base64 (pure, indented, fenced, commented,
#      blockquoted, PEM, single/double-quoted, JSON arrays, data URIs, URL-safe, unpadded,
#      short `-w 12`, per-line retry, `=` flush, nested up to depth 8 fail-closed), hex (dense,
#      space-separated, 64-char chunked, `\xHH`, `0xHH` byte arrays), base32/base85, UTF-16,
#      UTF-32 (beyond offset 64, resilient to surrogates), and cross-encoding chains.
#   7. Verilog netlist/stdcell scanning (`P0-7`): unanchored module headers (without requiring
#      `endmodule`, supporting `//` & multiline `/* */` comments and `\escaped` identifiers) and
#      unanchored gate instantiations (arbitrary whitespace, drive-strength/infix suffixes,
#      IEEE 1364 `\u_reg[0]` escaped instance names, positional ports; `>= 1` in `.md`,
#      `>= 40` in `.lean`). Guard self-scripts are strictly bounded & scanned (`P1-16`).
#   8. TOCTOU-free `O_NOFOLLOW`+`fstat` cache with `0o700` dir / `0o600` `O_EXCL` atomic write
#      (`P1-13`), deadlock-free pipe teardown, and `ProcessPoolExecutor` SIGKILL detection (`P1-14`).
#   9. Prints a non-fatal warning on stderr if the working-tree copy of PLACEHOLDER_REL differs
#      from the index (or is a symlink / missing).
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
      sed -n '2,43p' "${BASH_SOURCE[0]}"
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
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import lzma
import multiprocessing
import os
import posixpath
import re
import secrets
import stat
import struct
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
COMMIT_MSG_MAX_BYTES = 64 * 1024     # 64 KiB cap on commit object size (`P0-8`)
GUARD_SCRIPT_MAX_BYTES = 96 * 1024   # < 100 KiB cap on guard self-scripts (`P1-16`)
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

GUARD_CHECK_SCRIPT = "scripts/check_bio_netlist_placeholder.sh"
GUARD_TEST_SCRIPT = "scripts/test_check_bio_netlist_placeholder.py"
GUARD_SELF_SCRIPTS = frozenset({GUARD_CHECK_SCRIPT, GUARD_TEST_SCRIPT})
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

# Explicit SHA-256 allowlist for legitimate tracked archives (0 exist across all 61k+ blobs).
PINNED_PUBLIC_ARCHIVE_SHA256: dict[str, str] = {}

# Verilog whitespace/comment separator supporting `//...\n` and multiline `/*...*/` (`P0-7`).
_VERILOG_WS_CMT = rb"(?:\s+|//[^\r\n]*(?:\r?\n|$)|/\*(?:[^*]|\*(?!/))*\*/)"
_MOD_SEP = _VERILOG_WS_CMT + rb"+\\?"
_MOD_PUNCT = _VERILOG_WS_CMT + rb"*(?:\(|#\s*\(|;)"
# IEEE 1364 §3.7.1 escaped identifier (`\u_reg[0]`, `\u_core.g0`) OR regular identifier (`P0-7`).
_VERILOG_IDENT = rb"(?:\\[\x21-\x7e]+|[A-Za-z_][A-Za-z0-9_$]*)"

_BIO_AND_STDCELL_MOD_NAMES = (
    rb"(?:bio_bdma[A-Za-z0-9_]*|MB[24]SRLSDF[A-Za-z0-9_]*|CKLNQD[A-Za-z0-9_]*"
    rb"|CM7AAB_DW_640[A-Za-z0-9_]*|SNPS_CLOCK_GATE_HIGH_[A-Za-z0-9_]*"
    rb"|picorv32_0_[A-Za-z0-9_]*|picorv32_regs_bio[0-9]+|picorv32_pcpi_fast_mul[0-9]+"
    rb"|apb_sfr2_[0-9A-Za-z_]+|axil_crossbar_[0-9A-Za-z_]+|axil_cdc_[0-9A-Za-z_]+"
    rb"|axil_register_[0-9A-Za-z_]+|regfifo[0-3]|pio_divider[0-3]|Ram_1rw_s_[0-9A-Za-z_]+"
    rb"|rbspmux_[0-9A-Za-z_]+|scc_ff_[0-9A-Za-z_]+"
    rb"|SDF[A-Z0-9_]*D[0-9]*|DF[A-Z0-9_]*D[0-9]*|LNQ[A-Z0-9_]*D[0-9]*"
    rb"|AN[234][A-Z0-9_]*D[0-9]*|OR[234][A-Z0-9_]*D[0-9]*|INVD[0-9]*|BUFFD[0-9]*"
    rb"|DCCKB[A-Z0-9_]*D[0-9]*|CKBD[0-9]*|CKND[0-9]*|ND[234][A-Z0-9_]*D[0-9]*|NR[234][A-Z0-9_]*D[0-9]*"
    rb"|AOI[0-9A-Z_]*D[0-9]*|OAI[0-9A-Z_]*D[0-9]*|AO[0-9]{2,}[A-Z0-9_]*D[0-9]*|OA[0-9]{2,}[A-Z0-9_]*D[0-9]*"
    rb"|MUX[24][A-Z0-9_]*D[0-9]*|INR[234][A-Z0-9_]*D[0-9]*|IND[234][A-Z0-9_]*D[0-9]*"
    rb"|XOR[234][A-Z0-9_]*D[0-9]*|XNR[234][A-Z0-9_]*D[0-9]*|FA1D[0-9]*|HA1D[0-9]*"
    rb"|MAOI[0-9A-Z_]*D[0-9]*|MOAI[0-9A-Z_]*D[0-9]*|TIE[HL][0-9]*)"
)
# Expanded gate cell families incl. infix (`AN2XD`) & drive-strength suffixes (`MB4SRLSDFCNQD1`, `P0-7`/`P2-12`).
_GATE_CELL_NAMES = (
    rb"(?:MB[24]SRLSDF[A-Za-z0-9_]*|CKLNQD[A-Za-z0-9_]*|SDF[A-Z0-9_]*D[0-9]*|DF[A-Z0-9_]*D[0-9]*"
    rb"|LNQ[A-Z0-9_]*D[0-9]*|AOI[0-9A-Z_]+D[0-9]*|OAI[0-9A-Z_]+D[0-9]*"
    rb"|AO[0-9]{2,}[A-Z0-9_]*D[0-9]*|OA[0-9]{2,}[A-Z0-9_]*D[0-9]*"
    rb"|MAOI[0-9A-Z_]+D[0-9]*|MOAI[0-9A-Z_]+D[0-9]*|INR[234][A-Z0-9_]*D[0-9]*|IND[234][A-Z0-9_]*D[0-9]*"
    rb"|MUX[24][A-Z0-9_]*D[0-9]*|XOR[234][A-Z0-9_]*D[0-9]*|XNR[234][A-Z0-9_]*D[0-9]*"
    rb"|FA1D[0-9]*|HA1D[0-9]*|BUFFD[0-9]*|DCCKB[A-Z0-9_]*D[0-9]*|CKBD[0-9]*|CKND[0-9]*|INVD[0-9]*"
    rb"|AN[234][A-Z0-9_]*D[0-9]*|OR[234][A-Z0-9_]*D[0-9]*|ND[234][A-Z0-9_]*D[0-9]*|NR[234][A-Z0-9_]*D[0-9]*"
    rb"|TIE[HL][0-9]*)"
)

CONFIDENTIAL_DIRECT_RE = re.compile(
    rb"\b(?:bio_bdma_I_rbif[A-Za-z0-9_]*|CM7AAB_DW_640[A-Za-z0-9_]*"
    rb"|SNPS_CLOCK_GATE_HIGH_[A-Za-z0-9_]*|MB[24]SRLSDF[A-Za-z0-9_]*|CKLNQD[A-Za-z0-9_]*)\b"
    rb"|/\*\s*Generated by Yosys\b"
)
CONFIDENTIAL_MOD_RE = re.compile(
    rb"\bmodule" + _MOD_SEP + _BIO_AND_STDCELL_MOD_NAMES + rb"\b"
)
# Unanchored module header for `.lean`/`.md` & commits (NO `endmodule` prerequisite — `P0-7`).
LEAN_MD_MODULE_HDR_RE = re.compile(
    rb"\bmodule" + _MOD_SEP + _BIO_AND_STDCELL_MOD_NAMES + rb"\b" + _MOD_PUNCT
)
# Unanchored gate-level cell instantiation supporting arbitrary whitespace, drive-strength suffixes,
# IEEE 1364 `\u_reg[0]` escaped instance names, and positional/named ports (`P0-7`).
LEAN_MD_GATE_INST_RE = re.compile(
    rb"\b" + _GATE_CELL_NAMES + rb"\s+" + _VERILOG_IDENT + rb"\s*\("
)
# Lossless prefilter matching ANY `D[0-9]*` or `TIE[HL][0-9]*` followed by whitespace + ident + `(`
# (fixes 2-space, newline-before-ident, newline-before-`(`, drive-strength, & `\u_reg[0]` — `P0-7`).
LEAN_MD_GATE_D_PRE_RE = re.compile(
    rb"D[0-9]*[ \t\r\n]+" + _VERILOG_IDENT + rb"[ \t\r\n]*\("
)
MD_MAX_GATE_INSTS = 1
LEAN_MAX_GATE_INSTS = 40
GUARD_TEST_MAX_MOD_HDRS = 30
GUARD_TEST_MAX_GATE_INSTS = 40
# Reject any multi-line behavioral Verilog module block (module header followed by >= 4 Verilog
# declaration/statement lines) inside guard self-scripts so none of the 4 confidential companions
# can hide in test fixtures (`P1-16`).
GUARD_BIG_VERILOG_BLOCK_RE = re.compile(
    rb"(?m)^[ \t]*module[ \t]+(?:\\[\x21-\x7e]+|[A-Za-z_][A-Za-z0-9_$]*)[ \t]*\([^\n]*\n"
    rb"(?:[ \t]*(?:input|output|inout|wire|reg|assign|always|initial|parameter|localparam|"
    rb"specify|endspecify|buf|not|and|or|xor|nand|nor|xnor|if|else|begin|end|case|endcase|"
    rb"//|/\*|\)|;|\.|[ \t]*$)[^\n]*\n){4,}"
)

# Base64 / Hex / Base32 / Base85 / UTF-16 / UTF-32 extraction constants (`P0-6`).
_B64_CHARS = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/_-="
_HEX_CHARS = b"0123456789abcdefABCDEF"
_HEX_WS = _HEX_CHARS + b"\r\n\t "
_B32_CHARS = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ234567="
# NOTE: NEVER include `/`, `+`, `-`, `_`, or `=` in _LINE_TRIM (they are valid base64 chars!).
_LINE_TRIM = b" \t\r\"'`,;()[]{}"
MIN_B64_LINE_LEN = 12
MIN_B64_BLOCK_LEN = 40
MIN_HEX_BLOCK_LEN = 48
MAX_ENCODING_DEPTH = 8

_DQ_B64_RE = re.compile(rb'"([A-Za-z0-9+/_-]{24,}={0,2})"')
_SQ_B64_RE = re.compile(rb"'([A-Za-z0-9+/_-]{24,}={0,2})'")
_DATA_URI_B64_RE = re.compile(rb"base64,([A-Za-z0-9+/_-]{24,}={0,2})")
_SPACED_HEX_RE = re.compile(
    rb"(?:^|[\n\r:\[\"'`])[ \t]*((?:[0-9A-Fa-f]{2}[ \t]+){11,}[0-9A-Fa-f]{2})\b"
)
_BSX_HEX_RE = re.compile(rb"(?:\\x[0-9A-Fa-f]{2}){12,}")
_ZEROX_ARR_RE = re.compile(rb"(?:0[xX][0-9A-Fa-f]{1,2}\s*,\s*){15,}0[xX][0-9A-Fa-f]{1,2}")
_A85_BLOCK_RE = re.compile(rb"<~([\x21-\x75\s]{24,})~>")
# Single-pass `\n`-anchored C precheck (3x faster than 3 separate newline scans): matches
# >=40B line OR >=2 consecutive >=28B/20B lines OR >=3 consecutive >=12B lines (`-w 12`),
# allowing arbitrary leading indent/comment/blockquote markers and trailing whitespace.
_ENC_PRE_ANY_RE = re.compile(
    rb"\n[ \t>#/*-]{0,8}(?:"
    rb"[A-Za-z0-9+/_-]{40,}={0,6}[ \t\r]*(?:\n|$)"
    rb"|[A-Za-z0-9+/_-]{28,}={0,6}[ \t\r]*\n[ \t>#/*-]{0,8}[A-Za-z0-9+/_-]{20,}={0,6}[ \t\r]*(?:\n|$)"
    rb"|[A-Za-z0-9+/_-]{12,}={0,6}[ \t\r]*\n[ \t>#/*-]{0,8}[A-Za-z0-9+/_-]{12,}={0,6}[ \t\r]*\n[ \t>#/*-]{0,8}[A-Za-z0-9+/_-]{12,}={0,6}[ \t\r]*(?:\n|$)"
    rb")"
)
_V7_TAR_CHK_RE = re.compile(rb"^[0-7 ]{5,7}[\x00 ]+$")

# Offset-0 archive/compression magic signatures (split literals so this script never embeds
# raw magic sequences in its own source blob).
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
# Unambiguous embedded archive/compression signatures anywhere in a blob (`P0-4`, `P0-5`).
# NOTE: `_ZIP_LFH` is NEVER included here so a 5-byte `XPK\x03\x04` decoy can NEVER mask
# subsequent archive signatures (`P0-4`).
EMBEDDED_UNAMBIG_MAGICS: tuple[tuple[bytes, str], ...] = (
    (b"\xfd" + b"7zXZ\x00", "xz"),
    (b"7z" + b"\xbc\xaf\x27\x1c", "7z"),
    (b"\x28" + b"\xb5\x2f\xfd", "zstd"),
    (b"\x04" + b"\x22\x4d\x18", "lz4"),
    (b"Rar" + b"!\x1a\x07", "rar"),
    (b"\x89LZ" + b"O\x00\r\n\x1a\n", "lzop"),
    (b"!<ar" + b"ch>\n", "ar"),
    (b"ust" + b"ar\x0000", "tar"),
    (b"ust" + b"ar  \x00", "tar"),
    (b"LZ" + b"IP\x01", "lzip"),
    (b"MS" + b"CF\x00\x00\x00\x00", "cab"),
    (b"hs" + b"qs", "squashfs"),
    (b"xa" + b"r!\x00\x1c", "xar"),
)
_EMB_ARCHIVE_UNAMBIG_RE = re.compile(
    b"|".join(re.escape(m) for m, _k in EMBEDDED_UNAMBIG_MAGICS)
    + rb"|\x1f" + rb"\x8b\x08"
    + rb"|BZh[1-9]1AY" + rb"&SY"
)
_EMB_CPIO_RE = re.compile(rb"070" + rb"70[12][0-9A-Fa-f]{104}|070" + rb"707[0-7]{70}")
_TAR_USTAR0 = b"ust" + b"ar\x00"
_TAR_USTARSP = b"ust" + b"ar "
_ZIP_LFH = b"PK" + b"\x03\x04"
_ZIP_EOCD = b"PK" + b"\x05\x06"
_GZIP_DEFLATE = b"\x1f" + b"\x8b\x08"
_PNG_MAGIC = b"\x89P" + b"NG\r\n\x1a\n"

# All valid RFC 1950 zlib `(cmf, flg)` headers (`wbits = 8..15`, `FDICT = 0`, `P0-5`).
_ZLIB_VALID_HDRS = [
    bytes([cmf, flg])
    for cmf in (0x08, 0x18, 0x28, 0x38, 0x48, 0x58, 0x68, 0x78)
    for flg in range(256)
    if (flg & 0x20) == 0 and (cmf * 256 + flg) % 31 == 0
]
_ZLIB_HDR_RE = re.compile(b"|".join(re.escape(p) for p in _ZLIB_VALID_HDRS))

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
    if rel in (PLACEHOLDER_REL, PATHLESS_BLOB_LABEL) or rel.startswith(("<annotated-tag:", "<commit:")):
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


def collect_tree_entries(tree_spec: str) -> tuple[list[tuple[str, str, str, int | None, str]], list[str]]:
    """Return `(mode, objtype, sha, size_or_none, rel_path)` for ALL entries in `tree_spec`
    (including blobs, symlinks `120000`, and gitlinks `160000`)."""
    res = run_git("-c", "core.quotepath=false", "ls-tree", "-r", "-l", "-z", tree_spec)
    if res.returncode != 0:
        msg = res.stderr.decode("utf-8", errors="replace").strip()
        return [], [f"git ls-tree {tree_spec} failed: {msg}"]
    entries: list[tuple[str, str, str, int | None, str]] = []
    for raw in res.stdout.split(b"\0"):
        if not raw:
            continue
        meta, sep, path_b = raw.partition(b"\t")
        if not sep:
            return [], [f"git ls-tree {tree_spec} malformed entry: {raw!r}"]
        parts = meta.decode("ascii", errors="replace").split()
        if len(parts) < 4:
            return [], [f"git ls-tree {tree_spec} malformed metadata: {meta!r}"]
        mode, objtype, sha, sz_tok = parts[0], parts[1], parts[2], parts[3]
        size: int | None
        if objtype == "blob":
            if not sz_tok.isdigit():
                return [], [f"git ls-tree {tree_spec} non-numeric blob size `{sz_tok}` for `{path_b!r}`"]
            size = int(sz_tok)
        else:
            size = None
        rel = path_b.decode("utf-8", errors="surrogateescape")
        entries.append((mode, objtype, sha, size, rel))
    return entries, []


def _discover_branch_base(head_sha: str) -> tuple[str | None, str | None]:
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
                    return cand_sha, cand
    return None, None


def _wider_base(sha_a: str, lbl_a: str, sha_b: str, lbl_b: str) -> tuple[str, str]:
    """Return a commit whose `..HEAD` range covers `(sha_a..HEAD) ∪ (sha_b..HEAD)` (`P0-3`)."""
    if sha_a == sha_b:
        return sha_a, lbl_a
    if run_git("merge-base", "--is-ancestor", sha_a, sha_b).returncode == 0:
        return sha_a, lbl_a
    if run_git("merge-base", "--is-ancestor", sha_b, sha_a).returncode == 0:
        return sha_b, lbl_b
    mb = run_git("merge-base", sha_a, sha_b)
    if mb.returncode == 0:
        mb_sha = mb.stdout.decode("ascii", errors="replace").strip()
        if mb_sha:
            return mb_sha, f"merge-base({lbl_a},{lbl_b})"
    return sha_b, lbl_b


def resolve_history_range() -> tuple[list[str] | None, str, list[str]]:
    """Return `(rev_args_or_none, description, errors)` for history scanning (`P0-3`/`P1-2`/`P1-4`)."""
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

    disc_sha, disc_lbl = _discover_branch_base(head_sha)

    if explicit_base:
        base_res = run_git("rev-parse", "--verify", f"{explicit_base}^{{commit}}")
        if base_res.returncode != 0:
            return None, f"bad-base({explicit_base})", [
                f"--base ref `{explicit_base}` does not resolve to a valid commit"
            ]
        base_sha = base_res.stdout.decode("ascii", errors="replace").strip()
        # `P0-3`: never let `--base HEAD~1` or `--base HEAD` narrow away an older branch base!
        cnt_res = run_git("rev-list", "--count", f"{base_sha}..HEAD")
        exp_cnt = int(cnt_res.stdout.strip()) if (cnt_res.returncode == 0 and cnt_res.stdout.strip().isdigit()) else 0
        if disc_sha is not None and disc_lbl is not None:
            # Union explicit `--base` with local branch base (and when explicit `--base` covers
            # <= 1 commit like HEAD/HEAD~1, also union with origin/upstream!).
            if disc_lbl == "andreser/experimental/lqbewip" or exp_cnt <= 1:
                chosen_sha, chosen_lbl = _wider_base(base_sha, explicit_base, disc_sha, disc_lbl)
                return [f"{chosen_sha}..HEAD"], f"{chosen_lbl}..HEAD", []
        if exp_cnt <= 1:
            # Explicit `--base HEAD` or `--base HEAD~1` with no older branch ref: fall back to
            # `HEAD~20..HEAD` (or full `HEAD` on short/shallow repos) so 2-commit reverts are caught!
            h20 = run_git("rev-parse", "--verify", "HEAD~20^{commit}")
            if h20.returncode == 0:
                return ["HEAD~20..HEAD"], f"HEAD~20..HEAD(widened-from:{explicit_base})", []
            return ["HEAD"], f"HEAD(widened-from:{explicit_base})", []
        return [f"{base_sha}..HEAD"], f"{explicit_base}..HEAD", []

    if disc_sha is not None and disc_lbl is not None:
        return [f"{disc_sha}..HEAD"], f"{disc_lbl}..HEAD", []

    h20 = run_git("rev-parse", "--verify", "HEAD~20^{commit}")
    if h20.returncode == 0:
        return ["HEAD~20..HEAD"], "HEAD~20..HEAD", []

    return ["HEAD"], "HEAD(all reachable)", []


def _is_v7_tar_header(buf: bytes) -> bool:
    if len(buf) < 512:
        return False
    chk = buf[148:156]
    if not _V7_TAR_CHK_RE.match(chk):
        return False
    try:
        stored = int(chk.rstrip(b"\x00 ").strip(), 8)
    except ValueError:
        return False
    if stored == 0:
        return False
    computed = sum(buf[:148]) + 8 * 32 + sum(buf[156:512])
    return computed == stored


def _validate_png_strict(data: bytes) -> tuple[bool, list[bytes], str]:
    """Strictly validate PNG structure (IHDR, per-chunk CRC32, IEND with 0 trailing bytes,
    valid IDAT zlib with 0 unused tail) and extract any tEXt/zTXt/iTXt payloads (`P0-5`)."""
    pos = 8
    seen_ihdr = False
    seen_iend = False
    idat_parts: list[bytes] = []
    text_payloads: list[bytes] = []
    while pos + 12 <= len(data):
        length = struct.unpack(">I", data[pos : pos + 4])[0]
        ctype = data[pos + 4 : pos + 8]
        cend = pos + 8 + length
        if cend + 4 > len(data):
            return False, [], f"truncated PNG chunk `{ctype!r}`"
        cdata = data[pos + 8 : cend]
        crc = struct.unpack(">I", data[cend : cend + 4])[0]
        if (zlib.crc32(ctype + cdata) & 0xFFFFFFFF) != crc:
            return False, [], f"bad PNG CRC32 on chunk `{ctype!r}`"
        pos = cend + 4
        if not seen_ihdr:
            if ctype != b"IHDR" or length != 13:
                return False, [], "PNG first chunk is not valid IHDR"
            seen_ihdr = True
        if ctype == b"IDAT":
            idat_parts.append(cdata)
        elif ctype == b"tEXt":
            text_payloads.append(cdata)
        elif ctype == b"zTXt":
            nul = cdata.find(b"\x00")
            if nul < 0 or nul + 2 > len(cdata):
                return False, [], "malformed PNG zTXt chunk"
            try:
                text_payloads.append(zlib.decompress(cdata[nul + 2 :]))
            except Exception:
                return False, [], "corrupt PNG zTXt zlib stream"
        elif ctype == b"iTXt":
            # Scan both raw iTXt metadata and any compressed payload (compression_flag == 1).
            text_payloads.append(cdata)
            nul = cdata.find(b"\x00")
            if nul >= 0 and nul + 3 <= len(cdata) and cdata[nul + 1] == 1:
                rest = cdata[nul + 3 :]
                n1 = rest.find(b"\x00")
                if n1 >= 0:
                    rest2 = rest[n1 + 1 :]
                    n2 = rest2.find(b"\x00")
                    if n2 >= 0:
                        try:
                            text_payloads.append(zlib.decompress(rest2[n2 + 1 :]))
                        except Exception:
                            return False, [], "corrupt PNG iTXt zlib stream"
        elif ctype == b"IEND":
            seen_iend = True
            if length != 0 or pos != len(data):
                return False, [], f"trailing bytes after PNG IEND ({len(data) - pos} B)"
            break
    if not seen_ihdr or not seen_iend:
        return False, [], "PNG missing IHDR or IEND"
    if idat_parts:
        raw_idat = b"".join(idat_parts)
        try:
            d = zlib.decompressobj()
            _ = d.decompress(raw_idat, 64 * 1024 * 1024)
            if not d.eof or d.unused_data:
                return False, [], "PNG IDAT zlib stream has trailing/incomplete data"
        except Exception as exc:
            return False, [], f"corrupt PNG IDAT zlib stream ({exc})"
    return True, text_payloads, "ok"


def _detect_zlib_anywhere(data: bytes) -> str | None:
    """Detect any valid RFC 1950 zlib stream (`wbits = 8..15`) at ANY offset past decoys (`P0-5`)."""
    if len(data) < 6:
        return None
    # Offset-0 check (even if compressed output looks ASCII).
    if data[0] in (0x08, 0x18, 0x28, 0x38, 0x48, 0x58, 0x68, 0x78) and (data[1] & 0x20) == 0:
        if (data[0] * 256 + data[1]) % 31 == 0:
            try:
                d = zlib.decompressobj()
                out = d.decompress(data, 2 * 1024 * 1024)
                if (d.eof and len(out) >= 4) or (len(out) == 2 * 1024 * 1024):
                    return "zlib"
            except Exception:
                pass
    if data.isascii():
        return None
    # Valid UTF-8 text files (e.g. Lean proofs with `∀`/`→`/`≤`) cannot contain compressed binary
    # zlib streams; checking `decode("utf-8")` in C skips 99.9% of `.lean` files in ~50 ms.
    try:
        data.decode("utf-8")
        return None
    except UnicodeDecodeError:
        pass
    # Embedded zlib at any offset across full blob (requiring Adler-32 EOF verification or
    # >= 2 MiB compressed Huffman stream so random Unicode/Lean bytes never false-positive).
    for m in _ZLIB_HDR_RE.finditer(data):
        pos = m.start()
        if pos == 0 or pos + 6 > len(data):
            continue
        if data[pos : pos + 16].isascii():
            continue
        try:
            d = zlib.decompressobj()
            out = d.decompress(data[pos:], 2 * 1024 * 1024)
            if (d.eof and len(out) >= 8) or (
                len(out) == 2 * 1024 * 1024 and (data[pos + 2] & 0x06) in (2, 4)
            ):
                return "zlib(embedded)"
        except Exception:
            pass
    return None


def _is_valid_lzma_alone_stream(buf: bytes) -> bool:
    """Strictly verify a headerless `lzma.FORMAT_ALONE` stream (valid power-of-2 dict size,
    sane uncompressed length, and clean decompression without false positives on random code)."""
    if len(buf) < 18 or buf[0] >= 225:
        return False
    dict_sz = struct.unpack("<I", buf[1:5])[0]
    if dict_sz < 4096 or dict_sz > (1 << 28) or (dict_sz & (dict_sz - 1)) != 0:
        return False
    uncomp_sz = struct.unpack("<Q", buf[5:13])[0]
    if uncomp_sz != 0xFFFFFFFFFFFFFFFF and not (8 <= uncomp_sz <= 256 * 1024 * 1024):
        return False
    try:
        dec = lzma.LZMADecompressor(format=lzma.FORMAT_ALONE)
        out = dec.decompress(buf, max_length=256 * 1024)
        if dec.eof and len(dec.unused_data) == 0 and len(out) >= 8:
            return True
        if len(out) >= 256 * 1024:
            return True
    except Exception:
        return False
    return False


def _detect_archive_magic(data: bytes) -> tuple[str | None, list[bytes]]:
    """Detect offset-0 AND offset-padded/embedded archive/compression payloads (`P0-4`, `P0-5`).
    Returns `(archive_kind_or_none, extra_extracted_texts_from_valid_png)`."""
    if not data:
        return None, []

    # Valid PNGs legitimately contain an IDAT zlib stream; strictly verify chunk CRCs/IEND/IDAT
    # so forged `\x89PNG\r\n\x1a\n + zlib` fails closed, and return text chunks for content scan.
    is_valid_png = False
    png_texts: list[bytes] = []
    if data.startswith(_PNG_MAGIC):
        ok_png, png_texts, png_reason = _validate_png_strict(data)
        if not ok_png:
            return f"forged-png({png_reason})", []
        is_valid_png = True

    for magic, kind in OFFSET0_ARCHIVE_MAGICS:
        if data.startswith(magic):
            return kind, []
    if len(data) >= 265 and data[257:263] in (_TAR_USTAR0, _TAR_USTARSP):
        return "tar", []
    if _is_v7_tar_header(data):
        return "tar-v7", []

    # Offset-padded legacy v7 tar within first 512 bytes (e.g. `b"\n" + v7_tar`, `P0-5`).
    if len(data) >= 513 and b"\x00" in data[:512]:
        for off in range(1, min(64, len(data) - 511)):
            if _is_v7_tar_header(data[off : off + 512]):
                return "tar-v7(embedded)", []

    # Unambiguous embedded archive signatures (ZIP excluded so `XPK\x03\x04` decoy can NEVER
    # short-circuit detection of any other archive format — `P0-4`).
    for m_emb in _EMB_ARCHIVE_UNAMBIG_RE.finditer(data):
        hit = m_emb.group(0)
        for magic, kind in EMBEDDED_UNAMBIG_MAGICS:
            if hit == magic:
                return f"{kind}(embedded)", []
        if hit == _GZIP_DEFLATE:
            return "gzip(embedded)", []
        return "bzip2(embedded)", []

    # Independent embedded ZIP check (`P0-4`).
    if _ZIP_LFH in data and _ZIP_EOCD in data:
        return "zip(embedded)", []

    # Embedded CPIO with strict NUL-terminated filename check (`P0-5`).
    if b"07070" in data:
        for m_c in _EMB_CPIO_RE.finditer(data):
            hdr = m_c.group(0)
            end = m_c.end()
            nsz = int(hdr[59:65], 8) if hdr.startswith(b"070707") else int(hdr[94:102], 16)
            if 1 <= nsz <= 4096 and end + nsz <= len(data) and data[end + nsz - 1] == 0:
                return "cpio(embedded)", []

    if not is_valid_png:
        # All RFC 1950 zlib streams (`wbits=8..15`) at any offset (`P0-5`).
        z_kind = _detect_zlib_anywhere(data)
        if z_kind is not None:
            return z_kind, []

        # Strict raw deflate (`wbits=-15`): require compressed Huffman block (`BTYPE` 01 or 10)
        # consuming 100% of the blob cleanly (`eof` and `0` unused trailing bytes) with >= 64 B
        # output (or confidential content match) so 30-byte random Lean identifier decodes across
        # 68k+ history objects never false-positive (`P0-5`).
        if len(data) >= 16 and not data[:64].isascii():
            if (data[0] & 0x06) in (2, 4):
                try:
                    d_raw = zlib.decompressobj(-15)
                    o_raw = d_raw.decompress(data, 2 * 1024 * 1024)
                    if (
                        d_raw.eof
                        and not d_raw.unused_data
                        and (len(o_raw) >= 64 or _match_confidential_content(o_raw) is not None)
                    ) or len(o_raw) == 2 * 1024 * 1024:
                        return "raw-deflate", []
                except Exception:
                    pass
            if _is_valid_lzma_alone_stream(data):
                return "lzma-alone", []
            # Offset-padded LZMA-alone (`0x5d` default lc=3,lp=0,pb=2 followed by power-of-2 dict).
            pos_lz = data.find(b"\x5d\x00\x00", 1, min(len(data), 1024))
            if pos_lz > 0 and _is_valid_lzma_alone_stream(data[pos_lz:]):
                return "lzma-alone(embedded)", []

    return None, png_texts


def _decode_b64_chunk(raw: bytes, min_len: int = MIN_B64_BLOCK_LEN) -> bytes | None:
    norm = raw.replace(b"-", b"+").replace(b"_", b"/")
    if len(norm) < min_len:
        return None
    pad = (-len(norm)) % 4
    if pad == 3:
        return None
    try:
        return base64.b64decode(norm + (b"=" * pad), validate=True)
    except Exception:
        return None


def _strip_comment_prefix(ln: bytes) -> bytes:
    """Strip optional leading comment/blockquote prefixes (`#`, `//`, `--`, `>`) without touching
    `/` when it begins a base64 token (e.g. `/Td6WFo...`)."""
    s = ln.lstrip(b" \t")
    while True:
        if s.startswith(b"//"):
            s = s[2:].lstrip(b" \t")
        elif s.startswith(b"--"):
            s = s[2:].lstrip(b" \t")
        elif s.startswith((b"#", b">")):
            s = s[1:].lstrip(b" \t")
        else:
            break
    return s


def _extract_encoded_payloads(data: bytes) -> tuple[list[tuple[str, bytes]], bool]:
    """Extract decoded payloads from UTF-16/UTF-32, base64 (pure, indented, commented, fenced,
    blockquoted, PEM, single/double-quoted, JSON string arrays, data URIs, URL-safe, unpadded,
    short `-w 12`, per-line retry on glued runs, nested up to depth 8), hex (pure, space-separated,
    64-char chunked, `\\xHH`, `0xHH` byte arrays), and base32/ascii85 (`P0-6`).
    Returns `(decoded_list, depth_exceeded)`."""
    out: list[tuple[str, bytes]] = []
    depth_exceeded = False
    if len(data) < 16:
        return out, False

    # 1. UTF-16 / UTF-32 anywhere in blob (past offset 64, resilient to surrogates/newlines, `P0-6`).
    if data.startswith((b"\xff\xfe\x00\x00", b"\x00\x00\xfe\xff")):
        out.append(("utf-32", data.decode("utf-32", errors="ignore").encode("utf-8")))
    elif data.startswith((b"\xff\xfe", b"\xfe\xff")):
        out.append(("utf-16", data.decode("utf-16", errors="ignore").encode("utf-8")))
    elif b"\x00" in data and data.count(b"\x00") >= 16:
        # Check embedded UTF-32/UTF-16 BOMs or NUL-dense ASCII text anywhere in the blob.
        for bom, enc in (
            (b"\xff\xfe\x00\x00", "utf-32"),
            (b"\x00\x00\xfe\xff", "utf-32"),
            (b"\xff\xfe", "utf-16"),
            (b"\xfe\xff", "utf-16"),
        ):
            bpos = data.find(bom)
            if bpos >= 0:
                out.append((enc, data[bpos:].decode(enc, errors="ignore").encode("utf-8")))
        nul_cnt = data.count(b"\x00")
        if nul_cnt * 4 >= len(data) or nul_cnt >= 32:
            # Try UTF-32 if >= 60% NULs, else UTF-16 at both parities (0 and 1).
            if nul_cnt * 5 >= len(data) * 3:
                for off in range(4):
                    if off < len(data):
                        for enc in ("utf-32-le", "utf-32-be"):
                            chunk = data[off : off + ((len(data) - off) // 4) * 4]
                            if chunk:
                                txt = chunk.decode(enc, errors="ignore")
                                if txt:
                                    out.append((enc, txt.encode("utf-8")))
            else:
                for off in (0, 1):
                    if off < len(data):
                        chunk = data[off : off + ((len(data) - off) // 2) * 2]
                        for enc in ("utf-16-le", "utf-16-be"):
                            txt = chunk.decode(enc, errors="ignore")
                            if txt:
                                out.append((enc, txt.encode("utf-8")))

    # 2. `\xHH` escape runs and `0xHH, 0xHH, ...` byte-array literals (Lean/C/Python, `P0-6`).
    if b"\\x" in data and data.count(b"\\x") >= 12:
        for m_x in _BSX_HEX_RE.finditer(data):
            hex_s = m_x.group(0).replace(b"\\x", b"")
            try:
                out.append(("hex-escape", bytes.fromhex(hex_s.decode("ascii"))))
            except ValueError:
                pass
    if b"0x" in data and data.count(b"0x") >= 16:
        for m_arr in _ZEROX_ARR_RE.finditer(data):
            try:
                bs = bytes(int(tok.strip(), 16) for tok in m_arr.group(0).split(b","))
                out.append(("hex-array", bs))
            except ValueError:
                pass

    # 3. Ascii85 `<~...~>` blocks (`P0-6`).
    if b"<~" in data and b"~>" in data:
        for m_a85 in _A85_BLOCK_RE.finditer(data):
            try:
                out.append(("ascii85", base64.a85decode(m_a85.group(1))))
            except Exception:
                pass

    # 4. Space-separated hex pairs anywhere in file (even after `# dump\n` header, `P0-6`).
    if len(data) >= 35 and b" " in data:
        for m_sh in _SPACED_HEX_RE.finditer(data):
            compact = b"".join(m_sh.group(1).split())
            if len(compact) % 2 == 0:
                try:
                    out.append(("spaced-hex", bytes.fromhex(compact.decode("ascii"))))
                except ValueError:
                    pass

    if len(data) < MIN_B64_BLOCK_LEN:
        return out, False

    # 5. Fast candidate gate for line/quoted/URI base64 & hex runs (`P0-6`: covers 1/2/4-space
    #    indent, tabs, trailing spaces, `>`, `#  `, `'...'`, `"..."`, `base64,`, and `-w 12`).
    head_probe = b"\n" + data[:512]
    has_dq = b'"' in data and _DQ_B64_RE.search(data) is not None
    has_sq = b"'" in data and _SQ_B64_RE.search(data) is not None
    has_uri = b"base64," in data and _DATA_URI_B64_RE.search(data) is not None
    has_line_cand = (
        (not data[:64].translate(None, _HEX_WS))
        or (_ENC_PRE_ANY_RE.search(head_probe) is not None)
        or (_ENC_PRE_ANY_RE.search(data) is not None)
    )
    if not (has_dq or has_sq or has_uri or has_line_cand):
        return out, False

    # Collect base64 runs as list-of-lines (enabling per-line & suffix retry on glued runs, `P0-6`).
    b64_line_groups: list[list[bytes]] = []
    hex_runs: list[bytes] = []
    b32_runs: list[bytes] = []

    if has_uri:
        for m_u in _DATA_URI_B64_RE.finditer(data):
            b64_line_groups.append([m_u.group(1)])

    # Quoted strings (`"..."` and `'...'`), PLUS joining consecutive quoted chunks (JSON arrays!).
    for has_q, qre in ((has_dq, _DQ_B64_RE), (has_sq, _SQ_B64_RE)):
        if not has_q:
            continue
        q_matches = list(qre.finditer(data))
        cur_q: list[bytes] = []
        last_end = -1
        for mq in q_matches:
            qpart = mq.group(1)
            if last_end >= 0 and (mq.start() - last_end) <= 8 and data[last_end : mq.start()].strip(b" \t\r\n,+") == b"":
                cur_q.append(qpart)
            else:
                if cur_q:
                    b64_line_groups.append(cur_q)
                cur_q = [qpart]
            last_end = mq.end()
            if len(qpart) >= MIN_HEX_BLOCK_LEN and len(qpart) % 2 == 0 and not qpart.translate(None, _HEX_CHARS):
                hex_runs.append(qpart)
        if cur_q:
            b64_line_groups.append(cur_q)

    if has_line_cand:
        cur_b64: list[bytes] = []
        cur_hex: list[bytes] = []
        cur_b32: list[bytes] = []
        blank_hex_gap = 0

        def _flush_b64() -> None:
            if cur_b64:
                tot = sum(len(x) for x in cur_b64)
                if tot >= MIN_B64_BLOCK_LEN:
                    b64_line_groups.append(list(cur_b64))
                cur_b64.clear()

        def _flush_hex() -> None:
            if cur_hex:
                joined = b"".join(cur_hex)
                if len(joined) >= MIN_HEX_BLOCK_LEN and len(joined) % 2 == 0:
                    hex_runs.append(joined)
                cur_hex.clear()

        def _flush_b32() -> None:
            if cur_b32:
                joined = b"".join(cur_b32)
                if len(joined) >= 64:
                    b32_runs.append(joined)
                cur_b32.clear()

        for ln in data.splitlines():
            s_raw = ln.strip()
            if not s_raw:
                _flush_b64()
                _flush_b32()
                # Allow 1 blank line between consecutive 64-hex-char chunks (`P0-6`).
                if cur_hex and blank_hex_gap == 0:
                    blank_hex_gap = 1
                else:
                    _flush_hex()
                    blank_hex_gap = 0
                continue

            cand = _strip_comment_prefix(s_raw)
            if cand.startswith((b"-----", b"```")):
                _flush_b64()
                _flush_hex()
                _flush_b32()
                blank_hex_gap = 0
                continue

            sc = cand.strip(_LINE_TRIM)
            if not sc or b" " in sc:
                _flush_b64()
                _flush_hex()
                _flush_b32()
                blank_hex_gap = 0
                continue

            if not sc.translate(None, _B64_CHARS):
                if len(sc) >= MIN_B64_LINE_LEN or cur_b64:
                    cur_b64.append(sc)
                    # Flush immediately on `=` padding so adjacent padded lines never glue (`P0-6`).
                    if sc.endswith(b"="):
                        _flush_b64()
                if len(sc) >= MIN_B64_LINE_LEN and not sc.translate(None, _HEX_CHARS):
                    cur_hex.append(sc)
                    blank_hex_gap = 0
                else:
                    _flush_hex()
                    blank_hex_gap = 0
                if len(sc) >= MIN_B64_LINE_LEN and not sc.translate(None, _B32_CHARS):
                    cur_b32.append(sc)
                    if sc.endswith(b"="):
                        _flush_b32()
                else:
                    _flush_b32()
            else:
                _flush_b64()
                _flush_hex()
                _flush_b32()
                blank_hex_gap = 0

        _flush_b64()
        _flush_hex()
        _flush_b32()

    # Decode base64 runs (with per-line & suffix retry on glued runs + depth-8 nesting, `P0-6`).
    seen_runs: set[bytes] = set()
    for group in b64_line_groups:
        candidates: list[bytes] = [b"".join(group)]
        if len(group) >= 2:
            # Retry suffix without first line (defeats `DataSectionStart1\n<b64>` gluing, `P0-6`).
            candidates.append(b"".join(group[1:]))
            for ln_part in group:
                if len(ln_part) >= MIN_B64_BLOCK_LEN:
                    candidates.append(ln_part)
        for run in candidates:
            if len(run) < MIN_B64_BLOCK_LEN or run in seen_runs:
                continue
            if run.islower() or run.isupper():
                continue
            # Pure hex runs are decoded in the hex loop below (never mis-decoded as base64).
            if not run.translate(None, _HEX_CHARS):
                continue
            seen_runs.add(run)
            cur = run
            for depth in range(1, MAX_ENCODING_DEPTH + 1):
                dec = _decode_b64_chunk(cur, MIN_B64_BLOCK_LEN)
                if dec is None:
                    break
                lbl = "base64" if depth == 1 else f"base64(depth={depth})"
                out.append((lbl, dec))
                nxt = b"".join(dec.split())
                if (
                    len(nxt) >= MIN_B64_BLOCK_LEN
                    and not (nxt.islower() or nxt.isupper())
                    and not nxt.translate(None, _B64_CHARS)
                ):
                    if depth == MAX_ENCODING_DEPTH:
                        depth_exceeded = True
                    cur = nxt
                else:
                    break

    # Decode hex runs (including 64-char hex chunks — never blindly skip 64-char hex, `P0-6`).
    seen_hex: set[bytes] = set()
    for hrun in hex_runs:
        if hrun in seen_hex or len(hrun) % 2 != 0:
            continue
        seen_hex.add(hrun)
        try:
            out.append(("hex", bytes.fromhex(hrun.decode("ascii"))))
        except ValueError:
            pass

    # Decode base32 runs (`P0-6`).
    for b32 in b32_runs:
        pad = (-len(b32)) % 8
        try:
            out.append(("base32", base64.b32decode(b32 + (b"=" * pad))))
        except Exception:
            pass

    return out, depth_exceeded


def _has_gate_inst_candidate(data: bytes) -> bool:
    if b"(" not in data:
        return False
    return (
        LEAN_MD_GATE_D_PRE_RE.search(data) is not None
        or b"TIEH" in data
        or b"TIEL" in data
    )


def _match_confidential_content(data: bytes) -> bytes | None:
    """Fast 3-stage matcher for confidential BIO netlist/cell markers (`P0-7`)."""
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
    rec_depth: int = 0,
) -> list[str]:
    errs: list[str] = []
    if not dec:
        return errs
    dec_arch, dec_png_texts = _detect_archive_magic(dec)
    if dec_arch is not None:
        for scope, rel in contexts:
            errs.append(
                f"{scope}: `{rel}` (blob `{sha[:12]}`) {enc_label}-decodes to forbidden "
                f"compressed/archive payload ({dec_arch})"
            )
    for ptxt in dec_png_texts:
        errs.extend(_scan_decoded_payload(f"{enc_label}->png-text", ptxt, sha, contexts, rec_depth + 1))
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
    # Cross-encoding recursion (`hex(b64(secret))`, `b64(hex(secret))`, `b64(utf16(secret))`, `P0-6`).
    if not errs and rec_depth < 3 and len(dec) >= 16:
        sub_encs, sub_over = _extract_encoded_payloads(dec)
        if sub_over:
            for scope, rel in contexts:
                errs.append(
                    f"{scope}: `{rel}` (blob `{sha[:12]}`) exceeds maximum nested encoding depth "
                    f"({MAX_ENCODING_DEPTH}; fail-closed)"
                )
        for sub_lbl, sub_dec in sub_encs:
            if sub_dec != dec:
                errs.extend(
                    _scan_decoded_payload(
                        f"{enc_label}->{sub_lbl}", sub_dec, sha, contexts, rec_depth + 1
                    )
                )
    return errs


def _scan_blob_data(
    sha: str,
    size: int,
    data: bytes,
    contexts: list[tuple[str, str]],
) -> list[str]:
    """Scan one loaded blob/tag/commit fail-closed across ALL contexts."""
    errs: list[str] = []
    if size == 0:
        return errs

    arch_kind, png_texts = _detect_archive_magic(data)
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
    #    never exempt `.lean`/`.md`/guard scripts).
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

    # Scan any text chunks extracted from validated PNG files (`P0-5`).
    if png_texts:
        for ptxt in png_texts:
            errs.extend(_scan_decoded_payload("png-text", ptxt, sha, active_contexts, 0))

    # 3. Encoded-payload inspection (runs on ALL contexts EXCEPT PLACEHOLDER_REL; includes guard
    #    self-scripts so base64/hex companions cannot hide in test_check_bio_netlist_placeholder.py,
    #    closing `P1-16`!).
    enc_contexts = [(sc, r) for sc, r in active_contexts if r != PLACEHOLDER_REL]
    if enc_contexts:
        # Guard self-scripts contain deliberate synthetic test fixtures (`test_check_...py`),
        # so exempt ONLY `test_check_bio_netlist_placeholder.py` from base64 of tiny synthetic
        # test lines while STILL scanning it for large (>1 KiB) encoded payloads & archives!
        encs, depth_exceeded = _extract_encoded_payloads(data)
        if depth_exceeded:
            for scope, rel in enc_contexts:
                errs.append(
                    f"{scope}: `{rel}` (blob `{sha[:12]}`) exceeds maximum nested encoding depth "
                    f"({MAX_ENCODING_DEPTH}; fail-closed)"
                )
        for enc_lbl, dec in encs:
            target_ctxs = [
                (sc, r)
                for sc, r in enc_contexts
                if r != GUARD_TEST_SCRIPT or len(dec) >= 512 or _detect_archive_magic(dec)[0] is not None
            ]
            if target_ctxs:
                errs.extend(_scan_decoded_payload(enc_lbl, dec, sha, target_ctxs, 0))

    # Partition contexts into guard self-scripts, commits, `.md`, `.lean`, and non-`.lean`/`.md`.
    guard_contexts: list[tuple[str, str]] = []
    commit_contexts: list[tuple[str, str]] = []
    md_contexts: list[tuple[str, str]] = []
    lean_contexts: list[tuple[str, str]] = []
    other_contexts: list[tuple[str, str]] = []
    for scope, rel in active_contexts:
        if rel == PLACEHOLDER_REL:
            continue
        if rel in GUARD_SELF_SCRIPTS:
            guard_contexts.append((scope, rel))
            continue
        if rel.startswith("<commit:"):
            commit_contexts.append((scope, rel))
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

    # 3b. Guard self-scripts: tight 64 KiB cap + module-header & gate-inst caps (`P1-16`).
    if guard_contexts:
        if size > GUARD_SCRIPT_MAX_BYTES:
            for scope, rel in guard_contexts:
                errs.append(
                    f"{scope}: `{rel}` is {size} B (> {GUARD_SCRIPT_MAX_BYTES} B guard-script cap)"
                )
        mod_cnt = len(LEAN_MD_MODULE_HDR_RE.findall(data)) if b"module" in data else 0
        g_cnt = len(LEAN_MD_GATE_INST_RE.findall(data)) if _has_gate_inst_candidate(data) else 0
        big_vblk = (
            GUARD_BIG_VERILOG_BLOCK_RE.search(data) is not None
            if (b"module" in data and b"endmodule" in data)
            else False
        )
        for scope, rel in guard_contexts:
            max_m = 0 if rel == GUARD_CHECK_SCRIPT else GUARD_TEST_MAX_MOD_HDRS
            max_g = 0 if rel == GUARD_CHECK_SCRIPT else GUARD_TEST_MAX_GATE_INSTS
            if big_vblk:
                errs.append(
                    f"{scope}: `{rel}` (blob `{sha[:12]}`) contains a >300 B `module ... endmodule` "
                    "Verilog block (guard self-scripts may only carry short synthetic snippets)"
                )
            if mod_cnt > max_m:
                errs.append(
                    f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {mod_cnt} Verilog module "
                    f"headers (> {max_m} guard-script cap)"
                )
            if g_cnt > max_g:
                errs.append(
                    f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {g_cnt} gate-level stdcell "
                    f"instantiations (> {max_g} guard-script cap)"
                )

    # 3c. Commit objects (`P0-8`): reject > 64 KiB messages, confidential body digests, Yosys
    #     banners, Verilog module headers, and gate-level cell instantiations (allowing benign
    #     prose subjects that merely mention cell names like `CKLNQD` or `BioCells`).
    if commit_contexts:
        if size > COMMIT_MSG_MAX_BYTES:
            for scope, rel in commit_contexts:
                errs.append(
                    f"{scope}: `{rel}` commit object is {size} B (> {COMMIT_MSG_MAX_BYTES} B limit)"
                )
        _hdr, _sep, body = data.partition(b"\n\n")
        if body:
            body_targets = CONFIDENTIAL_DIGESTS.get(len(body))
            if body_targets:
                bsha = hashlib.sha256(body).hexdigest()
                bmatch = body_targets.get(bsha)
                if bmatch is not None:
                    for scope, rel in commit_contexts:
                        errs.append(
                            f"{scope}: `{rel}` commit message matches pinned confidential BIO "
                            f"artifact `{bmatch}` (sha256={bsha})"
                        )
        c_reason: str | None = None
        if b"Generated by Yosys" in data:
            c_reason = "contains `Generated by Yosys` banner"
        elif b"module" in data:
            m_ch = LEAN_MD_MODULE_HDR_RE.search(data)
            if m_ch is not None:
                tok = m_ch.group(0).strip().decode("ascii", errors="replace")
                c_reason = f"contains Verilog module header (`{tok}`)"
        if c_reason is None and _has_gate_inst_candidate(data):
            m_cg = LEAN_MD_GATE_INST_RE.search(data)
            if m_cg is not None:
                tok = m_cg.group(0).strip().decode("ascii", errors="replace")
                c_reason = f"contains gate-level stdcell instantiation (`{tok}`)"
        if c_reason is not None:
            for scope, rel in commit_contexts:
                errs.append(f"{scope}: `{rel}` {c_reason}")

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

    # 5. Unanchored Verilog module-header & gate-dump scan for `.md` and `.lean` blobs (`P0-7`).
    #    Note: NO `endmodule` prerequisite — catches behavioral dumps with omitted/macro-ized endmodule!
    if md_contexts or lean_contexts:
        mod_reason: str | None = None
        if b"module" in data:
            m_hdr = LEAN_MD_MODULE_HDR_RE.search(data)
            if m_hdr is not None:
                tok = m_hdr.group(0).strip().decode("ascii", errors="replace")
                mod_reason = f"contains Verilog module declaration (`{tok}`)"
            elif b"endmodule" in data and b"Generated by Yosys" in data:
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
    paths, commits/tags, confidential sizes, or extra-digest runs; separates md/lean/other)."""
    if extra_digest_args:
        return None
    modes: set[str] = set()
    for _scope, rel in contexts:
        if rel in GUARD_TEXT_REGEX_ALLOWLIST or rel in PINNED_PUBLIC_WRAPPER_SHA256:
            return None
        if rel in PINNED_PUBLIC_ARCHIVE_SHA256 or rel.startswith(("<commit:", "<annotated-tag:")):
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


def _dir_is_safe_owned(d: Path) -> bool:
    try:
        st = os.lstat(d)
    except OSError:
        return False
    return stat.S_ISDIR(st.st_mode) and st.st_uid == os.getuid() and (st.st_mode & 0o022) == 0


def _load_clean_blob_cache(script_key: str) -> tuple[Path | None, set[str]]:
    """TOCTOU-free (`O_NOFOLLOW` + `fstat`), dir-permission-checked, UTF-8-resilient cache load (`P1-13`)."""
    if os.environ.get("LEANQBE_NO_SCAN_CACHE") == "1" or extra_digest_args:
        return None, set()
    cache_home = Path(os.environ.get("XDG_CACHE_HOME") or (Path.home() / ".cache"))
    cache_dir = cache_home / "lean-qbe"
    cache_path = cache_dir / "bio_guard_scan_v3.json"
    if cache_home.is_symlink() or cache_dir.is_symlink():
        return None, set()
    if cache_dir.exists() and not _dir_is_safe_owned(cache_dir):
        return None, set()
    if not cache_path.exists() and not cache_path.is_symlink():
        return cache_path, set()
    try:
        fd = os.open(str(cache_path), os.O_RDONLY | os.O_NOFOLLOW)
    except OSError:
        return None, set()
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or st.st_uid != os.getuid() or (st.st_mode & 0o022) != 0:
            return None, set()
        with os.fdopen(fd, "r", encoding="utf-8") as fh:
            fd = -1
            loaded = json.loads(fh.read())
        if isinstance(loaded, dict) and loaded.get("script_key") == script_key:
            items = loaded.get("clean_blobs", [])
            if isinstance(items, list):
                return cache_path, {x for x in items if isinstance(x, str)}
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError):
        return cache_path, set()
    finally:
        if fd >= 0:
            os.close(fd)
    return cache_path, set()


def _save_clean_blob_cache(cache_path: Path | None, script_key: str, clean: set[str]) -> None:
    """Create `0o700` dir and atomically write `0o600` `O_EXCL|O_NOFOLLOW` tmp file (`P1-13`, `P2-12`)."""
    if cache_path is None:
        return
    cache_dir = cache_path.parent
    tmp: Path | None = None
    try:
        if cache_dir.is_symlink() or cache_dir.parent.is_symlink():
            return
        if not cache_dir.exists():
            cache_dir.parent.mkdir(parents=True, exist_ok=True)
            os.mkdir(cache_dir, 0o700)
            os.chmod(cache_dir, 0o700)
        if not _dir_is_safe_owned(cache_dir):
            return
        if cache_path.is_symlink():
            return
        items = sorted(clean)
        if len(items) > 100000:
            items = items[-100000:]
        tmp = cache_path.with_name(f"{cache_path.name}.tmp.{os.getpid()}.{secrets.token_hex(4)}")
        fd = os.open(
            str(tmp),
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
            0o600,
        )
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fd = -1
                fh.write(
                    json.dumps({"script_key": script_key, "clean_blobs": items}, separators=(",", ":"))
                )
        finally:
            if fd >= 0:
                os.close(fd)
        os.replace(tmp, cache_path)
        tmp = None
    except OSError:
        pass
    finally:
        if tmp is not None:
            try:
                tmp.unlink(missing_ok=True)
            except OSError:
                pass


def _scan_shard_items(
    items: list[tuple[str, str | None, str, int, list[tuple[str, str]]]],
) -> tuple[list[str], list[str]]:
    """Stream one shard of objects (`blob`/`commit`/`tag`) through `git cat-file --batch`
    fail-closed with deadlock-free teardown (`P1-14`) and exact SHA header verification (`P2-12`)."""
    if not items:
        return [], []
    shas = [sha for sha, _ckey, _otype, _sz, _ctx in items]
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
    early_abort = False
    try:
        for sha, ckey, want_otype, expected_sz, contexts in items:
            hdr = proc.stdout.readline()
            if not hdr:
                errs.append(f"git cat-file --batch truncated stream before {want_otype} `{sha}`")
                early_abort = True
                break
            hdr_s = hdr.decode("ascii", errors="replace").strip()
            parts = hdr_s.split()
            if len(parts) != 3 or parts[0] != sha or parts[1] != want_otype or not parts[2].isdigit():
                errs.append(
                    f"git cat-file --batch invalid/missing {want_otype} `{sha}`: `{hdr_s}`"
                )
                early_abort = True
                break
            obj_sz = int(parts[2])
            data = proc.stdout.read(obj_sz)
            nl = proc.stdout.read(1)
            if len(data) != obj_sz or nl != b"\n":
                errs.append(
                    f"git cat-file --batch short read on {want_otype} `{sha}` ({len(data)}/{obj_sz})"
                )
                early_abort = True
                break
            if expected_sz >= 0 and obj_sz != expected_sz:
                errs.append(
                    f"git cat-file --batch size mismatch for {want_otype} `{sha}` "
                    f"(got {obj_sz} B, expected {expected_sz} B)"
                )
                continue
            obj_errs = _scan_blob_data(sha, obj_sz, data, contexts)
            if obj_errs:
                errs.extend(obj_errs)
            elif ckey is not None:
                newly_clean.append(ckey)
    finally:
        # Deadlock-free teardown (`P1-14`): if we broke early, terminate git before draining/joining.
        if early_abort:
            try:
                proc.terminate()
            except OSError:
                pass
            try:
                proc.stdout.close()
            except OSError:
                pass
        wt.join(timeout=5)
        if wt.is_alive():
            try:
                proc.kill()
            except OSError:
                pass
            wt.join(timeout=5)
        stderr_b = proc.stderr.read() if proc.stderr is not None else b""
        try:
            rc = proc.wait(timeout=10)
        except subprocess.TimeoutExpired:
            proc.kill()
            rc = proc.wait()

    if not early_abort:
        if write_err:
            errs.append(f"git cat-file --batch stdin error: {write_err[0]}")
        if rc != 0:
            msg = stderr_b.decode("utf-8", errors="replace").strip()
            errs.append(f"git cat-file --batch failed (rc={rc}): {msg}")
    return errs, newly_clean


def batch_scan_queued_objects(
    scan_queue: dict[str, tuple[str, int, list[tuple[str, str]]]],
) -> tuple[list[str], int]:
    """Stream all uncached queued objects via `git cat-file --batch` (fail-closed, 4-way
    `ProcessPoolExecutor` with `fork` context for >= 2,000-object cold sweeps — raises
    `BrokenProcessPool` instead of hanging on worker SIGKILL, `P1-14`)."""
    if not scan_queue:
        return [], 0
    if script_self.is_file() and (root / "scripts" / "check_bio_netlist_placeholder.sh").is_file():
        script_key = hashlib.sha256(script_self.read_bytes()).hexdigest()
    else:
        script_key = ""
    cache_path, clean_cache = _load_clean_blob_cache(script_key) if script_key else (None, set())

    to_scan: list[tuple[str, str | None, str, int, list[tuple[str, str]]]] = []
    for sha, (otype, sz, contexts) in scan_queue.items():
        if otype != "blob" or sz in CONFIDENTIAL_DIGESTS:
            to_scan.append((sha, None, otype, sz, contexts))
            continue
        ckey = _blob_cache_key(sha, contexts)
        if ckey is not None and ckey in clean_cache:
            continue
        to_scan.append((sha, ckey, otype, sz, contexts))

    if not to_scan:
        return [], 0

    errs: list[str] = []
    newly_clean: list[str] = []
    if len(to_scan) >= 2000 and hasattr(os, "fork"):
        n_workers = min(6, os.cpu_count() or 1)
        if n_workers > 1:
            chunk_sz = (len(to_scan) + n_workers - 1) // n_workers
            shards = [to_scan[k : k + chunk_sz] for k in range(0, len(to_scan), chunk_sz)]
            ctx = multiprocessing.get_context("fork")
            try:
                with ProcessPoolExecutor(max_workers=len(shards), mp_context=ctx) as pool:
                    for s_errs, s_clean in pool.map(_scan_shard_items, shards):
                        errs.extend(s_errs)
                        newly_clean.extend(s_clean)
            except Exception as exc:
                errs.append(f"parallel blob-scan worker failed (fail-closed): {exc}")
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
# sha -> (otype, size, [(scope, rel), ...])
scan_queue: dict[str, tuple[str, int, list[tuple[str, str]]]] = {}


def queue_obj_scan(scope: str, rel: str, sha: str, otype: str, size: int) -> None:
    entry = scan_queue.get(sha)
    if entry is None:
        scan_queue[sha] = (otype, size, [(scope, rel)])
    else:
        entry[2].append((scope, rel))


head_entries, head_ls_errs = collect_tree_entries("HEAD")
errors.extend(head_ls_errs)

idx_entries, idx_ls_errs = collect_index_entries()
errors.extend(idx_ls_errs)

for mode, objtype, sha, size, rel in head_entries:
    if objtype == "blob" and size is not None:
        obj_info[sha] = ("blob", size)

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

# 2. Validate ALL HEAD entries.
for mode, objtype, sha, size, rel in head_entries:
    errors.extend(check_forbidden_path("HEAD", rel))
    errors.extend(check_bio_mode("HEAD", mode, rel))
    if is_bio_guarded_path(rel) and objtype == "blob":
        if size is None:
            errors.append(f"HEAD: missing blob size for Bio path `{rel}` (fail-closed)")
        elif size > BIO_MAX_TRACKED_BYTES:
            errors.append(
                f"HEAD: tracked file `{rel}` is {size} B (> {BIO_MAX_TRACKED_BYTES} B 1 MiB limit "
                "under Bio/ or tier1/Bao1xBioNetlist/)"
            )
    if objtype == "blob" and size is not None:
        queue_obj_scan("HEAD", rel, sha, "blob", size)

# 3. Validate ALL index entries.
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
    queue_obj_scan("index", rel, sha, "blob", sz)

# 4. Scan commit/tag/tree/blob history (`P0-3`/`P0-8`/`P1-15`).
hist_args, hist_desc, range_errs = resolve_history_range()
errors.extend(range_errs)
hist_blobs_checked = 0
if hist_args is not None:
    scope_h = f"history({hist_desc})"

    # Also include `refs/notes/*` and `refs/stash` when present in default mode (`P1-15`).
    extra_ref_args: list[str] = []
    if not all_refs:
        ns_res = run_git("for-each-ref", "--format=%(refname)", "refs/notes", "refs/stash")
        if ns_res.returncode == 0:
            for rln in ns_res.stdout.decode("utf-8", errors="replace").splitlines():
                if rln.strip():
                    extra_ref_args.append(rln.strip())

    # 4a. Object-graph scan (`git rev-list --objects`), INCLUDING pathless blobs, annotated
    #     tags, and commit objects (`P0-8`, `P1-11`).
    rl_res = run_git("rev-list", "--objects", *hist_args, *extra_ref_args)
    if rl_res.returncode != 0:
        msg = rl_res.stderr.decode("utf-8", errors="replace").strip()
        errors.append(f"{scope_h}: git rev-list --objects failed: {msg}")
    else:
        hist_objs: list[tuple[str, str]] = []
        for raw_ln in rl_res.stdout.split(b"\n"):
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
                queue_obj_scan(scope_h, f"<annotated-tag:{rel}>", sha, "tag", sz)
                continue
            if otype == "commit":
                queue_obj_scan(scope_h, f"<commit:{sha[:12]}>", sha, "commit", sz)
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
            queue_obj_scan(scope_h, rel, sha, "blob", sz)

    # 4b. Mode & per-path delta scan (`git log -m --root --raw -z`, `P1-7`).
    raw_res = run_git(
        "-c", "core.quotepath=false",
        "log", "-m", "--root", "--format=", "--raw", "-z", "--no-abbrev", "--no-renames",
        *hist_args, *extra_ref_args,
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
            queue_obj_scan(scope_h, rel, new_sha, "blob", sz)

    # 4c. Under `--all-refs`, also inspect modes of `tag -> tree` (lightweight or annotated)
    #     so `120000` symlinks / `160000` gitlinks in non-commit trees cannot slip past `4b` (`P1-15`).
    if all_refs:
        fer_res = run_git(
            "for-each-ref",
            "--format=%(objecttype)\t%(objectname)\t%(*objecttype)\t%(*objectname)\t%(refname)",
        )
        if fer_res.returncode != 0:
            msg = fer_res.stderr.decode("utf-8", errors="replace").strip()
            errors.append(f"{scope_h}: git for-each-ref failed: {msg}")
        else:
            for rln in fer_res.stdout.decode("utf-8", errors="surrogateescape").splitlines():
                parts = rln.split("\t")
                if len(parts) < 5:
                    continue
                otype, osha, ptype, psha, refname = parts[0], parts[1], parts[2], parts[3], parts[4]
                tree_sha = osha if otype == "tree" else (psha if ptype == "tree" else "")
                if not tree_sha:
                    continue
                t_entries, t_errs = collect_tree_entries(tree_sha)
                errors.extend(t_errs)
                t_scope = f"{scope_h}:tree-ref({refname})"
                for t_mode, t_ot, t_sha, t_sz, t_rel in t_entries:
                    errors.extend(check_forbidden_path(t_scope, t_rel))
                    errors.extend(check_bio_mode(t_scope, t_mode, t_rel))
                    if t_rel == PLACEHOLDER_REL:
                        _, ph_errs = validate_canonical_placeholder(t_scope, t_mode, t_sha, blob_cache)
                        errors.extend(ph_errs)
                    if is_bio_guarded_path(t_rel) and t_ot == "blob" and t_sz is not None:
                        if t_sz > BIO_MAX_TRACKED_BYTES:
                            errors.append(
                                f"{t_scope}: tree blob `{t_sha[:12]}` at `{t_rel}` is {t_sz} B "
                                f"(> {BIO_MAX_TRACKED_BYTES} B 1 MiB limit)"
                            )
                    if t_ot == "blob" and t_sz is not None:
                        queue_obj_scan(t_scope, t_rel, t_sha, "blob", t_sz)

# 5. Execute all queued SHA-256 pin, archive-magic, encoded-payload & content-marker scans.
scan_errs, scanned_live = batch_scan_queued_objects(scan_queue)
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
    f"scanned={scanned_live}/{len(scan_queue)} objects, 0 forbidden companions/digests)"
)
PY
