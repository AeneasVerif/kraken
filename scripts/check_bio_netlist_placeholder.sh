#!/usr/bin/env bash
# Fail-closed confidentiality guard for the Baochip-1x BIO netlist placeholder.
# Enforces across HEAD, index, commit/tag/tree history, and --all-refs:
#   1. Canonical 293 B placeholder (mode 100644, exact SHA-256) at PLACEHOLDER_REL.
#   2. History range (`P0-4`): explicit `--base` ALWAYS unions with discovered branch base
#      (`andreser/experimental/lqbewip`, `origin/...`, `@{upstream}`, or `HEAD~20`/`HEAD`);
#      default mode also scans `refs/notes/*`, `refs/stash`, & `refs/tags/*` incl. tree-refs (`P1-15`).
#   3. Typed contexts (`kind in {"path","pathless_blob","commit","tag"}`, `P0-9`) eliminate
#      sentinel path spoofing; commits (`<= 64 KiB`) and tags are scanned fail-closed.
#   4. Allowlist-only `Bio/Netlist/`, whitespace/control path ban under `Bio/` (`P1-17`),
#      forbidden EDA/archive exts, 5-stem ban, 120000/160000 mode ban, and 1 MiB Bio cap.
#   5. Default-deny non-UTF-8/NUL/control binary SHA-256 allowlist (`ALLOWED_BINARY_BLOBS`;
#      never permitted under `Bio/`), ASCII `ar` ban, and full Layer-2 archive/compression scan.
#   6. Recursive encoded-payload decoder (`P0-7`/`P1-14`: base64, hex, decimal arrays, base32,
#      Ascii85/Base85, `\x`/`\u`/`\OOO`/`%HH`, UTF-16/32 all parities, fail-closed depth cap).
#   7. Verilog `(macro)module` & full BIO/Bao1x stdcell gate scan (`P0-8`) + strict self-script
#      guards (`P0-10`, zero `<512 B` exemption) + FIFO-safe `O_NOFOLLOW|O_NONBLOCK` cache (`P2-14`).
#
# Usage: scripts/check_bio_netlist_placeholder.sh [--root <dir>] [--base <ref>] [--all-refs]
#        [--extra-forbidden-digest <bytes>:<sha256hex>]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BASE_REF=""
ALL_REFS=0
EXTRA_DIGESTS=()

while [ $# -gt 0 ]; do
  case "$1" in
    --root) [ $# -ge 2 ] && [ -n "$2" ] || { echo "ERROR: --root requires a directory" >&2; exit 2; }; ROOT="$2"; shift 2 ;;
    --root=*) ROOT="${1#--root=}"; [ -n "$ROOT" ] || { echo "ERROR: --root requires a directory" >&2; exit 2; }; shift ;;
    --base) [ $# -ge 2 ] && [ -n "$2" ] || { echo "ERROR: --base requires a git ref" >&2; exit 2; }; BASE_REF="$2"; shift 2 ;;
    --base=*) BASE_REF="${1#--base=}"; [ -n "$BASE_REF" ] || { echo "ERROR: --base requires a git ref" >&2; exit 2; }; shift ;;
    --all-refs) ALL_REFS=1; shift ;;
    --extra-forbidden-digest)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "ERROR: --extra-forbidden-digest requires <bytes>:<sha256hex>" >&2; exit 2; }
      EXTRA_DIGESTS+=("$2"); shift 2 ;;
    --extra-forbidden-digest=*)
      val="${1#--extra-forbidden-digest=}"
      [ -n "$val" ] || { echo "ERROR: --extra-forbidden-digest requires <bytes>:<sha256hex>" >&2; exit 2; }
      EXTRA_DIGESTS+=("$val"); shift ;;
    -h|--help) sed -n '2,20p' "${BASH_SOURCE[0]}"; exit 0 ;;
    *) echo "ERROR: unexpected argument: $1" >&2; exit 2 ;;
  esac
done

export GIT_OPTIONAL_LOCKS=0
SCRIPT_SELF="${BASH_SOURCE[0]}"
exec python3 -B - "$ROOT" "$BASE_REF" "$ALL_REFS" "$SCRIPT_SELF" ${EXTRA_DIGESTS[@]+"${EXTRA_DIGESTS[@]}"} <<'PY'
from __future__ import annotations

import base64, hashlib, json, lzma, multiprocessing, os, posixpath, re, secrets, stat
import struct, subprocess, sys, threading, urllib.parse, zlib
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

root = Path(sys.argv[1]).resolve()
explicit_base = sys.argv[2]
all_refs = sys.argv[3] == "1"
script_self = Path(sys.argv[4]).resolve()
extra_digest_args = sys.argv[5:]

# Typed object context: `(kind, scope, rel)` where `kind in {"path","pathless_blob","commit","tag"}`.
Context = tuple[str, str, str]

PLACEHOLDER_REL = "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v"
PATHLESS_BLOB_LABEL = "<pathless-ref-blob>"
PLACEHOLDER_PREFIX = b"PLACEHOLDER_REPLACE_ME"
PLACEHOLDER_EXACT_BYTES = 293
PLACEHOLDER_CANONICAL_SHA256 = "855a0010c096f1bccb28728499fd2ad19fcf001d0ed1b17b00c9ab306faf54ad"
BIO_MAX_TRACKED_BYTES = 1024 * 1024
COMMIT_MSG_MAX_BYTES = 64 * 1024
GUARD_SCRIPT_MAX_BYTES = 96 * 1024
CACHE_MAX_BYTES = 32 * 1024 * 1024
REGULAR_FILE_MODES = frozenset({"100644", "100755"})

FORBIDDEN_SUBSTR_STEMS = (
    "bio_netlist_redacted", "stdcells_rtl", "mbdff", "oss_replacements", "bio_bdma_netlist_wrapper",
)
FORBIDDEN_STEMS = frozenset(FORBIDDEN_SUBSTR_STEMS)
FORBIDDEN_BIO_TREE_EXTS = frozenset({
    "v", "sv", "vh", "svh", "vg", "vp", "vlg", "verilog",
    "lib", "sdf", "sdc", "edif", "aig", "il", "rtlil", "blif",
    "gz", "xz", "zst", "bz2", "zip", "tar", "7z", "lz4", "b64",
})
BIO_NETLIST_ALLOWLIST_EXTS = frozenset({"lean", "md"})
BIO_NETLIST_DIR_PREFIX_LOWER = "leanqbe/t/examples/quartz/bao1x/bio/netlist/"

GUARD_CHECK_SCRIPT = "scripts/check_bio_netlist_placeholder.sh"
GUARD_TEST_SCRIPT = "scripts/test_check_bio_netlist_placeholder.py"
GUARD_SELF_SCRIPTS = frozenset({GUARD_CHECK_SCRIPT, GUARD_TEST_SCRIPT})
GUARD_TEXT_REGEX_ALLOWLIST = GUARD_SELF_SCRIPTS | {PLACEHOLDER_REL}

# Exact `(size, sha256)` allowlist for the ONLY 5 legitimate binary blobs in full repo history
# (audited SerDes doc PNGs under `tools/sg13g2_serdes_io/docs/img/`). Every other non-UTF-8 /
# NUL / control-byte blob is REJECTED repo-wide, and ALL binary blobs are forbidden under Bio/
# and tier1/Bao1xBioNetlist/ even if allowlisted (`P0-5`, `P0-6`, `P1-13`).
ALLOWED_BINARY_BLOBS: dict[tuple[int, str], str] = {
    (74267, "8cc638c6a947b218730ec9c855cc6fb348114b1768aaf116c375e0732af53c39"): "fig1_multistandard_eyes.png",
    (87591, "06b6d6a64677ec71e6622ebf44689a3856b207215e3b0f9847c360106d4a19d1"): "fig2_tapeout_risk_dashboard.png",
    (47434, "c90db1ec515550f04130476ab479221e07f36da7b09ab7c6c90dc1bec20150c2"): "fig4_gssg_100um_padring.png",
    (55921, "f95d58ff1d9be8e785048bd52ced376833f0077abf2151443fcaad8e36eed529"): "fig5_tt_2x2_canary_floorplan.png",
    (74395, "9fb530d7cd3a3d419577bad88f37c5fbcd9ecd3be18adc5fa88aaf512da25396"): "fig6_eval_board_architecture.png",
}
ALLOWED_BINARY_SIZES = frozenset(sz for sz, _ in ALLOWED_BINARY_BLOBS)

_BIN_CTRL_RE = re.compile(rb"[\x00-\x08\x0e-\x1f\x7f]")
_PATH_CTRL_RE = re.compile(r"[\x00-\x1f\x7f]")
_ASCII_AR_MAGIC = b"!<ar" + b"ch>\n"

PINNED_PUBLIC_WRAPPER_SHA256: dict[str, str] = {
    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Cells/tsmc_seq_wrappers.v": "7c61b69aec448544e062cc0621c55b6819072ec5312855985d6e69a7ce08e157",
    "LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers.v": "7c61b69aec448544e062cc0621c55b6819072ec5312855985d6e69a7ce08e157",
    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Cells/tsmc_seq_wrappers_vendor_sync.v": "3d3c02931891ef1fc501455935ad40f2ab39cf51d2c5ba00d06c63f6deb93e8f",
    "LeanQbe/T/Examples/Quartz/Bao1x/Silicon/Cells/tsmc_seq_wrappers_vendor_sync.v": "3d3c02931891ef1fc501455935ad40f2ab39cf51d2c5ba00d06c63f6deb93e8f",
}

# Zero-backtracking Verilog separators supporting `\s` (`\f`/`\v`), `//`, `/* */`, `(* attr *)`,
# `#(...)`, `#1`, escaped idents `\u_reg[0]`, and instance arrays `u0[0:0]` (`P0-8`).
_V_WS = rb"(?:\s|//[^\r\n]*(?:\r?\n|$)|/\*(?:[^*]|\*(?!/))*\*/|\(\*(?:[^*]|\*(?!\)))*\*\))"
_V_WS_P, _V_WS_S = _V_WS + rb"+", _V_WS + rb"*"
_V_PARAM = rb"#" + _V_WS_S + rb"(?:\((?:[^()]|\([^()]*\)){0,64}\)|[A-Za-z0-9_.$]+)"
_V_INST_SEP = rb"(?:" + _V_WS_S + _V_PARAM + _V_WS_P + rb"|" + _V_WS_P + rb")"
_VERILOG_IDENT = rb"(?:\\[\x21-\x7e]+|[A-Za-z_][A-Za-z0-9_$]*)"
_VERILOG_IDENT_ARR = _VERILOG_IDENT + rb"(?:\s*\[[^\]\r\n]{1,32}\])?"
_MOD_SEP = _V_WS_P + rb"(?:(?:automatic|static)" + _V_WS_P + rb")?\\?"
_MOD_PUNCT = _V_WS_S + rb"(?:\(|#|;|import\b)"

# Single shared BIO + Bao1x stdcell & macro vocabulary (incl. all 21 R100 P0-8 additions).
_STDCELL_COMMON = (
    rb"bioram[0-9A-Za-z_]*|MB[24]SRLSDF[A-Za-z0-9_]*|CKLNQD[A-Za-z0-9_]*"
    rb"|SDF[A-Z0-9_]*D[0-9]*|DF[A-Z0-9_]*D[0-9]*|LNQ[A-Z0-9_]*D[0-9]*|LHQ[A-Z0-9_]*D[0-9]*"
    rb"|AN[234][A-Z0-9_]*D[0-9]*|OR[234][A-Z0-9_]*D[0-9]*|INVD[0-9]*|INV|BUFFD[0-9]*|BUFF"
    rb"|DCCK[A-Z0-9_]*D[0-9]*|CKMUX[0-9A-Z_]*D[0-9]*|CKBD[0-9]*|CKND[0-9]*|DEL[0-9A-Z_]*D[0-9]*"
    rb"|ND[234][A-Z0-9_]*D[0-9]*|ND[23]|NR[234][A-Z0-9_]*D[0-9]*|NR[23]"
    rb"|AOI[0-9A-Z_]*D[0-9]*|AOI2[12]|OAI[0-9A-Z_]*D[0-9]*|OAI2[12]"
    rb"|AO[0-9]{2,}[A-Z0-9_]*D[0-9]*|OA[0-9]{2,}[A-Z0-9_]*D[0-9]*|IAO[0-9A-Z_]*D[0-9]*|IOA[0-9A-Z_]*D[0-9]*"
    rb"|MUX[234][A-Z0-9_]*D[0-9]*|INR[234][A-Z0-9_]*D[0-9]*|IND[234][A-Z0-9_]*D[0-9]*"
    rb"|XOR[234][A-Z0-9_]*D[0-9]*|XNR[234][A-Z0-9_]*D[0-9]*|FA1[A-Z0-9_]*D[0-9]*|HA1[A-Z0-9_]*D[0-9]*"
    rb"|MAOI[0-9A-Z_]*D[0-9]*|MOAI[0-9A-Z_]*D[0-9]*|TIE[HL][0-9]*"
)
_BIO_MOD_ONLY = (
    rb"bio_bdma[A-Za-z0-9_]*|CM7AAB_DW_640[A-Za-z0-9_]*|SNPS_CLOCK_GATE_HIGH_[A-Za-z0-9_]*"
    rb"|picorv32_0_[A-Za-z0-9_]*|picorv32_regs_bio[0-9]+|picorv32_pcpi_fast_mul[0-9]+"
    rb"|apb_sfr2_[0-9A-Za-z_]+|axil_crossbar_[0-9A-Za-z_]+|axil_cdc_[0-9A-Za-z_]+"
    rb"|axil_register_[0-9A-Za-z_]+|regfifo[0-3]|pio_divider[0-3]|Ram_1rw_s_[0-9A-Za-z_]+"
    rb"|rbspmux_[0-9A-Za-z_]+|scc_ff_[0-9A-Za-z_]+"
)
_BIO_AND_STDCELL_MOD_NAMES = rb"(?:" + _BIO_MOD_ONLY + rb"|" + _STDCELL_COMMON + rb")"
_GATE_CELL_NAMES = rb"(?:" + _STDCELL_COMMON + rb")"

CONFIDENTIAL_DIRECT_RE = re.compile(
    rb"\b(?:bio_bdma_I_rbif[A-Za-z0-9_]*|CM7AAB_DW_640[A-Za-z0-9_]*"
    rb"|SNPS_CLOCK_GATE_HIGH_[A-Za-z0-9_]*|MB[24]SRLSDF[A-Za-z0-9_]*|CKLNQD[A-Za-z0-9_]*)\b"
    rb"|/\*\s*Generated by Yosys\b"
)
CONFIDENTIAL_MOD_RE = re.compile(rb"\b(?:(?:macro)?module|interface)" + _MOD_SEP + _BIO_AND_STDCELL_MOD_NAMES + rb"\b")
LEAN_MD_MODULE_HDR_RE = re.compile(rb"\b(?:(?:macro)?module|interface)" + _MOD_SEP + _BIO_AND_STDCELL_MOD_NAMES + rb"\b" + _MOD_PUNCT)
ANY_VERILOG_MOD_HDR_RE = re.compile(rb"\b(?:(?:macro)?module|interface)" + _MOD_SEP + _VERILOG_IDENT + _MOD_PUNCT)
GUARD_ANY_MOD_HDR_RE = re.compile(rb"(?m)^[ \t]*(?:(?:macro)?module|interface)" + _MOD_SEP + _VERILOG_IDENT + _MOD_PUNCT)
LEAN_MD_GATE_INST_RE = re.compile(rb"\b" + _GATE_CELL_NAMES + _V_INST_SEP + _VERILOG_IDENT_ARR + _V_WS_S + rb"\(")
# Literal-prefixed C-fast prefilters (`memchr('D')` without leading lookbehind + C `memmem`).
_GATE_D_PRE_RE = re.compile(rb"D[0-9]*[\s#/(]")
_GATE_NOND_LITS = (b"TIEH", b"TIEL", b"AOI21", b"AOI22", b"OAI21", b"OAI22", b"BUFF", b"INV", b"ND2", b"ND3", b"NR2", b"NR3", b"bioram")

MD_MAX_GATE_INSTS = 1
LEAN_MAX_GATE_INSTS = 40
GUARD_TEST_MAX_MOD_HDRS = 50
GUARD_TEST_MAX_GATE_INSTS = 36
GUARD_TEST_MAX_VERILOG_DECL_LINES = 20
GUARD_TEST_MAX_COMBINED_DECL_GATE = 50
# Exact `(size, sha256)` of the single pre-R100 R98 test blob (`b1c159ec6d0d`) that carried a
# 6-line quoted `behav` self-test fixture. Allowed ONLY in historical commits (`scope.startswith("history(")`),
# NEVER in HEAD or index!
PINNED_HISTORICAL_GUARD_TEST_SHA256: frozenset[tuple[int, str]] = frozenset({
    (73954, "44ee0fb196eac8bf51daa2e51fbc401c4a398a15ccc69c75226359ee79c844eb"),
})

GUARD_BIG_VERILOG_BLOCK_RE = re.compile(
    rb"(?m)^[ \t]*(?:(?:macro)?module|interface)[ \t]+" + _VERILOG_IDENT + rb"[ \t]*[\(#;][^\n]*\n"
    rb"(?:(?:[ \t]*\n){0,2}[ \t]*(?:input|output|inout|wire|reg|assign|always|initial|parameter|localparam|"
    rb"specify|endspecify|endmodule|endinterface|buf|not|and|or|xor|nand|nor|xnor|if|else|begin|end|case|endcase|"
    rb"//|/\*|\)|;|\.)[^\n]*\n){3,}"
)
GUARD_VERILOG_DECL_LINE_RE = re.compile(
    rb"(?m)^[ \t]*(?:input|output|inout|wire|reg|assign|always|initial|parameter|localparam|"
    rb"specify|endspecify)[ \t]+"
)

# Encoded-payload extraction constants (`P0-1`, `P1-2`).
_B64_CHARS = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/_-="
_HEX_CHARS = b"0123456789abcdefABCDEF"
_B32_CHARS = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz234567="
_A85_CHARS = bytes(range(0x21, 0x76))
_B85_CHARS = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~"
_PLAIN_ALPHA_UNDER = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_"
_LINE_TRIM = b" \t\r\"'`,;()[]{}"  # NEVER include `/`, `+`, `-`, `_`, `=`!
MIN_B64_LINE_LEN, MIN_B64_BLOCK_LEN, MIN_HEX_BLOCK_LEN = 4, 36, 48
MAX_ENCODING_DEPTH, MAX_CROSS_ENCODING_DEPTH = 8, 4

_NONWS_36_RE = re.compile(rb"[\x21-\x7e]{36,}")
_INLINE_TOK_RE = re.compile(rb"[A-Za-z0-9+/_-]{36,}={0,6}")
_DATA_URI_B64_RE = re.compile(rb"base64,([A-Za-z0-9+/_-]{20,}={0,2})")
_QUOTED_CHUNK_RE = re.compile(rb'(["\'`])([A-Za-z0-9+/_=-]{4,})\1')
_ADJ_QUOTED_PRE_RE = re.compile(
    rb'(["\'`])[A-Za-z0-9+/_=-]{4,}\1(?:\s|[,+\\\[\]]|//[^\n]*|/\*(?:[^*]|\*(?!/))*\*/){0,64}(["\'`])[A-Za-z0-9+/_=-]{4,}\2'
)
_QGAP_ALLOWED_RE = re.compile(rb"^(?:\s|[,+\\\[\]]|//[^\n]*|#[^\n]*|/\*(?:[^*]|\*(?!/))*\*/)*$")
_YAML_KEY_PREFIX_RE = re.compile(rb"^(?:-[ \t]+)?[A-Za-z0-9_.-]{1,64}[ \t]*[:=][ \t]*")
_EOL_CMT_RE = re.compile(rb"[ \t]+(?:#|//|--)[ \t].*$")
_SPACED_B64_LINE_RE = re.compile(rb"^(?:[A-Za-z0-9+/_-]{2,16}[ \t]+){3,}[A-Za-z0-9+/_-]{2,16}={0,6}$")
_SPACED_HEX_LINE_RE = re.compile(rb"^(?:[0-9A-Fa-f]{2}[ \t]+)+[0-9A-Fa-f]{2}$")
_ML_ANY_LINE = rb"[ \t]*(?:(?:[>#]|//|--)[ \t]*)?(?![-=/#*]{4})[\x21-\x7e]{16,}[ \t\r]*(?:(?:#|//|--)[^\n]*)?"
_ML2_ANY_PRE_RE = re.compile(rb"\n" + _ML_ANY_LINE + rb"\n" + _ML_ANY_LINE + rb"(?:\n|$)")
_ML_LINE8 = rb"[ \t]*(?:(?:[>#]|//|--)[ \t]*)?(?![-=/#*]{4})[\x21-\x7e]{8,}[ \t\r]*(?:(?:#|//|--)[^\n]*)?"
_ML_WRAP_PRE_RE = re.compile(rb"\n" + _ML_LINE8 + rb"\n" + _ML_LINE8 + rb"\n" + _ML_LINE8 + rb"(?:\n|$)")
_ML_LINE4 = rb"[ \t]*(?:(?:[>#]|//|--)[ \t]*)?[\"'`,;()\[\]{}]*[A-Za-z0-9+/_-]{4,}={0,6}[\"'`,;()\[\]{} \t\r]*"
_ML6_PRE_RE = re.compile(rb"\n(?:" + _ML_LINE4 + rb"\n){5}" + _ML_LINE4 + rb"(?:\n|$)")
_YAML_LINE_PAT = rb"[ \t]*(?:-[ \t]+)?[A-Za-z0-9_.-]{1,32}[ \t]*:[ \t]*[\"'`]?(?![A-Z_]+[\"'`, \t\r]*(?:\n|$))[\x21-\x7e]{4,}[ \t\r]*(?:(?:#|//|--)[^\n]*)?"
_YAML_ML_PRE_RE = re.compile(rb"\n" + _YAML_LINE_PAT + rb"\n" + _YAML_LINE_PAT + rb"\n" + _YAML_LINE_PAT + rb"(?:\n|$)")
_SPACED_B64_PRE_RE = re.compile(rb"\n[ \t]*(?:[A-Za-z0-9+/_-]{4}[ \t]+){3,}[A-Za-z0-9+/_-]{2,4}={0,2}[ \t\r]*(?:\n|$)")
_SPACED_HEX_PRE_RE = re.compile(
    rb"\n[ \t]*(?:(?:[>#]|//|--)[ \t]*)?(?:[^ \t\r\n:]{1,32}:[ \t]*)?[\"'`\[\(]?[0-9A-Fa-f]{2}(?:[ \t]+[0-9A-Fa-f]{2}){3,}[\"'`\]\), \t\r]*(?:\n|$)"
)
_SPACED_HEX2_PRE_RE = re.compile(
    rb"\n(?:[ \t]*[0-9A-Fa-f]{2}[ \t]+[0-9A-Fa-f]{2}(?:[ \t]+[0-9A-Fa-f]{2})*[ \t\r]*\n){3}"
    rb"[ \t]*[0-9A-Fa-f]{2}[ \t]+[0-9A-Fa-f]{2}[ \t\r]*(?:\n|$)"
)
_BSX_HEX_RE = re.compile(rb"\\x[0-9A-Fa-f]{2}(?:[\"' \t\r\n,+\\]{0,8}\\x[0-9A-Fa-f]{2}){5,}")
_BSX_PAIR_RE = re.compile(rb"\\x([0-9A-Fa-f]{2})")
_ZEROX_ARR_RE = re.compile(rb"(?:0[xX][0-9A-Fa-f_]{1,3}\s*,\s*){5,}0[xX][0-9A-Fa-f_]{1,3}")
_LONG_0X_HEX_RE = re.compile(rb"(?:\b0[xX]|[0-9]+'[hH])([0-9A-Fa-f_]{48,})\b")
_DEC_ARR_PRE_RE = re.compile(rb",[ \t\r\n]*[0-9]{1,3}[ \t]*,[ \t\r\n]*[0-9]{1,3}[ \t]*,[ \t\r\n]*[0-9]{1,3}[ \t]*,")
_DEC_ARR_RE = re.compile(rb"(?:\b[0-9]{1,3}\s*,\s*){5,}[0-9]{1,3}\b")
_UNI_ESC_RE = re.compile(rb"\\u(?:[0-9A-Fa-f]{4}|\{[0-9A-Fa-f]{1,6}\})(?:[\"' \t\r\n,+\\]{0,8}\\u(?:[0-9A-Fa-f]{4}|\{[0-9A-Fa-f]{1,6}\})){5,}")
_UNI_TOK_RE = re.compile(rb"\\u(?:\{([0-9A-Fa-f]{1,6})\}|([0-9A-Fa-f]{4}))")
_OCT_ESC_RE = re.compile(rb"\\[0-3][0-7]{2}(?:[\"' \t\r\n,+\\]{0,8}\\[0-3][0-7]{2}){5,}")
_OCT_TOK_RE = re.compile(rb"\\([0-3][0-7]{2})")
_PCT_ESC_RE = re.compile(rb"(?:%[0-9A-Fa-f]{2}|[A-Za-z0-9_.~+-]){18,}")
_A85_BLOCK_RE = re.compile(rb"<~([\x21-\x75\s]{20,})~>")
_B85_BARE_RE = re.compile(rb"[0-9A-Za-z!#$%&()*+\-;<=>?@^_`{|}~]{36,}")
_A85_BARE_RE = re.compile(rb"[\x21-\x75]{36,}")
_B85_PUNCT_RE = re.compile(rb"[!#$%&*+;<=>?@^`{|}~]")
_A85_PUNCT_RE = re.compile(rb"[!#$%&*+;<=>?@^`\"'/\\]")
_ASCII_RUN16_RE = re.compile(rb"[\x20-\x7e\r\n\t]{16,}")
_UTF16_HINT_RE = re.compile(rb"(?:[\x09\x0a\x0d\x20-\x7e]\x00){3}|(?:\x00[\x09\x0a\x0d\x20-\x7e]){3}")
_UTF32_HINT_RE = re.compile(rb"(?:[\x09\x0a\x0d\x20-\x7e]\x00\x00\x00){3}|(?:\x00\x00\x00[\x09\x0a\x0d\x20-\x7e]){3}")
_V7_TAR_CHK_RE = re.compile(rb"^[0-7 ]{5,7}[\x00 ]+$")
_V7_TAR_CHK_EMB_RE = re.compile(rb"[0-7]{5,7}[\x00 ]")

# Layer-2 decoded-payload archive/compression signatures (shared table; offset-0 + embedded).
_SHARED_EMB_MAGICS: tuple[tuple[bytes, str], ...] = (
    (b"\x89P" + b"NG\r\n\x1a\n", "png"),
    (b"\xfd" + b"7zXZ\x00", "xz"),
    (b"7z" + b"\xbc\xaf\x27\x1c", "7z"),
    (b"\x28" + b"\xb5\x2f\xfd", "zstd"),
    (b"\x04" + b"\x22\x4d\x18", "lz4"),
    (b"\x02" + b"\x21\x4c\x18", "lz4-legacy"),
    (b"Rar" + b"!\x1a\x07", "rar"),
    (b"\x89LZ" + b"O\x00\r\n\x1a\n", "lzop"),
    (b"!<ar" + b"ch>\n", "ar"),
    (b"MS" + b"CF\x00\x00\x00\x00", "cab"),
    (b"hs" + b"qs", "squashfs"),
    (b"sq" + b"sh", "squashfs-be"),
)
_DEC_OFFSET0_MAGICS = _SHARED_EMB_MAGICS + (
    (b"\x1f" + b"\x8b", "gzip"), (b"BZ" + b"h", "bzip2"),
    (b"PK" + b"\x03\x04", "zip"), (b"070" + b"701", "cpio"), (b"070" + b"702", "cpio"),
    (b"070" + b"707", "cpio"), (b"LZ" + b"IP", "lzip"), (b"xa" + b"r!", "xar"),
)
_DEC_EMB_MAGICS = _SHARED_EMB_MAGICS + (
    (b"ust" + b"ar\x0000", "tar"), (b"ust" + b"ar  \x00", "tar"),
    (b"LZ" + b"IP\x01", "lzip"), (b"xa" + b"r!\x00\x1c", "xar"),
)
_DEC_EMB_RE = re.compile(
    b"|".join(re.escape(m) for m, _k in _DEC_EMB_MAGICS) + rb"|\x1f" + rb"\x8b\x08|BZh[1-9]1AY" + rb"&SY"
)
_EMB_CPIO_RE = re.compile(rb"070" + rb"70[12][0-9A-Fa-f]{104}|070" + rb"707[0-7]{70}")
_TAR_USTAR0, _TAR_USTARSP = b"ust" + b"ar\x00", b"ust" + b"ar "
_ZIP_LFH, _ZIP_EOCD, _GZIP_DEFLATE = b"PK" + b"\x03\x04", b"PK" + b"\x05\x06", b"\x1f" + b"\x8b\x08"

_ZLIB_HDR_RE = re.compile(
    b"|".join(
        re.escape(bytes([cmf, flg]))
        for cmf in (0x08, 0x18, 0x28, 0x38, 0x48, 0x58, 0x68, 0x78)
        for flg in range(256)
        if (cmf * 256 + flg) % 31 == 0
    )
)
_LZMA_HDR_RE = re.compile(
    rb"[\x00-\xe0](?:" + b"|".join(re.escape(struct.pack("<I", 1 << k)) for k in range(12, 29)) + rb")"
)

CONFIDENTIAL_DIGESTS: dict[int, dict[str, str]] = {
    9992158: {"1e56326254cdbbb3218a21307ce172ca7f48705a3fd8f6a84440d6435004c7ef": "bio_netlist_redacted.v"},
    78181: {"652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531": "stdcells_rtl.v"},
    4658: {"a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff": "mbdff.v"},
    11019: {"215393d6693735afe1697259da5d76aeb09ba663c430835f46ebcfb2725c9699": "oss_replacements.v"},
    78377: {"b93c4155473c00a7a78b31e61a575518deaf2e1d20aae5fd09ab40cb76bde28c": "bio_bdma_netlist_wrapper.v"},
}

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
for spec in extra_digest_args:
    sz_s, sep, digest = spec.partition(":")
    digest_low = digest.lower()
    if not sep or not sz_s.isdigit() or int(sz_s) <= 0 or not _HEX64_RE.match(digest_low):
        print(f"ERROR: invalid --extra-forbidden-digest `{spec}` (expected `<positive_bytes>:<64_hex_chars>`)", file=sys.stderr)
        sys.exit(2)
    CONFIDENTIAL_DIGESTS.setdefault(int(sz_s), {})[digest_low] = f"extra-pin({digest_low[:12]})"


def run_git(*args: str, stdin_bytes: bytes | None = None) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(["git", "-C", str(root), *args], input=stdin_bytes, capture_output=True, check=False)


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
    return low.startswith(BIO_NETLIST_DIR_PREFIX_LOWER) or low.startswith("bio/netlist/") or "/bio/netlist/" in low


def _basename_parts(rel: str) -> tuple[str, str, list[str]]:
    base_low = posixpath.basename(rel).lower()
    cleaned = re.sub(r"[\x00-\x20\x7f]+$", "", base_low).lstrip(".")
    parts = [re.sub(r"[\x00-\x20\x7f]+", "", p) for p in cleaned.split(".")] if cleaned else [""]
    return base_low, parts[0], parts[1:]


def check_forbidden_path(scope: str, rel: str) -> list[str]:
    """Validate a REAL git tree/index/history path (`kind == "path"` ONLY — `P0-9`, `P1-17`)."""
    if rel == PLACEHOLDER_REL:
        return []
    errs: list[str] = []
    base_low, stem, exts = _basename_parts(rel)
    if stem in FORBIDDEN_STEMS or any(s in base_low for s in FORBIDDEN_SUBSTR_STEMS):
        errs.append(
            f"{scope}: forbidden BIO netlist/companion stem in tracked path `{rel}` "
            "(keep confidential files outside the repo and use BAOCHIP_BIO_NETLIST_DIR)"
        )
    if is_bio_guarded_path(rel) and (_PATH_CTRL_RE.search(rel) or any(seg != seg.strip() for seg in rel.split("/"))):
        errs.append(f"{scope}: `{rel}` has forbidden leading/trailing whitespace or control characters under Bio/")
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
        return [f"{scope}: forbidden non-regular git mode `{mode}` under Bio path `{rel}` (only 100644/100755 allowed)"]
    return []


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
        res = run_git("cat-file", "blob", sha)
        if res.returncode != 0:
            errs.append(f"{scope}: failed to read blob `{sha}` for `{PLACEHOLDER_REL}`: {res.stderr.decode('utf-8', 'replace').strip()}")
            return None, errs
        data = res.stdout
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


def batch_object_info(shas: list[str], cache: dict[str, tuple[str, int]]) -> list[str]:
    missing = sorted({s for s in shas if s not in cache})
    if not missing:
        return []
    res = run_git("cat-file", "--batch-check=%(objecttype) %(objectsize)", stdin_bytes=("\n".join(missing) + "\n").encode("ascii"))
    if res.returncode != 0:
        return [f"git cat-file --batch-check failed (rc={res.returncode}): {res.stderr.decode('utf-8', 'replace').strip()}"]
    lines = res.stdout.decode("ascii", errors="replace").splitlines()
    if len(lines) != len(missing):
        return [f"git cat-file --batch-check returned {len(lines)} lines for {len(missing)} objects"]
    errs: list[str] = []
    for sha, line in zip(missing, lines):
        parts = line.rsplit(" ", 1)
        if len(parts) != 2 or parts[0] not in ("blob", "tree", "commit", "tag") or not parts[1].isdigit():
            errs.append(f"git cat-file --batch-check invalid/missing object `{sha}`: `{line}`")
            continue
        cache[sha] = (parts[0], int(parts[1]))
    return errs


def collect_index_entries() -> tuple[list[tuple[str, str, str, str]], list[str]]:
    res = run_git("-c", "core.quotepath=false", "ls-files", "-s", "-z")
    if res.returncode != 0:
        return [], [f"git ls-files -s failed: {res.stderr.decode('utf-8', 'replace').strip()}"]
    entries: list[tuple[str, str, str, str]] = []
    for raw in res.stdout.split(b"\0"):
        if not raw:
            continue
        meta, sep, path_b = raw.partition(b"\t")
        parts = meta.decode("ascii", errors="replace").split() if sep else []
        if len(parts) < 3:
            return [], [f"git ls-files -s malformed entry: {raw!r}"]
        entries.append((parts[0], parts[1], parts[2], path_b.decode("utf-8", errors="surrogateescape")))
    return entries, []


def collect_tree_entries(tree_spec: str) -> tuple[list[tuple[str, str, str, int | None, str]], list[str]]:
    res = run_git("-c", "core.quotepath=false", "ls-tree", "-r", "-l", "-z", tree_spec)
    if res.returncode != 0:
        return [], [f"git ls-tree {tree_spec} failed: {res.stderr.decode('utf-8', 'replace').strip()}"]
    entries: list[tuple[str, str, str, int | None, str]] = []
    for raw in res.stdout.split(b"\0"):
        if not raw:
            continue
        meta, sep, path_b = raw.partition(b"\t")
        parts = meta.decode("ascii", errors="replace").split() if sep else []
        if len(parts) < 4:
            return [], [f"git ls-tree {tree_spec} malformed entry: {raw!r}"]
        mode, objtype, sha, sz_tok = parts[0], parts[1], parts[2], parts[3]
        if objtype == "blob":
            if not sz_tok.isdigit():
                return [], [f"git ls-tree {tree_spec} non-numeric blob size `{sz_tok}`"]
            size: int | None = int(sz_tok)
        else:
            size = None
        entries.append((mode, objtype, sha, size, path_b.decode("utf-8", errors="surrogateescape")))
    return entries, []


def _discover_branch_base(head_sha: str) -> tuple[str | None, str | None]:
    for cand in ("andreser/experimental/lqbewip", "origin/andreser/experimental/lqbewip", "@{upstream}"):
        cand_res = run_git("rev-parse", "--verify", f"{cand}^{{commit}}")
        if cand_res.returncode == 0:
            cand_sha = cand_res.stdout.decode("ascii", errors="replace").strip()
            if cand_sha != head_sha and run_git("merge-base", "--is-ancestor", head_sha, cand_sha).returncode != 0:
                return cand_sha, cand
    return None, None


def _wider_base(sha_a: str, lbl_a: str, sha_b: str, lbl_b: str) -> tuple[str | None, str]:
    if sha_a == sha_b or run_git("merge-base", "--is-ancestor", sha_a, sha_b).returncode == 0:
        return sha_a, lbl_a
    if run_git("merge-base", "--is-ancestor", sha_b, sha_a).returncode == 0:
        return sha_b, lbl_b
    mb = run_git("merge-base", sha_a, sha_b)
    mb_sha = mb.stdout.decode("ascii", errors="replace").strip() if mb.returncode == 0 else ""
    return (mb_sha, f"merge-base({lbl_a},{lbl_b})") if mb_sha else (None, f"disjoint({lbl_a},{lbl_b})")


def resolve_history_range() -> tuple[list[str] | None, str, list[str]]:
    head_res = run_git("rev-parse", "--verify", "HEAD^{commit}")
    if head_res.returncode != 0:
        return None, "no-head", ["HEAD does not resolve to a valid commit"]
    head_sha = head_res.stdout.decode("ascii", errors="replace").strip()

    if all_refs:
        if explicit_base:
            base_res = run_git("rev-parse", "--verify", f"{explicit_base}^{{commit}}")
            if base_res.returncode != 0:
                return None, f"bad-base({explicit_base})", [f"--base ref `{explicit_base}` does not resolve to a valid commit"]
            return ["--all", f"^{base_res.stdout.decode('ascii', 'replace').strip()}"], f"--all ^({explicit_base})", []
        return ["--all"], "--all", []

    disc_sha, disc_lbl = _discover_branch_base(head_sha)
    if explicit_base:
        base_res = run_git("rev-parse", "--verify", f"{explicit_base}^{{commit}}")
        if base_res.returncode != 0:
            return None, f"bad-base({explicit_base})", [f"--base ref `{explicit_base}` does not resolve to a valid commit"]
        base_sha = base_res.stdout.decode("ascii", errors="replace").strip()
        # `P0-4`: ALWAYS union explicit `--base` with discovered branch base (or `HEAD~20` / `HEAD`).
        if disc_sha is not None and disc_lbl is not None:
            chosen_sha, chosen_lbl = _wider_base(base_sha, explicit_base, disc_sha, disc_lbl)
            return ([f"{chosen_sha}..HEAD"], f"{chosen_lbl}..HEAD", []) if chosen_sha else (["HEAD"], f"HEAD({chosen_lbl})", [])
        h20 = run_git("rev-parse", "--verify", "HEAD~20^{commit}")
        if h20.returncode == 0:
            chosen_sha, chosen_lbl = _wider_base(base_sha, explicit_base, h20.stdout.decode("ascii", "replace").strip(), "HEAD~20")
            return ([f"{chosen_sha}..HEAD"], f"{chosen_lbl}..HEAD", []) if chosen_sha else (["HEAD"], f"HEAD({chosen_lbl})", [])
        return ["HEAD"], f"HEAD(widened-from:{explicit_base})", []

    if disc_sha is not None and disc_lbl is not None:
        return [f"{disc_sha}..HEAD"], f"{disc_lbl}..HEAD", []
    if run_git("rev-parse", "--verify", "HEAD~20^{commit}").returncode == 0:
        return ["HEAD~20..HEAD"], "HEAD~20..HEAD", []
    return ["HEAD"], "HEAD(all reachable)", []


def _check_plain_text_utf8(data: bytes) -> str | None:
    try:
        data.decode("utf-8")
    except UnicodeDecodeError:
        return "non-utf8 binary"
    if _BIN_CTRL_RE.search(data) is not None:
        return "nul-byte binary" if b"\x00" in data else "control-byte binary"
    return None


def _is_v7_tar_header(buf: bytes) -> bool:
    if len(buf) < 512 or not _V7_TAR_CHK_RE.match(buf[148:156]):
        return False
    try:
        stored = int(buf[148:156].rstrip(b"\x00 ").strip(), 8)
    except ValueError:
        return False
    return stored != 0 and (sum(buf[:148]) + 8 * 32 + sum(buf[156:512])) == stored


def _is_valid_lzma_alone_stream(buf: bytes) -> bool:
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
        return len(out) >= 256 * 1024 or (
            dec.eof
            and (
                (len(dec.unused_data) == 0 and len(out) >= 8)
                or len(out) >= 32
                or _match_confidential_content(out) is not None
            )
        )
    except Exception:
        return False


def _is_valid_bin_cpio(buf: bytes) -> bool:
    if len(buf) < 28 or buf[:2] not in (b"\xc7" + b"\x71", b"\x71" + b"\xc7"):
        return False
    nsz = struct.unpack("<H" if buf[0] == 0xC7 else ">H", buf[20:22])[0]
    return 2 <= nsz <= 4096 and 26 + nsz <= len(buf) and buf[26 + nsz - 1] == 0 and all(32 <= b < 127 for b in buf[26 : 26 + nsz - 1])


def _is_valid_lzw_z(buf: bytes) -> bool:
    if len(buf) < 6 or not buf.startswith(b"\x1f" + b"\x9d"):
        return False
    flags = buf[2]
    maxbits = flags & 0x1F
    if (flags & 0x60) != 0 or not (9 <= maxbits <= 16):
        return False
    block_mode = bool(flags & 0x80)
    bits, bitpos, nbits, next_code = 9, 0, (len(buf) - 3) * 8, 257 if block_mode else 256
    data_i = int.from_bytes(buf[3 : min(len(buf), 128)], "little")
    decoded = 0
    while bitpos + bits <= min(nbits, (min(len(buf), 128) - 3) * 8) and decoded < 32:
        code = (data_i >> bitpos) & ((1 << bits) - 1)
        bitpos += bits
        if block_mode and code == 256:
            bits, next_code = 9, 257
            continue
        if code > next_code:
            return False
        if decoded > 0 and next_code < (1 << maxbits):
            next_code += 1
            if next_code > (1 << bits) and bits < maxbits:
                bits += 1
        decoded += 1
    return decoded >= 6


def _detect_decoded_archive(data: bytes) -> str | None:
    """Layer-2 archive/compression/PNG detector for decoded payloads inside UTF-8 text files."""
    if not data:
        return None
    for magic, kind in _DEC_OFFSET0_MAGICS:
        if data.startswith(magic):
            return kind
    if _is_valid_bin_cpio(data):
        return "cpio-bin"
    if _is_valid_lzw_z(data):
        return "lzw-compress"
    if len(data) >= 265 and data[257:263] in (_TAR_USTAR0, _TAR_USTARSP):
        return "tar"
    if _is_v7_tar_header(data):
        return "tar-v7"
    if len(data) >= 513 and b"\x00" in data[: min(len(data), 4096)]:
        lim = min(len(data), 4096 + 156)
        for mt in _V7_TAR_CHK_EMB_RE.finditer(data, 149, lim):
            for off in range(max(1, mt.start() - 151), min(mt.start() - 147, len(data) - 511)):
                if _is_v7_tar_header(data[off : off + 512]):
                    return "tar-v7(embedded)"

    for m_emb in _DEC_EMB_RE.finditer(data):
        hit = m_emb.group(0)
        for magic, kind in _DEC_EMB_MAGICS:
            if hit == magic:
                return f"{kind}(embedded)"
        return "gzip(embedded)" if hit == _GZIP_DEFLATE else "bzip2(embedded)"

    if _ZIP_LFH in data and _ZIP_EOCD in data:
        return "zip(embedded)"
    if b"07070" in data:
        for m_c in _EMB_CPIO_RE.finditer(data):
            hdr, end = m_c.group(0), m_c.end()
            nsz = int(hdr[59:65], 8) if hdr.startswith(b"070707") else int(hdr[94:102], 16)
            if 1 <= nsz <= 4096 and end + nsz <= len(data) and data[end + nsz - 1] == 0:
                return "cpio(embedded)"

    if len(data) >= 6:
        for mz in _ZLIB_HDR_RE.finditer(data):
            pos = mz.start()
            if pos + 6 > len(data):
                continue
            if (data[pos + 1] & 0x20) == 0:
                try:
                    d = zlib.decompressobj()
                    out = d.decompress(data[pos:], 2 * 1024 * 1024)
                    if (d.eof and len(out) >= (4 if pos == 0 else 8)) or len(out) == 2 * 1024 * 1024:
                        return "zlib" if pos == 0 else "zlib(embedded)"
                except Exception:
                    pass
            elif pos + 10 <= len(data):
                try:
                    d_raw = zlib.decompressobj(-15)
                    out = d_raw.decompress(data[pos + 6 :], 2 * 1024 * 1024)
                    if len(out) == 2 * 1024 * 1024 or (
                        d_raw.eof and (_match_confidential_content(out) is not None or (len(out) >= 64 and _check_plain_text_utf8(out) is None))
                    ):
                        return "zlib-fdict" if pos == 0 else "zlib-fdict(embedded)"
                except zlib.error as zerr:
                    # Dynamic-Huffman preset-dict stream validates full Huffman trees before hitting dict back-ref.
                    if pos == 0 and len(data) >= 32 and (data[pos + 6] & 0x06) == 4 and "distance too far back" in str(zerr):
                        return "zlib-fdict"
                except Exception:
                    pass

    if len(data) >= 12:
        max_off = min(64, len(data) - 11) if len(data) >= 24 else 1
        for off in range(0, max_off):
            btype = data[off] & 0x06
            if btype == 6:
                continue
            if btype == 0:
                if off + 5 > len(data) or (data[off + 1] ^ data[off + 3]) != 0xFF or (data[off + 2] ^ data[off + 4]) != 0xFF:
                    continue
            try:
                d_raw = zlib.decompressobj(-15)
                o_raw = d_raw.decompress(data[off:], 2 * 1024 * 1024)
                if len(o_raw) == 2 * 1024 * 1024 or (
                    d_raw.eof
                    and (
                        _match_confidential_content(o_raw) is not None
                        or (
                            len(o_raw) >= (64 if off == 0 else 96)
                            and len(d_raw.unused_data) <= (8 if off == 0 else 0)
                            and len(set(o_raw)) >= 16
                            and _check_plain_text_utf8(o_raw) is None
                        )
                    )
                ):
                    return "raw-deflate" if off == 0 else "raw-deflate(embedded)"
            except Exception:
                pass

    if len(data) >= 18:
        for m_lz in _LZMA_HDR_RE.finditer(data):
            if _is_valid_lzma_alone_stream(data[m_lz.start() :]):
                return "lzma-alone" if m_lz.start() == 0 else "lzma-alone(embedded)"
    return None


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
    s = ln.lstrip(b" \t")
    while True:
        if s.startswith((b"//", b"--")):
            s = s[2:].lstrip(b" \t")
        elif s.startswith((b"#", b">")):
            s = s[1:].lstrip(b" \t")
        else:
            return s


def _is_plain_ident_token(tok: bytes) -> bool:
    return (not tok.translate(None, _PLAIN_ALPHA_UNDER)) and (tok.islower() or tok.isupper())


def _extract_encoded_payloads(data: bytes) -> tuple[list[tuple[str, bytes]], bool]:
    out: list[tuple[str, bytes]] = []
    depth_exceeded = False
    if len(data) < 16:
        return out, False

    # 1. UTF-16 & UTF-32 across ALL parities regardless of BOM/NUL ratio (`P0-7`, `P1-2`).
    has_utf_bom = any(b in data for b in (b"\xff\xfe\x00\x00", b"\x00\x00\xfe\xff", b"\xff\xfe", b"\xfe\xff"))
    has_nul = b"\x00" in data
    nul_cnt = data.count(b"\x00") if has_nul else 0
    do_u16 = has_utf_bom or (nul_cnt >= 8 and (_UTF16_HINT_RE.search(data) is not None or nul_cnt * 5 >= len(data)))
    do_u32 = has_utf_bom or (nul_cnt >= 12 and (_UTF32_HINT_RE.search(data) is not None or nul_cnt * 5 >= len(data) * 2))
    if do_u16 or do_u32:
        seen_utf: set[bytes] = set()
        for cond, stride, encs in ((do_u16, 2, ("utf-16-le", "utf-16-be")), (do_u32, 4, ("utf-32-le", "utf-32-be"))):
            if not cond:
                continue
            for off in range(stride):
                chunk = data[off : off + ((len(data) - off) // stride) * stride]
                if len(chunk) >= 16:
                    for enc in encs:
                        txt = chunk.decode(enc, errors="ignore").replace("\x00", "").encode("utf-8")
                        if txt and txt not in seen_utf:
                            seen_utf.add(txt)
                            out.append((enc, txt))

    # Skip all ASCII/text encoding scanners on pure binary buffers lacking any 16 B ASCII run.
    if _ASCII_RUN16_RE.search(data) is None:
        return out, False

    # 2. `\xHH`, `\uXXXX`/`\u{...}`, `\OOO`, `0x`/`0X`/`600'h` (incl. `_`), decimal arrays (`>=6`), `%HH` (`P1-2`).
    if b"\\" in data:
        if b"\\x" in data and data.count(b"\\x") >= 6:
            for m in _BSX_HEX_RE.finditer(data):
                try:
                    out.append(("hex-escape", bytes.fromhex(b"".join(_BSX_PAIR_RE.findall(m.group(0))).decode("ascii"))))
                except ValueError:
                    pass
        if b"\\u" in data and data.count(b"\\u") >= 6:
            for m in _UNI_ESC_RE.finditer(data):
                try:
                    chars = [chr(int((g1 or g2).decode("ascii"), 16)) for g1, g2 in _UNI_TOK_RE.findall(m.group(0))]
                    if chars:
                        out.append(("unicode-esc", "".join(chars).encode("utf-8", errors="ignore")))
                except Exception:
                    pass
        for m in _OCT_ESC_RE.finditer(data):
            try:
                bs = bytes(int(tok, 8) for tok in _OCT_TOK_RE.findall(m.group(0)) if int(tok, 8) <= 255)
                if bs:
                    out.append(("octal-esc", bs))
            except ValueError:
                pass

    if b"0x" in data or b"0X" in data or b"'h" in data or b"'H" in data:
        if data.count(b"0x") + data.count(b"0X") >= 6:
            for m in _ZEROX_ARR_RE.finditer(data):
                try:
                    vals = [int(t.strip().replace(b"_", b""), 16) for t in m.group(0).split(b",")]
                    if all(0 <= v <= 255 for v in vals):
                        out.append(("hex-array", bytes(vals)))
                except ValueError:
                    pass
        for m in _LONG_0X_HEX_RE.finditer(data):
            h = m.group(1).replace(b"_", b"")
            if len(h) >= 48:
                try:
                    out.append(("hex-literal", bytes.fromhex((b"0" + h if len(h) % 2 else h).decode("ascii"))))
                except ValueError:
                    pass

    if data.count(b",") >= 5 and _DEC_ARR_PRE_RE.search(data) is not None:
        for m in _DEC_ARR_RE.finditer(data):
            try:
                vals = [int(t.strip()) for t in m.group(0).split(b",")]
                if all(0 <= v <= 255 for v in vals):
                    out.append(("dec-array", bytes(vals)))
            except ValueError:
                pass

    if b"%" in data and data.count(b"%") >= 6:
        for m in _PCT_ESC_RE.finditer(data):
            if m.group(0).count(b"%") >= 6:
                try:
                    out.append(("url-pct", urllib.parse.unquote_to_bytes(m.group(0))))
                except Exception:
                    pass

    # 3. Framed Ascii85 `<~...~>` (`P1-14`).
    if b"<~" in data and b"~>" in data:
        for m in _A85_BLOCK_RE.finditer(data):
            try:
                out.append(("ascii85", base64.a85decode(m.group(1))))
            except Exception:
                pass

    b64_groups: list[list[bytes]] = []
    hex_groups: list[list[bytes]] = []
    b32_groups: list[list[bytes]] = []
    b85_groups: list[list[bytes]] = []
    a85_groups: list[list[bytes]] = []

    def _add_quoted_group(grp: list[bytes]) -> None:
        if len(grp) < 2:
            return
        j = b"".join(grp)
        if len(j) >= MIN_B64_BLOCK_LEN:
            b64_groups.append(list(grp))
        if len(j) >= MIN_HEX_BLOCK_LEN and not j.translate(None, _HEX_CHARS):
            hex_groups.append(list(grp))
        if len(j) >= 40 and not j.translate(None, _B32_CHARS):
            b32_groups.append(list(grp))

    # Collect quoted groups FIRST so large uniform base64 arrays (e.g. Stage1ImgData, Oracle _decH
    # with 86/92-char wrapped chunks) aren't redundantly re-decoded per-line by `_NONWS_36_RE`/`need_lines`.
    covered_toks: set[bytes] = set()
    if (b'"' in data or b"'" in data or b"`" in data) and _ADJ_QUOTED_PRE_RE.search(data) is not None:
        cur_q: list[bytes] = []
        last_end = -1
        for mq in _QUOTED_CHUNK_RE.finditer(data):
            if last_end >= 0 and (mq.start() - last_end) <= 64 and _QGAP_ALLOWED_RE.match(data[last_end : mq.start()]):
                cur_q.append(mq.group(2))
            else:
                if len(cur_q) >= 2 and b"=" not in b"".join(cur_q[:-1]):
                    L0 = len(cur_q[0])
                    if all(len(p) % 4 == 0 for p in cur_q[:-1]) or (len(cur_q) > 4 and L0 >= 40 and all(len(p) == L0 for p in cur_q[:-1])):
                        covered_toks.update(cur_q)
                _add_quoted_group(cur_q)
                cur_q = [mq.group(2)]
            last_end = mq.end()
        if len(cur_q) >= 2 and b"=" not in b"".join(cur_q[:-1]):
            L0 = len(cur_q[0])
            if all(len(p) % 4 == 0 for p in cur_q[:-1]) or (len(cur_q) > 4 and L0 >= 40 and all(len(p) == L0 for p in cur_q[:-1])):
                covered_toks.update(cur_q)
        _add_quoted_group(cur_q)

    if b"base64," in data:
        for m in _DATA_URI_B64_RE.finditer(data):
            b64_groups.append([m.group(1)])

    # Single-pass non-whitespace >=36-char token scan handling inline base64/hex/base32 AND bare
    # RFC 1924 base85 / bare ascii85 together (strips surrounding quote/comma delimiters first so
    # aligned quoted arrays like Oracle `_decH` / `Stage1ImgData` never false-trigger bare a85!).
    seen_85: set[bytes] = set()
    for m_nw in _NONWS_36_RE.finditer(data):
        raw_tok = m_nw.group(0)
        if raw_tok.strip(b"\"'`,;()[]{}") in covered_toks:
            continue
        for m in _INLINE_TOK_RE.finditer(raw_tok):
            tok = m.group(0)
            if tok in covered_toks:
                continue
            if not _is_plain_ident_token(tok):
                b64_groups.append([tok])
            if len(tok) >= MIN_HEX_BLOCK_LEN and not tok.translate(None, _HEX_CHARS):
                hex_groups.append([tok])
            if len(tok) >= 40 and not tok.translate(None, _B32_CHARS):
                b32_groups.append([tok])
        trimmed_tok = raw_tok.rstrip(b",;").strip(b"\"'")
        cand_85s = [trimmed_tok]
        if b"://" in trimmed_tok:
            cand_85s.append(trimmed_tok.split(b"://", 1)[1])
        for c85 in cand_85s:
            if (
                len(c85) >= 36
                and c85.translate(None, _B64_CHARS)
                and (_B85_PUNCT_RE.search(c85) is not None or _A85_PUNCT_RE.search(c85) is not None)
            ):
                for rx, try_b85 in ((_B85_BARE_RE, True), (_A85_BARE_RE, False)):
                    for m in rx.finditer(c85):
                        tok = m.group(0)
                        if tok in seen_85 or tok in covered_toks or not tok.translate(None, _B64_CHARS):
                            continue
                        if try_b85:
                            if not _B85_PUNCT_RE.search(tok):
                                continue
                        elif len(set(_A85_PUNCT_RE.findall(tok))) < 2:
                            continue
                        seen_85.add(tok)
                        if try_b85:
                            try:
                                d85 = base64.b85decode(tok)
                                if len(d85) >= 16:
                                    out.append(("base85", d85))
                            except Exception:
                                pass
                        if not tok.translate(None, _A85_CHARS):
                            try:
                                da = base64.a85decode(tok)
                                if len(da) >= 16:
                                    out.append(("ascii85-bare", da))
                            except Exception:
                                pass

    head_probe = b"\n" + data[:512]
    need_lines = (
        (_ML2_ANY_PRE_RE.search(head_probe) is not None)
        or (_ML2_ANY_PRE_RE.search(data) is not None)
        or (_ML_WRAP_PRE_RE.search(head_probe) is not None)
        or (_ML_WRAP_PRE_RE.search(data) is not None)
        or (_ML6_PRE_RE.search(head_probe) is not None)
        or (_ML6_PRE_RE.search(data) is not None)
        or (b":" in data and (_YAML_ML_PRE_RE.search(head_probe) is not None or _YAML_ML_PRE_RE.search(data) is not None))
        or (b" " in data and (
            _SPACED_B64_PRE_RE.search(head_probe) is not None
            or _SPACED_B64_PRE_RE.search(data) is not None
            or _SPACED_HEX_PRE_RE.search(head_probe) is not None
            or _SPACED_HEX_PRE_RE.search(data) is not None
            or _SPACED_HEX2_PRE_RE.search(head_probe) is not None
            or _SPACED_HEX2_PRE_RE.search(data) is not None
        ))
    )
    if need_lines:
        cur_b64: list[bytes] = []
        cur_hex: list[bytes] = []
        cur_b32: list[bytes] = []
        cur_b85: list[bytes] = []
        cur_a85: list[bytes] = []
        cur_shex: list[bytes] = []
        blank_hex_gap = 0

        def _flush(which: str = "all") -> None:
            nonlocal blank_hex_gap
            if which == "all" and not (cur_b64 or cur_hex or cur_b32 or cur_b85 or cur_a85 or cur_shex):
                return
            if which in ("all", "b64") and cur_b64:
                j64 = b"".join(cur_b64)
                if len(j64) >= MIN_B64_BLOCK_LEN and not _is_plain_ident_token(j64):
                    b64_groups.append(list(cur_b64))
                cur_b64.clear()
            if which in ("all", "hex") and cur_hex:
                if sum(len(x) for x in cur_hex) >= MIN_HEX_BLOCK_LEN:
                    hex_groups.append(list(cur_hex))
                cur_hex.clear()
                blank_hex_gap = 0
            if which in ("all", "b32") and cur_b32:
                if sum(len(x) for x in cur_b32) >= 40:
                    b32_groups.append(list(cur_b32))
                cur_b32.clear()
            if which in ("all", "b85") and cur_b85:
                j85 = b"".join(cur_b85)
                if len(j85) >= 36 and j85.translate(None, _B64_CHARS) and _B85_PUNCT_RE.search(j85) is not None:
                    b85_groups.append(list(cur_b85))
                cur_b85.clear()
            if which in ("all", "a85") and cur_a85:
                ja85 = b"".join(cur_a85)
                if len(ja85) >= 36 and ja85.translate(None, _B64_CHARS) and len(set(_A85_PUNCT_RE.findall(ja85))) >= 2:
                    a85_groups.append(list(cur_a85))
                cur_a85.clear()
            if which in ("all", "shex") and cur_shex:
                j = b"".join(cur_shex)
                if len(j) >= 12 and len(j) % 2 == 0:
                    try:
                        out.append(("spaced-hex", bytes.fromhex(j.decode("ascii"))))
                    except ValueError:
                        pass
                cur_shex.clear()

        for ln in data.splitlines():
            s_raw = ln.strip()
            if not s_raw:
                if cur_b64: _flush("b64")
                if cur_b32: _flush("b32")
                if cur_b85: _flush("b85")
                if cur_a85: _flush("a85")
                if cur_shex: _flush("shex")
                if cur_hex:
                    if blank_hex_gap == 0:
                        blank_hex_gap = 1
                    else:
                        _flush("hex")
                continue
            cand = _strip_comment_prefix(s_raw) if s_raw[0] in (35, 45, 47, 62) else s_raw
            if not cand or (cand[0] in (45, 96) and cand.startswith((b"-----", b"```"))):
                _flush(); continue
            if b":" in cand or b"=" in cand:
                cand = _YAML_KEY_PREFIX_RE.sub(b"", cand)
            if b"#" in cand or b"//" in cand or b"--" in cand:
                cand = _EOL_CMT_RE.sub(b"", cand)
            cand_s = cand.strip()
            sc = cand_s.strip(_LINE_TRIM)
            if not sc or (covered_toks and sc in covered_toks):
                _flush(); continue
            has_sp = b" " in sc or b"\t" in sc
            if has_sp:
                if len(sc) >= 5 and sc[2:3] in (b" ", b"\t") and _SPACED_HEX_LINE_RE.match(sc):
                    cur_shex.append(b"".join(sc.split()))
                    if cur_b64: _flush("b64")
                    if cur_hex: _flush("hex")
                    if cur_b32: _flush("b32")
                    if cur_b85: _flush("b85")
                    if cur_a85: _flush("a85")
                    continue
                if cur_shex: _flush("shex")
                if cur_b85: _flush("b85")
                if cur_a85: _flush("a85")
                if len(sc) >= 11 and _SPACED_B64_LINE_RE.match(sc):
                    sc = b"".join(sc.split())
                else:
                    if cur_b64: _flush("b64")
                    if cur_hex: _flush("hex")
                    if cur_b32: _flush("b32")
                    continue
            else:
                if cur_shex: _flush("shex")
                # Multi-line bare Base85 / Ascii85 accumulator (`-w 32` etc.; keeps `()[]{};` intact — `P0-1`).
                sc85 = cand_s.rstrip(b",").strip(b"\"'")
                if len(sc85) >= 4 and b" " not in sc85 and b"\t" not in sc85:
                    if not sc85.translate(None, _B85_CHARS):
                        cur_b85.append(sc85)
                    elif cur_b85:
                        _flush("b85")
                    if not sc85.translate(None, _A85_CHARS):
                        cur_a85.append(sc85)
                    elif cur_a85:
                        _flush("a85")
                else:
                    if cur_b85: _flush("b85")
                    if cur_a85: _flush("a85")
            if sc.translate(None, _B64_CHARS):
                if cur_b64: _flush("b64")
                if cur_hex: _flush("hex")
                if cur_b32: _flush("b32")
                continue
            if len(sc) >= MIN_B64_LINE_LEN or cur_b64:
                cur_b64.append(sc)
                if sc.endswith(b"="):
                    _flush("b64")
            if len(sc) >= MIN_B64_LINE_LEN and not sc.translate(None, _HEX_CHARS):
                cur_hex.append(sc); blank_hex_gap = 0
            elif cur_hex:
                _flush("hex")
            if len(sc) >= MIN_B64_LINE_LEN and not sc.translate(None, _B32_CHARS):
                cur_b32.append(sc)
                if sc.endswith(b"="):
                    _flush("b32")
            elif cur_b32:
                _flush("b32")
        _flush()

    def _group_variants(group: list[bytes], min_single: int, align: int = 4) -> list[bytes]:
        joined = b"".join(group)
        n = len(group)
        if n <= 1:
            return [joined]
        # Large uniform wrapped arrays (e.g. 400-line Stage1ImgData or 86-char Oracle `_decH`):
        # cover ALL distinct `mod align` phase residues with O(1) variants instead of O(n) dup decodes!
        if n > 4 and b"=" not in b"".join(group[:-1]) and len(joined) % align != 1:
            if all(len(p) % align == 0 for p in group[:-1]):
                return [joined]
            L0 = len(group[0])
            if L0 >= 40 and all(len(p) == L0 for p in group[:-1]):
                step = L0 % align
                period = align // (2 if (align == 4 and step == 2) else (4 if (align == 8 and step == 4) else (2 if (align == 8 and step in (2, 6)) else 1)))
                return [b"".join(group[k:]) for k in range(min(period, n))]
        vs = [joined]
        # Find first index where a uniform-width wrapped tail starts (beats >=4 arbitrary headers — `P0-1`).
        l_starts: set[int] = set(range(0, min(n if n <= 24 else 12, n)))
        if n >= 5:
            tail_len = len(group[-2])
            if tail_len >= 4:
                k = n - 2
                while k > 0 and len(group[k - 1]) == tail_len:
                    k -= 1
                if k > 0 and (n - k) >= 3:
                    for off in range(k, min(k + align, n)):
                        l_starts.add(off)
        for l_drop in sorted(l_starts):
            for r_drop in range(0, min(4, n - l_drop)):
                if l_drop or r_drop:
                    sub = group[l_drop : n - r_drop if r_drop else n]
                    if sub:
                        vs.append(b"".join(sub))
        vs.extend(p for p in group if len(p) >= min_single)
        return vs

    seen_b64: set[bytes] = set()
    for grp in b64_groups:
        for run in _group_variants(grp, MIN_B64_BLOCK_LEN):
            if len(run) < MIN_B64_BLOCK_LEN or run in seen_b64 or _is_plain_ident_token(run) or not run.translate(None, _HEX_CHARS):
                continue
            seen_b64.add(run)
            cur = run
            for depth in range(1, MAX_ENCODING_DEPTH + 1):
                dec = _decode_b64_chunk(cur, MIN_B64_BLOCK_LEN)
                if dec is None:
                    break
                out.append(("base64" if depth == 1 else f"base64(depth={depth})", dec))
                nxt = b"".join(dec.split())
                if len(nxt) >= MIN_B64_BLOCK_LEN and not _is_plain_ident_token(nxt) and not nxt.translate(None, _B64_CHARS):
                    if depth == MAX_ENCODING_DEPTH:
                        depth_exceeded = True
                    cur = nxt
                else:
                    break

    seen_hex: set[bytes] = set()
    for grp in hex_groups:
        for hrun in _group_variants(grp, MIN_HEX_BLOCK_LEN, align=2):
            if len(hrun) < MIN_HEX_BLOCK_LEN or len(hrun) % 2 != 0 or hrun in seen_hex:
                continue
            seen_hex.add(hrun)
            try:
                out.append(("hex", bytes.fromhex(hrun.decode("ascii"))))
            except ValueError:
                pass

    seen_b32: set[bytes] = set()
    for grp in b32_groups:
        for b32 in _group_variants(grp, 40, align=8):
            if len(b32) < 40 or b32 in seen_b32:
                continue
            seen_b32.add(b32)
            up = b32.upper()
            try:
                out.append(("base32", base64.b32decode(up + (b"=" * ((-len(up)) % 8)))))
            except Exception:
                pass

    # Multi-line bare Base85 / Ascii85 decoding (`-w 32` etc. — `P0-1`).
    for grp_list, lbl85, dec_fn, punct_rx, min_p in (
        (b85_groups, "base85", base64.b85decode, _B85_PUNCT_RE, 1),
        (a85_groups, "ascii85-bare", base64.a85decode, _A85_PUNCT_RE, 2),
    ):
        for grp in grp_list:
            for run85 in _group_variants(grp, 36, align=5):
                if len(run85) < 36 or run85 in seen_85 or not run85.translate(None, _B64_CHARS):
                    continue
                if len(set(punct_rx.findall(run85))) < min_p:
                    continue
                seen_85.add(run85)
                try:
                    dec85 = dec_fn(run85)
                    if len(dec85) >= 16:
                        out.append((lbl85, dec85))
                except Exception:
                    pass

    return out, depth_exceeded


def _has_gate_inst_candidate(data: bytes) -> bool:
    if b"(" not in data:
        return False
    if b"D" in data:
        for m in _GATE_D_PRE_RE.finditer(data):
            pos = m.start()
            if pos > 0 and (48 <= data[pos - 1] <= 57 or 65 <= data[pos - 1] <= 90):
                return True
    return any(tok in data for tok in _GATE_NOND_LITS)


def _match_confidential_content(data: bytes) -> bytes | None:
    m = CONFIDENTIAL_DIRECT_RE.search(data)
    if m is not None:
        return m.group(0)
    if b"module" in data or b"interface" in data:
        m2 = CONFIDENTIAL_MOD_RE.search(data)
        if m2 is not None:
            return m2.group(0)
    if _has_gate_inst_candidate(data):
        m3 = LEAN_MD_GATE_INST_RE.search(data)
        if m3 is not None:
            return m3.group(0)
    return None


def _emit(errs: list[str], contexts: list[Context], sha: str, msg: str) -> None:
    for _k, scope, rel in contexts:
        errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) {msg}")


def _scan_decoded_payload(enc_label: str, dec: bytes, sha: str, contexts: list[Context], rec_depth: int = 0) -> list[str]:
    errs: list[str] = []
    if not dec:
        return errs
    is_utf_text = enc_label.endswith(("utf-16-le", "utf-16-be", "utf-32-le", "utf-32-be"))
    if is_utf_text:
        dec_arch = "ar" if _ASCII_AR_MAGIC in dec else None
    else:
        dec_arch = _detect_decoded_archive(dec)
    if dec_arch is not None:
        _emit(errs, contexts, sha, f"{enc_label}-decodes to forbidden compressed/archive payload ({dec_arch})")
    dec_targets = CONFIDENTIAL_DIGESTS.get(len(dec))
    if dec_targets:
        dec_sha = hashlib.sha256(dec).hexdigest()
        dec_match = dec_targets.get(dec_sha)
        if dec_match is not None:
            _emit(errs, contexts, sha, f"{enc_label}-decodes to pinned confidential BIO artifact `{dec_match}` (sha256={dec_sha})")
    m_dec = _match_confidential_content(dec)
    if m_dec is not None:
        _emit(errs, contexts, sha, f"{enc_label}-decodes to confidential BIO netlist/cell marker `{m_dec.decode('ascii', 'replace')}`")

    # Cross-encoding recursion (`P0-7`, `P1-2`): skip random non-UTF-8 binary lacking UTF-16/32
    # hints/NUL density or any 16 B ASCII run, and FAIL CLOSED at MAX_CROSS_ENCODING_DEPTH!
    if not errs and len(dec) >= 16 and (
        any(b in dec for b in (b"\xff\xfe", b"\xfe\xff"))
        or (
            b"\x00" in dec
            and (
                dec.count(b"\x00") * 5 >= len(dec)
                or _UTF16_HINT_RE.search(dec) is not None
                or _UTF32_HINT_RE.search(dec) is not None
            )
        )
        or _ASCII_RUN16_RE.search(dec) is not None
    ):
        sub_encs, sub_over = _extract_encoded_payloads(dec)
        if sub_over:
            _emit(errs, contexts, sha, f"exceeds maximum nested encoding depth ({MAX_ENCODING_DEPTH}; fail-closed)")
        next_encs = [(lbl, sd) for lbl, sd in sub_encs if sd != dec]
        if next_encs:
            if rec_depth + 1 >= MAX_CROSS_ENCODING_DEPTH:
                _emit(errs, contexts, sha, f"exceeds maximum cross-encoding recursion depth ({MAX_CROSS_ENCODING_DEPTH}; fail-closed via `{enc_label}`)")
            else:
                for sub_lbl, sub_dec in next_encs:
                    errs.extend(_scan_decoded_payload(f"{enc_label}->{sub_lbl}", sub_dec, sha, contexts, rec_depth + 1))
    return errs


def _normalize_guard_verilog_lines(data: bytes) -> bytes:
    """Split on `\\n`/`;` and strip Python assignments & string prefixes (`rb`/`br`/`fr`/`rf`/`b`/`r`/`f`) (`P0-2`)."""
    expanded = data.replace(b"\\n", b"\n").replace(b"\\r", b"").replace(b";", b";\n")
    norm: list[bytes] = []
    for ln in expanded.splitlines():
        s = re.sub(rb"^[A-Za-z0-9_.\[\]]{1,64}[ \t]*=[ \t]*(?=[bBrRfF]{0,2}[\"'])", b"", ln.lstrip(b" \t"))
        while True:
            sl = s[:3].lower()
            if sl in (b'rb"', b"rb'", b'br"', b"br'", b'fr"', b"fr'", b'rf"', b"rf'"):
                s = s[3:].lstrip(b" \t")
            elif sl[:2] in (b'b"', b"b'", b'r"', b"r'", b'f"', b"f'"):
                s = s[2:].lstrip(b" \t")
            elif s[:1] in (b'"', b"'", b"(", b"[", b","):
                s = s[1:].lstrip(b" \t")
            else:
                break
        norm.append(s.rstrip(b" \t\"',;)]\\+"))
    return b"\n".join(norm) + b"\n"


def _scan_blob_data(sha: str, size: int, data: bytes, contexts: list[Context]) -> list[str]:
    errs: list[str] = []
    if size == 0:
        return errs

    bin_reason = _check_plain_text_utf8(data)
    need_sha = (
        (size in CONFIDENTIAL_DIGESTS)
        or (bin_reason is not None)
        or any(
            k == "path" and (r in PINNED_PUBLIC_WRAPPER_SHA256 or (r == GUARD_TEST_SCRIPT and sc.startswith("history(")))
            for k, sc, r in contexts
        )
    )
    digest_hex = hashlib.sha256(data).hexdigest() if need_sha else None

    targets = CONFIDENTIAL_DIGESTS.get(size)
    if targets and digest_hex is not None:
        matched_name = targets.get(digest_hex)
        if matched_name is not None:
            for _k, scope, rel in contexts:
                errs.append(
                    f"{scope}: blob `{sha[:12]}` at `{rel}` matches pinned confidential BIO artifact "
                    f"`{matched_name}` ({size} B, sha256={digest_hex}); NEVER commit confidential netlist or companion bytes under any filename"
                )

    # Default-deny non-UTF-8 / NUL / control-byte binary allowlist (`P0-5`, `P0-6`, `P1-13`).
    if bin_reason is not None:
        assert digest_hex is not None
        allow_name = ALLOWED_BINARY_BLOBS.get((size, digest_hex))
        for kind, scope, rel in contexts:
            if allow_name is not None and kind == "path":
                if is_bio_guarded_path(rel):
                    errs.append(
                        f"{scope}: `{rel}` (blob `{sha[:12]}`) is a forbidden binary blob under Bio/ "
                        f"({size} B); binary blobs are never permitted under Bio/ even if SHA-256-allowlisted"
                    )
                continue
            errs.append(
                f"{scope}: `{rel}` (blob `{sha[:12]}`) contains forbidden compressed/archive/binary "
                f"payload ({bin_reason}, {size} B); non-UTF-8/control-byte blobs are forbidden repo-wide unless SHA-256-allowlisted"
            )
        return errs

    if _ASCII_AR_MAGIC in data or data.startswith((b"070" + b"701", b"070" + b"702", b"070" + b"707")):
        akind = "ar" if _ASCII_AR_MAGIC in data else "cpio"
        _emit(errs, contexts, sha, f"contains forbidden compressed/archive payload ({akind}, {size} B); non-allowlisted archives are forbidden repo-wide")
        return errs

    # Encoded-payload inspection across ALL non-placeholder contexts (ZERO `<512 B` exemption on test script — `P0-10`).
    enc_contexts = [c for c in contexts if not (c[0] == "path" and c[2] == PLACEHOLDER_REL)]
    if enc_contexts:
        encs, depth_exceeded = _extract_encoded_payloads(data)
        if depth_exceeded:
            _emit(errs, enc_contexts, sha, f"exceeds maximum nested encoding depth ({MAX_ENCODING_DEPTH}; fail-closed)")
        for enc_lbl, dec in encs:
            errs.extend(_scan_decoded_payload(enc_lbl, dec, sha, enc_contexts, 0))

    # Partition by explicit `kind` (`P0-9` — never inspects sentinel prefixes on `rel`!).
    guard_ctxs: list[Context] = []
    commit_ctxs: list[Context] = []
    md_ctxs: list[Context] = []
    lean_ctxs: list[Context] = []
    other_ctxs: list[Context] = []
    for ctx in contexts:
        kind, _sc, rel = ctx
        if kind == "commit":
            commit_ctxs.append(ctx)
        elif kind in ("tag", "pathless_blob"):
            other_ctxs.append(ctx)
        elif rel == PLACEHOLDER_REL:
            continue
        elif rel in GUARD_SELF_SCRIPTS:
            guard_ctxs.append(ctx)
        elif PINNED_PUBLIC_WRAPPER_SHA256.get(rel) == digest_hex and digest_hex is not None:
            continue
        elif rel.lower().endswith(".md"):
            md_ctxs.append(ctx)
        elif rel.lower().endswith(".lean"):
            lean_ctxs.append(ctx)
        else:
            other_ctxs.append(ctx)

    if guard_ctxs:
        if size > GUARD_SCRIPT_MAX_BYTES:
            for _k, scope, rel in guard_ctxs:
                errs.append(f"{scope}: `{rel}` is {size} B (> {GUARD_SCRIPT_MAX_BYTES} B guard-script cap)")
        norm_data = _normalize_guard_verilog_lines(data)
        has_mod_kw = b"module" in norm_data or b"interface" in norm_data
        mod_cnt = (
            max(len(LEAN_MD_MODULE_HDR_RE.findall(data)), len(GUARD_ANY_MOD_HDR_RE.findall(norm_data)))
            if has_mod_kw
            else 0
        )
        g_cnt = len(LEAN_MD_GATE_INST_RE.findall(data)) if _has_gate_inst_candidate(data) else 0
        big_vblk = bool(has_mod_kw and (GUARD_BIG_VERILOG_BLOCK_RE.search(data) or GUARD_BIG_VERILOG_BLOCK_RE.search(norm_data)))
        vdecl_cnt = len(GUARD_VERILOG_DECL_LINE_RE.findall(norm_data))
        for _k, scope, rel in guard_ctxs:
            if (
                rel == GUARD_TEST_SCRIPT
                and scope.startswith("history(")
                and digest_hex is not None
                and (size, digest_hex) in PINNED_HISTORICAL_GUARD_TEST_SHA256
            ):
                continue
            max_m = 0 if rel == GUARD_CHECK_SCRIPT else GUARD_TEST_MAX_MOD_HDRS
            max_g = 0 if rel == GUARD_CHECK_SCRIPT else GUARD_TEST_MAX_GATE_INSTS
            max_d = 0 if rel == GUARD_CHECK_SCRIPT else GUARD_TEST_MAX_VERILOG_DECL_LINES
            max_c = 0 if rel == GUARD_CHECK_SCRIPT else GUARD_TEST_MAX_COMBINED_DECL_GATE
            if big_vblk:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) contains a behavioral Verilog block (>= 3 declaration/statement lines)")
            if mod_cnt > max_m:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {mod_cnt} Verilog module/interface headers (> {max_m} guard-script cap)")
            if g_cnt > max_g:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {g_cnt} gate-level stdcell instantiations (> {max_g} guard-script cap)")
            if vdecl_cnt > max_d:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {vdecl_cnt} Verilog declaration/statement lines (> {max_d} guard-script cap)")
            if (vdecl_cnt + g_cnt) > max_c:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {vdecl_cnt + g_cnt} combined Verilog decl+gate lines (> {max_c} guard-script cap)")

    if commit_ctxs:
        if size > COMMIT_MSG_MAX_BYTES:
            for _k, scope, rel in commit_ctxs:
                errs.append(f"{scope}: `{rel}` commit object is {size} B (> {COMMIT_MSG_MAX_BYTES} B limit)")
        _, _, body = data.partition(b"\n\n")
        if body and len(body) in CONFIDENTIAL_DIGESTS:
            bsha = hashlib.sha256(body).hexdigest()
            bmatch = CONFIDENTIAL_DIGESTS[len(body)].get(bsha)
            if bmatch is not None:
                for _k, scope, rel in commit_ctxs:
                    errs.append(f"{scope}: `{rel}` commit message matches pinned confidential BIO artifact `{bmatch}` (sha256={bsha})")
        c_reason: str | None = None
        if b"Generated by Yosys" in data:
            c_reason = "contains `Generated by Yosys` banner"
        elif b"module" in data or b"interface" in data:
            m_ch = LEAN_MD_MODULE_HDR_RE.search(data)
            if m_ch is not None:
                c_reason = f"contains Verilog module header (`{m_ch.group(0).strip().decode('ascii', 'replace')}`)"
        if c_reason is None and _has_gate_inst_candidate(data):
            m_cg = LEAN_MD_GATE_INST_RE.search(data)
            if m_cg is not None:
                c_reason = f"contains gate-level stdcell instantiation (`{m_cg.group(0).strip().decode('ascii', 'replace')}`)"
        if c_reason is not None:
            for _k, scope, rel in commit_ctxs:
                errs.append(f"{scope}: `{rel}` {c_reason}")

    if other_ctxs:
        m_txt = _match_confidential_content(data)
        if m_txt is not None:
            _emit(errs, other_ctxs, sha, f"matches confidential BIO netlist/cell marker `{m_txt.decode('ascii', 'replace')}`")

    if md_ctxs or lean_ctxs:
        mod_reason: str | None = None
        if b"module" in data or b"interface" in data:
            m_hdr = LEAN_MD_MODULE_HDR_RE.search(data)
            if m_hdr is not None:
                mod_reason = f"contains Verilog module declaration (`{m_hdr.group(0).strip().decode('ascii', 'replace')}`)"
            elif b"Generated by Yosys" in data and ANY_VERILOG_MOD_HDR_RE.search(data) is not None:
                mod_reason = "contains Yosys-generated Verilog dump (`Generated by Yosys` + module)"
        md_yosys_only = mod_reason is None and bool(md_ctxs) and re.search(rb"/\*\s*Generated by Yosys\b", data) is not None
        gate_count = len(LEAN_MD_GATE_INST_RE.findall(data)) if (mod_reason is None and _has_gate_inst_candidate(data)) else 0
        for _k, scope, rel in md_ctxs:
            if mod_reason is not None:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) {mod_reason}")
            elif md_yosys_only:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) contains `/* Generated by Yosys` banner in Markdown")
            elif gate_count >= MD_MAX_GATE_INSTS:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {gate_count} gate-level stdcell instantiation(s) in Markdown (>= {MD_MAX_GATE_INSTS} threshold)")
        for _k, scope, rel in lean_ctxs:
            if mod_reason is not None:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) {mod_reason}")
            elif gate_count >= LEAN_MAX_GATE_INSTS:
                errs.append(f"{scope}: `{rel}` (blob `{sha[:12]}`) contains {gate_count} gate-level stdcell instantiations in Lean (>= {LEAN_MAX_GATE_INSTS} threshold)")
    return errs


def _blob_cache_key(sha: str, otype: str, size: int, contexts: list[Context]) -> str | None:
    if extra_digest_args or size in ALLOWED_BINARY_SIZES:
        return None
    if otype == "commit":
        return "commit:" + sha if all(k == "commit" for k, _sc, _r in contexts) else None
    if otype != "blob":
        return None
    modes: set[str] = set()
    for kind, _sc, rel in contexts:
        if kind != "path" or rel in GUARD_TEXT_REGEX_ALLOWLIST or rel in PINNED_PUBLIC_WRAPPER_SHA256:
            return None
        low = rel.lower()
        modes.add("md" if low.endswith(".md") else ("lean" if low.endswith(".lean") else "other"))
    return ("+".join(sorted(modes)) + ":" + sha) if modes else None


def _dir_is_safe_owned(d: Path) -> bool:
    try:
        st = os.lstat(d)
    except OSError:
        return False
    return stat.S_ISDIR(st.st_mode) and st.st_uid == os.getuid() and (st.st_mode & 0o022) == 0


def _load_clean_blob_cache(script_key: str) -> tuple[Path | None, set[str]]:
    if os.environ.get("LEANQBE_NO_SCAN_CACHE") == "1" or extra_digest_args:
        return None, set()
    cache_home = Path(os.environ.get("XDG_CACHE_HOME") or (Path.home() / ".cache"))
    cache_dir = cache_home / "lean-qbe"
    cache_path = cache_dir / "bio_guard_scan_v4.json"
    if cache_home.is_symlink() or cache_dir.is_symlink() or (cache_dir.exists() and not _dir_is_safe_owned(cache_dir)):
        return None, set()
    if not cache_path.exists() and not cache_path.is_symlink():
        return cache_path, set()
    try:
        fd = os.open(str(cache_path), os.O_RDONLY | os.O_NOFOLLOW | getattr(os, "O_NONBLOCK", 0))
    except OSError:
        return None, set()
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or st.st_uid != os.getuid() or (st.st_mode & 0o022) != 0 or st.st_size > CACHE_MAX_BYTES:
            return None, set()
        with os.fdopen(fd, "r", encoding="utf-8") as fh:
            fd = -1
            raw_txt = fh.read(CACHE_MAX_BYTES + 1)
        if len(raw_txt) > CACHE_MAX_BYTES:
            return cache_path, set()
        loaded = json.loads(raw_txt)
        if isinstance(loaded, dict) and loaded.get("script_key") == script_key and isinstance(loaded.get("clean_blobs"), list):
            return cache_path, {x for x in loaded["clean_blobs"] if isinstance(x, str)}
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError, RecursionError):
        return cache_path, set()
    finally:
        if fd >= 0:
            os.close(fd)
    return cache_path, set()


def _save_clean_blob_cache(cache_path: Path | None, script_key: str, clean: set[str]) -> None:
    if cache_path is None:
        return
    cache_dir = cache_path.parent
    created_tmp: Path | None = None
    try:
        if cache_dir.is_symlink() or cache_dir.parent.is_symlink():
            return
        if not cache_dir.exists():
            cache_dir.parent.mkdir(parents=True, exist_ok=True)
            os.mkdir(cache_dir, 0o700)
            os.chmod(cache_dir, 0o700)
        if not _dir_is_safe_owned(cache_dir) or cache_path.is_symlink():
            return
        items = sorted(clean)[-100000:]
        cand_tmp = cache_path.with_name(f"{cache_path.name}.tmp.{os.getpid()}.{secrets.token_hex(4)}")
        fd = os.open(str(cand_tmp), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        created_tmp = cand_tmp
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fd = -1
                fh.write(json.dumps({"script_key": script_key, "clean_blobs": items}, separators=(",", ":")))
        finally:
            if fd >= 0:
                os.close(fd)
        os.replace(created_tmp, cache_path)
        created_tmp = None
    except OSError:
        pass
    finally:
        if created_tmp is not None:
            try:
                created_tmp.unlink(missing_ok=True)
            except OSError:
                pass


def _scan_shard_items(
    items: list[tuple[str, str | None, str, int, list[Context]]],
) -> tuple[list[str], list[str]]:
    if not items:
        return [], []
    payload = ("\n".join(sha for sha, *_ in items) + "\n").encode("ascii")
    proc = subprocess.Popen(["git", "-C", str(root), "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert proc.stdin is not None and proc.stdout is not None and proc.stderr is not None
    write_err: list[str] = []

    def _writer() -> None:
        try:
            proc.stdin.write(payload); proc.stdin.close()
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
                early_abort = True; break
            hdr_s = hdr.decode("ascii", errors="replace").strip()
            parts = hdr_s.split()
            if len(parts) != 3 or parts[0] != sha or parts[1] != want_otype or not parts[2].isdigit():
                errs.append(f"git cat-file --batch invalid/missing {want_otype} `{sha}`: `{hdr_s}`")
                early_abort = True; break
            obj_sz = int(parts[2])
            data = proc.stdout.read(obj_sz)
            nl = proc.stdout.read(1)
            if len(data) != obj_sz or nl != b"\n":
                errs.append(f"git cat-file --batch short read on {want_otype} `{sha}` ({len(data)}/{obj_sz})")
                early_abort = True; break
            if expected_sz >= 0 and obj_sz != expected_sz:
                errs.append(f"git cat-file --batch size mismatch for {want_otype} `{sha}` (got {obj_sz} B, expected {expected_sz} B)")
                continue
            obj_errs = _scan_blob_data(sha, obj_sz, data, contexts)
            if obj_errs:
                errs.extend(obj_errs)
            elif ckey is not None:
                newly_clean.append(ckey)
    finally:
        if early_abort:
            for fn in (proc.terminate, proc.stdout.close):
                try:
                    fn()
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
            proc.kill(); rc = proc.wait()

    if not early_abort:
        if write_err:
            errs.append(f"git cat-file --batch stdin error: {write_err[0]}")
        if rc != 0:
            errs.append(f"git cat-file --batch failed (rc={rc}): {stderr_b.decode('utf-8', 'replace').strip()}")
    return errs, newly_clean


def batch_scan_queued_objects(scan_queue: dict[str, tuple[str, int, list[Context]]]) -> tuple[list[str], int]:
    """Stream uncached queued objects via `git cat-file --batch` (`min(10, cpu_count)` forked shards for >= 2,000 objects)."""
    if not scan_queue:
        return [], 0
    script_key = (
        hashlib.sha256(script_self.read_bytes()).hexdigest()
        if script_self.is_file() and (root / "scripts" / "check_bio_netlist_placeholder.sh").is_file()
        else ""
    )
    cache_path, clean_cache = _load_clean_blob_cache(script_key) if script_key else (None, set())
    to_scan: list[tuple[str, str | None, str, int, list[Context]]] = []
    for sha, (otype, sz, contexts) in scan_queue.items():
        if otype not in ("blob", "commit") or sz in CONFIDENTIAL_DIGESTS:
            to_scan.append((sha, None, otype, sz, contexts))
            continue
        ckey = _blob_cache_key(sha, otype, sz, contexts)
        if ckey is not None and ckey in clean_cache:
            continue
        to_scan.append((sha, ckey, otype, sz, contexts))
    if not to_scan:
        return [], 0

    errs: list[str] = []
    newly_clean: list[str] = []
    max_w = 16 if len(to_scan) >= 15000 else 12
    n_workers = min(max_w, os.cpu_count() or 1) if (len(to_scan) >= 2000 and hasattr(os, "fork")) else 1
    if n_workers > 1:
        # Greedy LPT byte-weight bin-packing so multi-MB files (xed) never stack onto one shard.
        to_scan.sort(key=lambda x: -x[3])
        shards: list[list[tuple[str, str | None, str, int, list[Context]]]] = [[] for _ in range(n_workers)]
        weights = [0] * n_workers
        for item in to_scan:
            idx = min(range(n_workers), key=weights.__getitem__)
            shards[idx].append(item)
            weights[idx] += max(item[3], 1024)
        shards = [s for s in shards if s]
        try:
            with ProcessPoolExecutor(max_workers=len(shards), mp_context=multiprocessing.get_context("fork")) as pool:
                for s_errs, s_clean in pool.map(_scan_shard_items, shards):
                    errs.extend(s_errs); newly_clean.extend(s_clean)
        except Exception as exc:
            errs.append(f"parallel blob-scan worker failed (fail-closed): {exc}")
    else:
        errs, newly_clean = _scan_shard_items(to_scan)

    if not errs and newly_clean and cache_path is not None and script_key:
        clean_cache.update(newly_clean)
        _save_clean_blob_cache(cache_path, script_key, clean_cache)
    return errs, len(to_scan)


errors: list[str] = []
obj_info: dict[str, tuple[str, int]] = {}
blob_cache: dict[str, bytes] = {}
scan_queue: dict[str, tuple[str, int, list[Context]]] = {}


def queue_obj_scan(kind: str, scope: str, rel: str, sha: str, otype: str, size: int) -> None:
    entry = scan_queue.get(sha)
    if entry is None:
        scan_queue[sha] = (otype, size, [(kind, scope, rel)])
    else:
        entry[2].append((kind, scope, rel))


def _record_path_blob(scope: str, rel: str, mode: str | None, sha: str, size: int | None, hist_note: bool = False) -> None:
    errors.extend(check_forbidden_path(scope, rel))
    if mode is not None:
        errors.extend(check_bio_mode(scope, mode, rel))
        if rel == PLACEHOLDER_REL:
            _, ph_errs = validate_canonical_placeholder(scope, mode, sha, blob_cache)
            errors.extend(ph_errs)
    elif rel == PLACEHOLDER_REL:
        _, ph_errs = validate_canonical_placeholder(scope, "100644", sha, blob_cache)
        errors.extend(ph_errs)
    if mode == "160000" or size is None:
        return
    if is_bio_guarded_path(rel) and size > BIO_MAX_TRACKED_BYTES:
        tail = "; commit-then-revert leak blocked" if hist_note else " under Bio/ or tier1/Bao1xBioNetlist/"
        errors.append(f"{scope}: blob `{sha[:12]}` at `{rel}` is {size} B (> {BIO_MAX_TRACKED_BYTES} B 1 MiB limit{tail})")
    queue_obj_scan("path", scope, rel, sha, "blob", size)


head_entries, head_ls_errs = collect_tree_entries("HEAD")
errors.extend(head_ls_errs)
idx_entries, idx_ls_errs = collect_index_entries()
errors.extend(idx_ls_errs)
for _m, objtype, sha, size, _rel in head_entries:
    if objtype == "blob" and size is not None:
        obj_info[sha] = ("blob", size)
errors.extend(batch_object_info([sha for mode, sha, _st, _r in idx_entries if mode != "160000"], obj_info))

# 1. Validate canonical placeholder in HEAD and index.
head_ph = [(m, ot, s) for m, ot, s, _sz, r in head_entries if r == PLACEHOLDER_REL]
if len(head_ph) != 1:
    errors.append(f"HEAD: missing or non-unique placeholder at `{PLACEHOLDER_REL}` (found {len(head_ph)})")
elif head_ph[0][1] != "blob":
    errors.append(f"HEAD: `{PLACEHOLDER_REL}` has object type `{head_ph[0][1]}` (expected `blob`)")
else:
    errors.extend(validate_canonical_placeholder("HEAD", head_ph[0][0], head_ph[0][2], blob_cache)[1])

idx_blob: bytes | None = None
idx_ph = [(m, s, stg) for m, s, stg, r in idx_entries if r == PLACEHOLDER_REL]
if len(idx_ph) != 1:
    errors.append(f"index: missing or conflicted placeholder at `{PLACEHOLDER_REL}` (found {len(idx_ph)} entries)")
else:
    if idx_ph[0][2] != "0":
        errors.append(f"index: `{PLACEHOLDER_REL}` is in unmerged conflict stage `{idx_ph[0][2]}`")
    idx_blob, ph_errs = validate_canonical_placeholder("index", idx_ph[0][0], idx_ph[0][1], blob_cache)
    errors.extend(ph_errs)

# 2. Validate ALL HEAD entries.
for mode, objtype, sha, size, rel in head_entries:
    if is_bio_guarded_path(rel) and objtype == "blob" and size is None:
        errors.append(f"HEAD: missing blob size for Bio path `{rel}` (fail-closed)")
    _record_path_blob("HEAD", rel, mode, sha, size if objtype == "blob" else None)

# 3. Validate ALL index entries.
bio_idx_count = 0
for mode, sha, _stage, rel in idx_entries:
    if mode == "160000":
        _record_path_blob("index", rel, mode, sha, None)
        continue
    info = obj_info.get(sha)
    if info is None or info[0] != "blob":
        errors.extend(check_forbidden_path("index", rel))
        errors.extend(check_bio_mode("index", mode, rel))
        errors.append(f"index: fail-closed missing or non-blob object `{sha}` for `{rel}` (got {info!r})")
        continue
    if is_bio_guarded_path(rel):
        bio_idx_count += 1
    _record_path_blob("index", rel, mode, sha, info[1])

# 4. Scan commit/tag/tree/blob history (`P0-4`, `P0-9`, `P1-15`).
hist_args, hist_desc, range_errs = resolve_history_range()
errors.extend(range_errs)
hist_blobs_checked = 0
if hist_args is not None:
    scope_h = f"history({hist_desc})"
    extra_revlist_refs: list[str] = []
    extra_log_refs: list[str] = []
    tree_refs_to_inspect: list[tuple[str, str]] = []
    fer_cmd = ["for-each-ref", "--format=%(objecttype)\t%(objectname)\t%(*objecttype)\t%(*objectname)\t%(refname)"]
    if not all_refs:
        fer_cmd.extend(["refs/notes", "refs/stash", "refs/tags"])
    fer_res = run_git(*fer_cmd)
    if fer_res.returncode != 0:
        errors.append(f"{scope_h}: git for-each-ref failed: {fer_res.stderr.decode('utf-8', 'replace').strip()}")
    else:
        for rln in fer_res.stdout.decode("utf-8", errors="surrogateescape").splitlines():
            parts = rln.split("\t")
            if len(parts) < 5 or not parts[4]:
                continue
            r_ot, r_sha, p_ot, p_sha, refname = parts[:5]
            tree_sha = r_sha if r_ot == "tree" else (p_sha if p_ot == "tree" else "")
            if tree_sha:
                tree_refs_to_inspect.append((refname, tree_sha))
            if not all_refs:
                extra_revlist_refs.append(refname)
                if r_ot == "commit" or p_ot == "commit":
                    extra_log_refs.append(refname)

    # 4a. Object-graph scan (`git rev-list --objects`), typed `kind` (`P0-9`).
    rl_res = run_git("rev-list", "--objects", *hist_args, *extra_revlist_refs)
    if rl_res.returncode != 0:
        errors.append(f"{scope_h}: git rev-list --objects failed: {rl_res.stderr.decode('utf-8', 'replace').strip()}")
    else:
        hist_objs: list[tuple[str, str, bool]] = []
        for raw_ln in rl_res.stdout.split(b"\n"):
            if not raw_ln:
                continue
            sha_b, sep, path_b = raw_ln.partition(b" ")
            sha = sha_b.decode("ascii", errors="replace")
            if sha:
                has_path = bool(sep and path_b)
                hist_objs.append((sha, path_b.decode("utf-8", errors="surrogateescape") if has_path else PATHLESS_BLOB_LABEL, has_path))
        errors.extend(batch_object_info([s for s, _, _ in hist_objs], obj_info))
        for sha, rel, has_path in hist_objs:
            info = obj_info.get(sha)
            if info is None:
                errors.append(f"{scope_h}: fail-closed missing object info for `{sha}` (`{rel}`)")
                continue
            otype, sz = info
            if otype == "tag":
                queue_obj_scan("tag", scope_h, f"<annotated-tag:{rel}>", sha, "tag", sz)
            elif otype == "commit":
                queue_obj_scan("commit", scope_h, f"<commit:{sha[:12]}>", sha, "commit", sz)
            elif otype == "blob":
                hist_blobs_checked += 1
                if has_path:
                    _record_path_blob(scope_h, rel, None, sha, sz, hist_note=True)
                else:
                    queue_obj_scan("pathless_blob", scope_h, PATHLESS_BLOB_LABEL, sha, "blob", sz)

    # 4b. Mode & per-path delta scan (`git log -m --root --raw -z`).
    raw_res = run_git("-c", "core.quotepath=false", "log", "-m", "--root", "--format=", "--raw", "-z", "--no-abbrev", "--no-renames", *hist_args, *extra_log_refs)
    if raw_res.returncode != 0:
        errors.append(f"{scope_h}: git log --raw failed: {raw_res.stderr.decode('utf-8', 'replace').strip()}")
    else:
        toks = raw_res.stdout.split(b"\0")
        i, raw_entries, seen_raw = 0, [], set()
        while i < len(toks):
            tok = toks[i]; i += 1
            if not tok:
                continue
            tok_s = tok.lstrip(b"\n").decode("ascii", errors="replace")
            if not tok_s.startswith(":"):
                continue
            if i >= len(toks):
                errors.append(f"{scope_h}: malformed git log --raw trailing header"); break
            rel = toks[i].decode("utf-8", errors="surrogateescape"); i += 1
            parts = tok_s[1:].split()
            if len(parts) < 5:
                errors.append(f"{scope_h}: malformed git log --raw header `{tok_s}`"); continue
            new_mode, new_sha, status = parts[1], parts[3], parts[4]
            if status == "D" or new_mode == "000000":
                continue
            key = (new_mode, new_sha, rel)
            if key not in seen_raw:
                seen_raw.add(key); raw_entries.append(key)
        errors.extend(batch_object_info([s for m, s, _ in raw_entries if m != "160000"], obj_info))
        for new_mode, new_sha, rel in raw_entries:
            if new_mode == "160000":
                _record_path_blob(scope_h, rel, new_mode, new_sha, None, hist_note=True)
                continue
            info = obj_info.get(new_sha)
            if info is None or info[0] != "blob":
                errors.extend(check_forbidden_path(scope_h, rel))
                errors.extend(check_bio_mode(scope_h, new_mode, rel))
                errors.append(f"{scope_h}: fail-closed missing or non-blob object `{new_sha}` for `{rel}` (got {info!r})")
                continue
            _record_path_blob(scope_h, rel, new_mode, new_sha, info[1], hist_note=True)

    # 4c. Inspect tree-peeling refs (`tag -> tree`, `refs/notes/* -> tree`) in BOTH default & `--all-refs` (`P1-15`).
    for refname, tree_sha in tree_refs_to_inspect:
        t_entries, t_errs = collect_tree_entries(tree_sha)
        errors.extend(t_errs)
        t_scope = f"{scope_h}:tree-ref({refname})"
        for t_mode, t_ot, t_sha, t_sz, t_rel in t_entries:
            _record_path_blob(t_scope, t_rel, t_mode, t_sha, t_sz if t_ot == "blob" else None)

scan_errs, scanned_live = batch_scan_queued_objects(scan_queue)
errors.extend(scan_errs)

if errors:
    deduped = list(dict.fromkeys(errors))
    print("FAIL: BIO netlist placeholder & confidentiality guard rejected repository state:", file=sys.stderr)
    for err in deduped[:40]:
        print(f"  {err}", file=sys.stderr)
    if len(deduped) > 40:
        print(f"  ... ({len(deduped) - 40} more errors omitted)", file=sys.stderr)
    sys.exit(1)

wt_path = root / PLACEHOLDER_REL
if idx_blob is not None:
    if wt_path.is_symlink():
        print(f"WARNING: working-tree `{PLACEHOLDER_REL}` is a symlink (index has canonical {len(idx_blob)} B placeholder). Do NOT stage symlinks; prefer `export BAOCHIP_BIO_NETLIST_DIR=<dir>`.", file=sys.stderr)
    elif not wt_path.is_file():
        print(f"WARNING: working-tree `{PLACEHOLDER_REL}` is missing (index has {len(idx_blob)} B placeholder). Do NOT stage deletions or a real netlist; prefer `export BAOCHIP_BIO_NETLIST_DIR=<dir>`.", file=sys.stderr)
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
                    f"  Prefer `export BAOCHIP_BIO_NETLIST_DIR=<dir>` and restore the placeholder with `git checkout -- {PLACEHOLDER_REL}`.",
                    file=sys.stderr,
                )

print(
    f"check_bio_netlist_placeholder: OK "
    f"(placeholder={len(idx_blob or b'')} B mode=100644 sha256={PLACEHOLDER_CANONICAL_SHA256[:12]}... "
    f"in HEAD & index, bio_tracked={bio_idx_count}, history={hist_desc}:{hist_blobs_checked} blobs, "
    f"scanned={scanned_live}/{len(scan_queue)} objects, 0 forbidden companions/digests)"
)
PY
