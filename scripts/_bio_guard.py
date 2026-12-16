#!/usr/bin/env python3
r"""Fail-closed confidentiality guard for the Baochip-1x BIO netlist placeholder.

Factored out of `scripts/check_bio_netlist_placeholder.sh` (Audit R103 Part B #4) with a
single-pass `O(N)` comment-stripping token accumulator closing R103 `P0-3`:
  1. Canonical 293 B placeholder (mode 100644, exact SHA-256) at PLACEHOLDER_REL.
  2. History range: explicit `--base` ALWAYS unions with discovered branch base
     (`andreser/experimental/lqbewip`, `origin/...`, `@{upstream}`, or `HEAD~20`/`HEAD`);
     default mode also scans `refs/notes/*`, `refs/stash`, & `refs/tags/*` incl. tree-refs.
  3. Typed contexts (`kind in {"path","pathless_blob","commit","tag"}`) eliminate sentinel
     path spoofing; commits (`<= 64 KiB`) and tags are scanned fail-closed.
  4. Allowlist-only `Bio/Netlist/`, whitespace/control path ban under `Bio/`, forbidden
     EDA/archive extensions, 5-stem ban, 120000/160000 mode ban, and 1 MiB Bio cap.
  5. Default-deny non-UTF-8/NUL/control binary SHA-256 allowlist (`ALLOWED_BINARY_BLOBS`,
     5 audited SerDes doc PNGs; NEVER allowed under `Bio/`), ASCII `ar`/`cpio` ban, and
     Layer-2 decoded archive/compression scan (incl. raw-deflate up to 4 KiB offset & trailers).
  6. Single-pass `O(N)` comment-stripping token accumulator (`P0-3`): strips EOL `#`/`//`/`--`
     comments once per line, accumulates wrapped Base64/Hex/Base32/Base85/Ascii85 down to
     width 1 (`MIN_B64_LINE_LEN = 1`) & 2B/line spaced hex, handles `#` comments between
     quoted chunks, flushes/splits immediately on `=`-ending chunks, plus `\x`/`\u{}`/`\OOO`/
     `%HH`/`0x_`/`N'h`/decimal arrays, all-parity UTF-16/32, and fail-closed cross-depth cap.
  7. Verilog `(macro)module|interface` & full BIO/Bao1x stdcell scan + strict self-script caps
     covering BOTH `check_bio_netlist_placeholder.sh` AND `_bio_guard.py` (`0/0/0/0`) and test
     scripts (`test_check_bio_netlist_placeholder*.py`).
"""
from __future__ import annotations

import hashlib, json, multiprocessing, os, posixpath, re, secrets, stat
import subprocess, sys, threading
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)
import _bio_guard_decoders as _dec
from _bio_guard_decoders import (
    MAX_CROSS_ENCODING_DEPTH,
    MAX_ENCODING_DEPTH,
    _ASCII_RUN16_RE,
    _UTF16_HINT_RE,
    _UTF32_HINT_RE,
    _check_plain_text_utf8,
    _detect_decoded_archive,
    _extract_encoded_payloads,
)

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
ANCHOR_MAX_BASES = 64
ANCHOR_MAX_TIPS_PER_BASE = 32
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
GUARD_PY_MODULE = "scripts/_bio_guard.py"
GUARD_PY_DECODERS = "scripts/_bio_guard_decoders.py"
GUARD_TEST_SCRIPT = "scripts/test_check_bio_netlist_placeholder.py"
GUARD_TEST_R103_SCRIPT = "scripts/test_check_bio_netlist_placeholder_r103.py"
GUARD_TEST_R104_SCRIPT = "scripts/test_check_bio_netlist_placeholder_r104.py"
GUARD_ZERO_TOLERANCE_SCRIPTS = frozenset({GUARD_CHECK_SCRIPT, GUARD_PY_MODULE, GUARD_PY_DECODERS})
GUARD_TEST_SCRIPTS = frozenset({GUARD_TEST_SCRIPT, GUARD_TEST_R103_SCRIPT, GUARD_TEST_R104_SCRIPT})
GUARD_SELF_SCRIPTS = GUARD_ZERO_TOLERANCE_SCRIPTS | GUARD_TEST_SCRIPTS
GUARD_TEXT_REGEX_ALLOWLIST = GUARD_SELF_SCRIPTS | {PLACEHOLDER_REL}

# Exact `(size, sha256)` allowlist for the ONLY 5 legitimate binary blobs in full repo history
# (audited SerDes doc PNGs under `tools/sg13g2_serdes_io/docs/img/`). Every other non-UTF-8 /
# NUL / control-byte blob is REJECTED repo-wide, and ALL binary blobs are forbidden under Bio/
# and tier1/Bao1xBioNetlist/ even if allowlisted.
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

# Zero-backtracking Verilog separators (`\s`, `//`, `/* */`, `(* attr *)`, `#(...)`, `#1`, escaped idents, arrays).
_V_WS = rb"(?:\s|//[^\r\n]*(?:\r?\n|$)|/\*(?:[^*]|\*(?!/))*\*/|\(\*(?:[^*]|\*(?!\)))*\*\))"
_V_WS_P, _V_WS_S = _V_WS + rb"+", _V_WS + rb"*"
_V_PARAM = rb"#" + _V_WS_S + rb"(?:\((?:[^()]|\([^()]*\)){0,64}\)|[A-Za-z0-9_.$]+)"
_V_INST_SEP = rb"(?:" + _V_WS_S + _V_PARAM + _V_WS_P + rb"|" + _V_WS_P + rb")"
_VERILOG_IDENT = rb"(?:\\[\x21-\x7e]+|[A-Za-z_][A-Za-z0-9_$]*)"
_VERILOG_IDENT_ARR = _VERILOG_IDENT + rb"(?:\s*\[[^\]\r\n]{1,32}\])?"
_MOD_SEP = _V_WS_P + rb"(?:(?:automatic|static)" + _V_WS_P + rb")?\\?"
_MOD_PUNCT = _V_WS_S + rb"(?:\(|#|;|import\b)"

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
_GATE_D_PRE_RE = re.compile(rb"D[0-9]*[\s#/(]")
_GATE_NOND_LITS = (b"TIEH", b"TIEL", b"AOI21", b"AOI22", b"OAI21", b"OAI22", b"BUFF", b"INV", b"ND2", b"ND3", b"NR2", b"NR3", b"bioram")

MD_MAX_GATE_INSTS = 1
LEAN_MAX_GATE_INSTS = 40
GUARD_TEST_MAX_MOD_HDRS = 50
GUARD_TEST_MAX_GATE_INSTS = 36
GUARD_TEST_MAX_VERILOG_DECL_LINES = 20
GUARD_TEST_MAX_COMBINED_DECL_GATE = 50
# Single pre-R100 R98 test blob (`b1c159ec6d0d`) with a 6-line quoted `behav` self-test fixture.
# Allowed ONLY in historical commits (`scope.startswith("history(")`), NEVER in HEAD or index!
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

_ASCII_CPIO_LINE_RE = re.compile(rb"(?:^|\n)[ \t]*(?:070" + rb"70[12][0-9A-Fa-f]{104}|070" + rb"707[0-7]{70})")
_COMMIT_VERILOG_STMT_RE = re.compile(rb"(?:^|(?<=[;\n]))[ \t]*(?:wire|reg|assign|always|input|output|inout)[ \t]+[^;\n]{1,120};")
_COMMIT_INTERNAL_HIER_RE = re.compile(rb"\b(?:bio_bdma_I_rbif_[A-Za-z0-9_]+|SNPS_CLOCK_GATE_HIGH_[A-Za-z0-9_]+)\b")

CONFIDENTIAL_DIGESTS: dict[int, dict[str, str]] = {
    9992158: {"1e56326254cdbbb3218a21307ce172ca7f48705a3fd8f6a84440d6435004c7ef": "bio_netlist_redacted.v"},
    78181: {"652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531": "stdcells_rtl.v"},
    4658: {"a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff": "mbdff.v"},
    11019: {"215393d6693735afe1697259da5d76aeb09ba663c430835f46ebcfb2725c9699": "oss_replacements.v"},
    78377: {"b93c4155473c00a7a78b31e61a575518deaf2e1d20aae5fd09ab40cb76bde28c": "bio_bdma_netlist_wrapper.v"},
}
_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_GIT_SHA_RE = re.compile(r"^[0-9a-f]{40}(?:[0-9a-f]{24})?$")
_BASE_CTRL_SPACE_RE = re.compile(r"[\x00-\x20\x7f]")
_BASE_CTRL_SPACE_TRAIL_RE = re.compile(r"[\x00-\x20\x7f]+$")
_BASE_CTRL_SPACE_RUN_RE = re.compile(r"[\x00-\x20\x7f]+")

# Runtime globals configured in `main()` before optional `fork` worker sharding.
root = Path(".")
explicit_base = ""
all_refs = False
script_self = Path(".")
py_self = Path(__file__).resolve()
extra_digest_args: list[str] = []


def run_git(*args: str, stdin_bytes: bytes | None = None) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        ["git", "--no-replace-objects", "-C", str(root), *args],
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
    return low.startswith(BIO_NETLIST_DIR_PREFIX_LOWER) or low.startswith("bio/netlist/") or "/bio/netlist/" in low


def _basename_parts(rel: str) -> tuple[str, str, list[str]]:
    base_low = posixpath.basename(rel).lower()
    if _BASE_CTRL_SPACE_RE.search(base_low):
        cleaned = _BASE_CTRL_SPACE_TRAIL_RE.sub("", base_low).lstrip(".")
        parts = [_BASE_CTRL_SPACE_RUN_RE.sub("", p) for p in cleaned.split(".")] if cleaned else [""]
    else:
        cleaned = base_low.lstrip(".")
        parts = cleaned.split(".") if cleaned else [""]
    return base_low, parts[0], parts[1:]


def check_forbidden_path(scope: str, rel: str, *, _bio_guarded: bool | None = None) -> list[str]:
    if rel == PLACEHOLDER_REL:
        return []
    errs: list[str] = []
    base_low, stem, exts = _basename_parts(rel)
    if stem in FORBIDDEN_STEMS or any(s in base_low for s in FORBIDDEN_SUBSTR_STEMS):
        errs.append(
            f"{scope}: forbidden BIO netlist/companion stem in tracked path `{rel}` "
            "(keep confidential files outside the repo and use BAOCHIP_BIO_NETLIST_DIR)"
        )
    bio_guarded = is_bio_guarded_path(rel) if _bio_guarded is None else _bio_guarded
    if bio_guarded:
        if _PATH_CTRL_RE.search(rel) or any(seg != seg.strip() for seg in rel.split("/")):
            errs.append(f"{scope}: `{rel}` has forbidden leading/trailing whitespace or control characters under Bio/")
        if is_bio_netlist_dir_path(rel):
            final_ext = exts[-1] if exts else ""
            embedded_bad = [e for e in exts if e in FORBIDDEN_BIO_TREE_EXTS or e == "json"]
            if base_low.startswith(".") or final_ext not in BIO_NETLIST_ALLOWLIST_EXTS or embedded_bad:
                errs.append(
                    f"{scope}: `{rel}` violates Bio/Netlist/ allowlist "
                    f"(only `{PLACEHOLDER_REL}` and non-hidden `.lean`/`.md` files are permitted)"
                )
        else:
            bad_exts = [e for e in exts if e in FORBIDDEN_BIO_TREE_EXTS]
            if bad_exts:
                errs.append(
                    f"{scope}: forbidden Verilog/EDA/archive file `{rel}` under Bio/ "
                    f"(matched extension(s) {bad_exts}; only `{PLACEHOLDER_REL}` is permitted)"
                )
    return errs


def check_bio_mode(scope: str, mode: str, rel: str, *, _bio_guarded: bool | None = None) -> list[str]:
    if not (is_bio_guarded_path(rel) if _bio_guarded is None else _bio_guarded):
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


# Per-run memoization of `git merge-base --is-ancestor` (cleared at start of `main()`).
_ANC_CACHE: dict[tuple[str, str], bool] = {}


def _is_ancestor(anc_sha: str, desc_sha: str) -> bool:
    if anc_sha == desc_sha:
        return True
    key = (anc_sha, desc_sha)
    hit = _ANC_CACHE.get(key)
    if hit is not None:
        return hit
    ok = run_git("merge-base", "--is-ancestor", anc_sha, desc_sha).returncode == 0
    _ANC_CACHE[key] = ok
    return ok


def _discover_branch_base(head_sha: str) -> tuple[str | None, str | None]:
    for cand in ("andreser/experimental/lqbewip", "origin/andreser/experimental/lqbewip", "@{upstream}"):
        cand_res = run_git("rev-parse", "--verify", f"{cand}^{{commit}}")
        if cand_res.returncode == 0:
            cand_sha = cand_res.stdout.decode("ascii", errors="replace").strip()
            if cand_sha == head_sha:
                continue
            mb_res = run_git("merge-base", head_sha, cand_sha)
            mb_sha = mb_res.stdout.decode("ascii", errors="replace").strip() if mb_res.returncode == 0 else ""
            if mb_sha == head_sha:
                _ANC_CACHE[(head_sha, cand_sha)] = True
                continue
            _ANC_CACHE[(head_sha, cand_sha)] = False
            if mb_sha == cand_sha:
                _ANC_CACHE[(cand_sha, head_sha)] = True
            return cand_sha, cand
    return None, None


def _wider_base(sha_a: str, lbl_a: str, sha_b: str, lbl_b: str) -> tuple[str | None, str]:
    if sha_a == sha_b:
        return sha_a, lbl_a
    if _is_ancestor(sha_b, sha_a):
        return sha_b, lbl_b
    if _is_ancestor(sha_a, sha_b):
        return sha_a, lbl_a
    mb = run_git("merge-base", sha_a, sha_b)
    mb_sha = mb.stdout.decode("ascii", errors="replace").strip() if mb.returncode == 0 else ""
    return (mb_sha, f"merge-base({lbl_a},{lbl_b})") if mb_sha else (None, f"disjoint({lbl_a},{lbl_b})")


def resolve_history_range() -> tuple[list[str] | None, str, list[str], str | None, str | None]:
    head_res = run_git("rev-parse", "--verify", "HEAD^{commit}")
    if head_res.returncode != 0:
        return None, "no-head", ["HEAD does not resolve to a valid commit"], None, None
    head_sha = head_res.stdout.decode("ascii", errors="replace").strip()

    if all_refs:
        if explicit_base:
            base_res = run_git("rev-parse", "--verify", f"{explicit_base}^{{commit}}")
            if base_res.returncode != 0:
                return None, f"bad-base({explicit_base})", [f"--base ref `{explicit_base}` does not resolve to a valid commit"], None, None
            return ["--all", f"^{base_res.stdout.decode('ascii', 'replace').strip()}"], f"--all ^({explicit_base})", [], None, head_sha
        return ["--all"], "--all", [], None, head_sha

    disc_sha, disc_lbl = _discover_branch_base(head_sha)
    if explicit_base:
        base_res = run_git("rev-parse", "--verify", f"{explicit_base}^{{commit}}")
        if base_res.returncode != 0:
            return None, f"bad-base({explicit_base})", [f"--base ref `{explicit_base}` does not resolve to a valid commit"], None, None
        base_sha = base_res.stdout.decode("ascii", errors="replace").strip()
        if disc_sha is not None and disc_lbl is not None:
            chosen_sha, chosen_lbl = _wider_base(base_sha, explicit_base, disc_sha, disc_lbl)
            return ([f"{chosen_sha}..HEAD"], f"{chosen_lbl}..HEAD", [], chosen_sha, head_sha) if chosen_sha else (["HEAD"], f"HEAD({chosen_lbl})", [], None, head_sha)
        h20 = run_git("rev-parse", "--verify", "HEAD~20^{commit}")
        if h20.returncode == 0:
            chosen_sha, chosen_lbl = _wider_base(base_sha, explicit_base, h20.stdout.decode("ascii", "replace").strip(), "HEAD~20")
            return ([f"{chosen_sha}..HEAD"], f"{chosen_lbl}..HEAD", [], chosen_sha, head_sha) if chosen_sha else (["HEAD"], f"HEAD({chosen_lbl})", [], None, head_sha)
        return ["HEAD"], f"HEAD(widened-from:{explicit_base})", [], None, head_sha

    if disc_sha is not None and disc_lbl is not None:
        return [f"{disc_sha}..HEAD"], f"{disc_lbl}..HEAD", [], disc_sha, head_sha
    h20 = run_git("rev-parse", "--verify", "HEAD~20^{commit}")
    if h20.returncode == 0:
        h20_sha = h20.stdout.decode("ascii", errors="replace").strip()
        return [f"{h20_sha}..HEAD"], "HEAD~20..HEAD", [], h20_sha, head_sha
    return ["HEAD"], "HEAD(all reachable)", [], None, head_sha


def _is_dag_anchor_safe(has_replace_refs: bool) -> bool:
    """Return True iff repo DAG is non-shallow with no grafts or replace refs."""
    if has_replace_refs or os.environ.get("GIT_REPLACE_REF_BASE"):
        return False
    res = run_git("rev-parse", "--is-shallow-repository", "--git-path", "info/grafts")
    if res.returncode != 0:
        return False
    lines = res.stdout.decode("utf-8", errors="surrogateescape").splitlines()
    if len(lines) != 2 or lines[0].strip() != "false":
        return False
    grafts_raw = lines[1].strip()
    if not grafts_raw:
        return False
    grafts_path = Path(grafts_raw) if os.path.isabs(grafts_raw) else (root / grafts_raw)
    return not (grafts_path.exists() or grafts_path.is_symlink())


def _select_clean_anchor(
    base_sha: str, head_sha: str, clean_anchors: dict[str, list[str]]
) -> str | None:
    """Pick newest cached clean anchor C for `base_sha` with `base_sha <= C <= head_sha`."""
    if not (_GIT_SHA_RE.match(base_sha) and _GIT_SHA_RE.match(head_sha)):
        return None
    tips = clean_anchors.get(base_sha)
    if not tips:
        return None
    if head_sha in tips and _is_ancestor(base_sha, head_sha):
        return head_sha
    for cand in reversed(tips):
        if cand == head_sha or not _GIT_SHA_RE.match(cand):
            continue
        if _is_ancestor(cand, head_sha) and _is_ancestor(base_sha, cand):
            return cand
    return None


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
    dec_arch = ("ar" if _ASCII_AR_MAGIC in dec else None) if is_utf_text else _detect_decoded_archive(dec, _match_confidential_content)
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
    """Split on `\\n`/`;` and strip Python assignments, call wrappers (`x.append(...)`), & string prefixes."""
    expanded = data.replace(b"\\n", b"\n").replace(b"\\r", b"").replace(b";", b";\n")
    norm: list[bytes] = []
    for ln in expanded.splitlines():
        s = re.sub(rb"^[A-Za-z0-9_.\[\]]{1,64}(?:[ \t]*=[ \t]*|\([ \t]*)(?=[bBrRfF]{0,2}[\"'])", b"", ln.lstrip(b" \t"))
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

    # Default-deny non-UTF-8 / NUL / control-byte binary allowlist.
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

    if _ASCII_AR_MAGIC in data or data.startswith((b"070" + b"701", b"070" + b"702", b"070" + b"707")) or (b"07070" in data and _ASCII_CPIO_LINE_RE.search(data) is not None):
        akind = "ar" if _ASCII_AR_MAGIC in data else "cpio"
        _emit(errs, contexts, sha, f"contains forbidden compressed/archive payload ({akind}, {size} B); non-allowlisted archives are forbidden repo-wide")
        return errs

    enc_contexts = [c for c in contexts if not (c[0] == "path" and c[2] == PLACEHOLDER_REL)]
    if enc_contexts:
        encs, depth_exceeded = _extract_encoded_payloads(data)
        if depth_exceeded:
            _emit(errs, enc_contexts, sha, f"exceeds maximum nested encoding depth ({MAX_ENCODING_DEPTH}; fail-closed)")
        for enc_lbl, dec in encs:
            errs.extend(_scan_decoded_payload(enc_lbl, dec, sha, enc_contexts, 0))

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
            is_zero = rel in GUARD_ZERO_TOLERANCE_SCRIPTS
            max_m = 0 if is_zero else GUARD_TEST_MAX_MOD_HDRS
            max_g = 0 if is_zero else GUARD_TEST_MAX_GATE_INSTS
            max_d = 0 if is_zero else GUARD_TEST_MAX_VERILOG_DECL_LINES
            max_c = 0 if is_zero else GUARD_TEST_MAX_COMBINED_DECL_GATE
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
        if c_reason is None and body:
            m_ih = _COMMIT_INTERNAL_HIER_RE.search(body)
            if m_ih is not None:
                c_reason = f"contains confidential BIO internal netlist hierarchy (`{m_ih.group(0).decode('ascii', 'replace')}`)"
            else:
                v_stmts = _COMMIT_VERILOG_STMT_RE.findall(body)
                if len(v_stmts) >= 2 or (v_stmts and CONFIDENTIAL_DIRECT_RE.search(body) is not None):
                    c_reason = "contains Verilog wire/assign statements in commit message"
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
    for kind, sc, rel in contexts:
        if kind != "path" or rel == PLACEHOLDER_REL:
            return None
        if rel in GUARD_SELF_SCRIPTS:
            if sc.startswith("history(") and rel == GUARD_TEST_SCRIPT:
                return None
            modes.add("guard:" + rel)
        elif rel in PINNED_PUBLIC_WRAPPER_SHA256:
            modes.add("wrapper:" + rel)
        else:
            low = rel.lower()
            modes.add("md" if low.endswith(".md") else ("lean" if low.endswith(".lean") else "other"))
    return ("+".join(sorted(modes)) + ":" + sha) if modes else None


def _dir_is_safe_owned(d: Path) -> bool:
    try:
        st = os.lstat(d)
    except OSError:
        return False
    return stat.S_ISDIR(st.st_mode) and st.st_uid == os.getuid() and (st.st_mode & 0o022) == 0


def _parse_clean_anchors(raw: object) -> dict[str, list[str]]:
    if not isinstance(raw, dict):
        return {}
    out: dict[str, list[str]] = {}
    for base_k, tips_v in raw.items():
        if not isinstance(base_k, str) or not _GIT_SHA_RE.match(base_k) or not isinstance(tips_v, list):
            continue
        valid_tips = [t for t in tips_v if isinstance(t, str) and _GIT_SHA_RE.match(t)]
        if valid_tips:
            out[base_k] = list(dict.fromkeys(valid_tips))[-ANCHOR_MAX_TIPS_PER_BASE:]
    return out


def _load_clean_blob_cache(script_key: str) -> tuple[Path | None, set[str], dict[str, list[str]]]:
    if os.environ.get("LEANQBE_NO_SCAN_CACHE") == "1" or extra_digest_args:
        return None, set(), {}
    cache_home = Path(os.environ.get("XDG_CACHE_HOME") or (Path.home() / ".cache"))
    cache_dir = cache_home / "lean-qbe"
    cache_path = cache_dir / "bio_guard_scan_v14.json"
    if cache_home.is_symlink() or cache_dir.is_symlink() or (cache_dir.exists() and not _dir_is_safe_owned(cache_dir)):
        return None, set(), {}
    if not cache_path.exists() and not cache_path.is_symlink():
        return cache_path, set(), {}
    try:
        fd = os.open(str(cache_path), os.O_RDONLY | os.O_NOFOLLOW | getattr(os, "O_NONBLOCK", 0))
    except OSError:
        return None, set(), {}
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or st.st_uid != os.getuid() or (st.st_mode & 0o022) != 0 or st.st_size > CACHE_MAX_BYTES:
            return None, set(), {}
        with os.fdopen(fd, "r", encoding="utf-8") as fh:
            fd = -1
            raw_txt = fh.read(CACHE_MAX_BYTES + 1)
        if len(raw_txt) > CACHE_MAX_BYTES:
            return cache_path, set(), {}
        loaded = json.loads(raw_txt)
        if isinstance(loaded, dict) and loaded.get("script_key") == script_key and isinstance(loaded.get("clean_blobs"), list):
            blobs = {x for x in loaded["clean_blobs"] if isinstance(x, str)}
            anchors = _parse_clean_anchors(loaded.get("clean_anchors"))
            return cache_path, blobs, anchors
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError, RecursionError):
        return cache_path, set(), {}
    finally:
        if fd >= 0:
            os.close(fd)
    return cache_path, set(), {}


def _save_clean_blob_cache(
    cache_path: Path | None,
    script_key: str,
    clean: set[str],
    clean_anchors: dict[str, list[str]] | None = None,
) -> None:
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
        anchors_out: dict[str, list[str]] = {}
        if clean_anchors:
            for base_k, tips_v in list(clean_anchors.items())[-ANCHOR_MAX_BASES:]:
                if _GIT_SHA_RE.match(base_k) and tips_v:
                    anchors_out[base_k] = list(dict.fromkeys(tips_v))[-ANCHOR_MAX_TIPS_PER_BASE:]
        payload: dict[str, object] = {"script_key": script_key, "clean_blobs": items}
        if anchors_out:
            payload["clean_anchors"] = anchors_out
        cand_tmp = cache_path.with_name(f"{cache_path.name}.tmp.{os.getpid()}.{secrets.token_hex(4)}")
        fd = os.open(str(cand_tmp), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        created_tmp = cand_tmp
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fd = -1
                fh.write(json.dumps(payload, separators=(",", ":")))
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
    proc = subprocess.Popen(
        ["git", "--no-replace-objects", "-C", str(root), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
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


def compute_script_key(sh_path: Path, py_path: Path, dec_path: Path) -> str:
    h = hashlib.sha256()
    h.update(sh_path.read_bytes())
    h.update(b"\0")
    h.update(py_path.read_bytes())
    h.update(b"\0")
    h.update(dec_path.read_bytes())
    h.update(b"\0")
    h.update(PLACEHOLDER_CANONICAL_SHA256.encode("ascii"))
    h.update(b"\0")
    for sz in sorted(CONFIDENTIAL_DIGESTS):
        for dg, nm in sorted(CONFIDENTIAL_DIGESTS[sz].items()):
            h.update(f"cd:{sz}:{dg}:{nm}\0".encode("utf-8"))
    for (sz, dg), nm in sorted(ALLOWED_BINARY_BLOBS.items()):
        h.update(f"ab:{sz}:{dg}:{nm}\0".encode("utf-8"))
    for rel, dg in sorted(PINNED_PUBLIC_WRAPPER_SHA256.items()):
        h.update(f"pw:{rel}:{dg}\0".encode("utf-8"))
    for stem in sorted(FORBIDDEN_SUBSTR_STEMS):
        h.update(f"st:{stem}\0".encode("utf-8"))
    for ext in sorted(FORBIDDEN_BIO_TREE_EXTS):
        h.update(f"ex:{ext}\0".encode("utf-8"))
    return h.hexdigest()


def _current_script_key() -> str:
    dec_path = Path(_dec.__file__).resolve()
    if (
        script_self.is_file()
        and py_self.is_file()
        and dec_path.is_file()
        and (root / "scripts" / "check_bio_netlist_placeholder.sh").is_file()
    ):
        return compute_script_key(script_self, py_self, dec_path)
    return ""


def batch_scan_queued_objects(
    scan_queue: dict[str, tuple[str, int, list[Context]]],
    clean_cache: set[str],
) -> tuple[list[str], int, list[str]]:
    if not scan_queue:
        return [], 0, []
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
        return [], 0, []

    errs: list[str] = []
    newly_clean: list[str] = []
    max_w = 16 if len(to_scan) >= 15000 else 12
    n_workers = min(max_w, os.cpu_count() or 1) if (len(to_scan) >= 2000 and hasattr(os, "fork")) else 1
    if n_workers > 1:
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

    return errs, len(to_scan), newly_clean


def main(argv: list[str]) -> int:
    global root, explicit_base, all_refs, script_self, py_self, extra_digest_args
    _ANC_CACHE.clear()
    root = Path(argv[1]).resolve()
    explicit_base = argv[2]
    all_refs = argv[3] == "1"
    script_self = Path(argv[4]).resolve()
    py_self = Path(argv[5]).resolve()
    extra_digest_args = argv[6:]

    for spec in extra_digest_args:
        sz_s, sep, digest = spec.partition(":")
        digest_low = digest.lower()
        if not sep or not sz_s.isdigit() or int(sz_s) <= 0 or not _HEX64_RE.match(digest_low):
            print(f"ERROR: invalid --extra-forbidden-digest `{spec}` (expected `<positive_bytes>:<64_hex_chars>`)", file=sys.stderr)
            return 2
        CONFIDENTIAL_DIGESTS.setdefault(int(sz_s), {})[digest_low] = f"extra-pin({digest_low[:12]})"

    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
    errors: list[str] = []
    obj_info: dict[str, tuple[str, int]] = {}
    blob_cache: dict[str, bytes] = {}
    scan_queue: dict[str, tuple[str, int, list[Context]]] = {}
    has_replace_refs = False
    replace_env_set = bool(os.environ.get("GIT_REPLACE_REF_BASE"))

    script_key = _current_script_key()
    cache_path, clean_cache, clean_anchors = (
        _load_clean_blob_cache(script_key) if script_key else (None, set(), {})
    )

    def queue_obj_scan(kind: str, scope: str, rel: str, sha: str, otype: str, size: int) -> None:
        ctx = (kind, scope, rel)
        entry = scan_queue.get(sha)
        if entry is None:
            scan_queue[sha] = (otype, size, [ctx])
        elif ctx not in entry[2]:
            entry[2].append(ctx)

    def _record_path_blob(scope: str, rel: str, mode: str | None, sha: str, size: int | None, hist_note: bool = False, *, _bio_guarded: bool | None = None) -> None:
        bio_guarded = is_bio_guarded_path(rel) if _bio_guarded is None else _bio_guarded
        errors.extend(check_forbidden_path(scope, rel, _bio_guarded=bio_guarded))
        if mode is not None:
            errors.extend(check_bio_mode(scope, mode, rel, _bio_guarded=bio_guarded))
            if rel == PLACEHOLDER_REL:
                errors.extend(validate_canonical_placeholder(scope, mode, sha, blob_cache)[1])
        elif rel == PLACEHOLDER_REL:
            errors.extend(validate_canonical_placeholder(scope, "100644", sha, blob_cache)[1])
        if mode == "160000" or size is None:
            return
        if bio_guarded and size > BIO_MAX_TRACKED_BYTES:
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
    head_clean_blobs: dict[tuple[str, str, str], bool] = {}
    for mode, objtype, sha, size, rel in head_entries:
        bio_guarded = is_bio_guarded_path(rel)
        err_before = len(errors)
        if bio_guarded and objtype == "blob" and size is None:
            errors.append(f"HEAD: missing blob size for Bio path `{rel}` (fail-closed)")
        _record_path_blob("HEAD", rel, mode, sha, size if objtype == "blob" else None, _bio_guarded=bio_guarded)
        if objtype == "blob" and size is not None and len(errors) == err_before and rel != PLACEHOLDER_REL:
            head_clean_blobs[(mode, sha, rel)] = bio_guarded

    # 3. Validate ALL index entries.
    bio_idx_count = 0
    for mode, sha, _stage, rel in idx_entries:
        if mode == "160000":
            _record_path_blob("index", rel, mode, sha, None)
            continue
        cached_bio = head_clean_blobs.get((mode, sha, rel))
        if cached_bio is not None:
            if cached_bio:
                bio_idx_count += 1
            continue
        info = obj_info.get(sha)
        bio_guarded = is_bio_guarded_path(rel)
        if info is None or info[0] != "blob":
            errors.extend(check_forbidden_path("index", rel, _bio_guarded=bio_guarded))
            errors.extend(check_bio_mode("index", mode, rel, _bio_guarded=bio_guarded))
            errors.append(f"index: fail-closed missing or non-blob object `{sha}` for `{rel}` (got {info!r})")
            continue
        if bio_guarded:
            bio_idx_count += 1
        _record_path_blob("index", rel, mode, sha, info[1], _bio_guarded=bio_guarded)

    # 4. Scan commit/tag/tree/blob history (with fail-closed Merkle-anchor delta acceleration).
    hist_args, hist_desc, range_errs, base_sha, head_sha = resolve_history_range()
    errors.extend(range_errs)
    hist_blobs_checked = 0
    dag_anchor_safe = False
    anchor_sha: str | None = None
    if hist_args is not None:
        scope_h = f"history({hist_desc})"
        extra_revlist_refs: list[str] = []
        extra_log_refs: list[str] = []
        tree_refs_to_inspect: list[tuple[str, str]] = []
        direct_tag_objs: list[tuple[str, str]] = []
        direct_blob_objs: list[tuple[str, str]] = []
        fer_cmd = ["for-each-ref", "--format=%(objecttype)\t%(objectname)\t%(*objecttype)\t%(*objectname)\t%(refname)"]
        if not all_refs:
            fer_cmd.extend(["refs/notes", "refs/stash", "refs/tags", "refs/replace"])
        fer_res = run_git(*fer_cmd)
        if fer_res.returncode != 0:
            errors.append(f"{scope_h}: git for-each-ref failed: {fer_res.stderr.decode('utf-8', 'replace').strip()}")
        else:
            for rln in fer_res.stdout.decode("utf-8", errors="surrogateescape").splitlines():
                parts = rln.split("\t")
                if len(parts) < 5 or not parts[4]:
                    continue
                r_ot, r_sha, p_ot, p_sha, refname = parts[:5]
                if refname.startswith("refs/replace/"):
                    has_replace_refs = True
                    if not all_refs:
                        continue
                tree_sha = r_sha if r_ot == "tree" else (p_sha if p_ot == "tree" else "")
                if tree_sha:
                    tree_refs_to_inspect.append((refname, tree_sha))
                if not all_refs:
                    extra_revlist_refs.append(refname)
                    if r_ot == "commit" or p_ot == "commit":
                        extra_log_refs.append(refname)
                    if r_ot == "tag":
                        direct_tag_objs.append((r_sha, refname))
                    if r_ot == "blob":
                        direct_blob_objs.append((r_sha, refname))
                    elif p_ot == "blob" and p_sha:
                        direct_blob_objs.append((p_sha, refname))

        dag_anchor_safe = (
            not all_refs
            and fer_res.returncode == 0
            and base_sha is not None
            and head_sha is not None
            and bool(script_key)
            and cache_path is not None
            and _is_dag_anchor_safe(has_replace_refs)
        )
        if dag_anchor_safe and base_sha is not None and head_sha is not None:
            anchor_sha = _select_clean_anchor(base_sha, head_sha, clean_anchors)

        if anchor_sha is not None:
            if anchor_sha == head_sha:
                eff_revlist_args = [f"^{anchor_sha}", *extra_revlist_refs] if extra_revlist_refs else []
                eff_log_args = [f"^{anchor_sha}", *extra_log_refs] if extra_log_refs else []
            else:
                eff_revlist_args = [f"{anchor_sha}..HEAD", *extra_revlist_refs]
                eff_log_args = [f"{anchor_sha}..HEAD", *extra_log_refs]
            if direct_tag_objs or direct_blob_objs:
                errors.extend(
                    batch_object_info(
                        [s for s, _ in direct_tag_objs] + [s for s, _ in direct_blob_objs],
                        obj_info,
                    )
                )
                for sha, refname in direct_tag_objs:
                    info = obj_info.get(sha)
                    if info is None or info[0] != "tag":
                        errors.append(f"{scope_h}: fail-closed missing or non-tag object `{sha}` (`{refname}`)")
                        continue
                    queue_obj_scan("tag", scope_h, f"<annotated-tag:{refname}>", sha, "tag", info[1])
                for sha, refname in direct_blob_objs:
                    info = obj_info.get(sha)
                    if info is None or info[0] != "blob":
                        errors.append(f"{scope_h}: fail-closed missing or non-blob object `{sha}` (`{refname}`)")
                        continue
                    hist_blobs_checked += 1
                    queue_obj_scan("pathless_blob", scope_h, PATHLESS_BLOB_LABEL, sha, "blob", info[1])
        else:
            eff_revlist_args = [*hist_args, *extra_revlist_refs]
            eff_log_args = [*hist_args, *extra_log_refs]

        if eff_revlist_args:
            rl_res = run_git("rev-list", "--objects", *eff_revlist_args)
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

        if eff_log_args:
            raw_res = run_git("-c", "core.quotepath=false", "log", "-m", "--root", "--format=", "--raw", "-z", "--no-abbrev", "--no-renames", *eff_log_args)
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

        for refname, tree_sha in tree_refs_to_inspect:
            t_entries, t_errs = collect_tree_entries(tree_sha)
            errors.extend(t_errs)
            t_scope = f"{scope_h}:tree-ref({refname})"
            for t_mode, t_ot, t_sha, t_sz, t_rel in t_entries:
                _record_path_blob(t_scope, t_rel, t_mode, t_sha, t_sz if t_ot == "blob" else None)

    scan_errs, scanned_live, newly_clean = batch_scan_queued_objects(scan_queue, clean_cache)
    errors.extend(scan_errs)

    if errors:
        deduped = list(dict.fromkeys(errors))
        print("FAIL: BIO netlist placeholder & confidentiality guard rejected repository state:", file=sys.stderr)
        for err in deduped[:40]:
            print(f"  {err}", file=sys.stderr)
        if len(deduped) > 40:
            print(f"  ... ({len(deduped) - 40} more errors omitted)", file=sys.stderr)
        return 1

    if cache_path is not None and script_key and not has_replace_refs and not replace_env_set:
        cache_dirty = False
        if newly_clean:
            clean_cache.update(newly_clean)
            cache_dirty = True
        if dag_anchor_safe and base_sha is not None and head_sha is not None:
            can_anchor = (
                base_sha == head_sha
                or anchor_sha == head_sha
                or _is_ancestor(base_sha, head_sha)
            )
            if can_anchor:
                tips = list(clean_anchors.get(base_sha, []))
                if not tips or tips[-1] != head_sha:
                    tips = [t for t in tips if t != head_sha]
                    tips.append(head_sha)
                    clean_anchors.pop(base_sha, None)
                    clean_anchors[base_sha] = tips[-ANCHOR_MAX_TIPS_PER_BASE:]
                    cache_dirty = True
        if cache_dirty:
            _save_clean_blob_cache(cache_path, script_key, clean_cache, clean_anchors)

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

    anchor_note = f", anchor={anchor_sha[:12]}" if anchor_sha is not None else ""
    print(
        f"check_bio_netlist_placeholder: OK "
        f"(placeholder={len(idx_blob or b'')} B mode=100644 sha256={PLACEHOLDER_CANONICAL_SHA256[:12]}... "
        f"in HEAD & index, bio_tracked={bio_idx_count}, history={hist_desc}:{hist_blobs_checked} blobs{anchor_note}, "
        f"scanned={scanned_live}/{len(scan_queue)} objects, 0 forbidden companions/digests)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
