#!/usr/bin/env python3
r"""Layer-2 decoded-payload archive/compression detector and single-pass O(N) text-encoding extractor.

Factored out of `scripts/_bio_guard.py` (Audit R104) to keep all guard modules well under
96 KiB with zero-tolerance self-script protection on both files.
"""
from __future__ import annotations

import base64, lzma, quopri, re, struct, urllib.parse, zlib
from typing import Callable

# Plain-text UTF-8 check (rejects invalid UTF-8, NUL, and non-whitespace ASCII control bytes).
_BIN_CTRL_RE = re.compile(rb"[\x00-\x08\x0e-\x1f\x7f]")

# Encoded-payload extraction constants (single-pass O(N) accumulator, R103 P0-3 / R104 P0-3..P0-5).
_B64_CHARS = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/_-="
_B64_SP_CHARS = _B64_CHARS + b" \t"
_HEX_CHARS = b"0123456789abcdefABCDEF"
_B32_CHARS = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz234567="
_A85_CHARS = bytes(range(0x21, 0x76)) + b"z"
_B85_CHARS = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~"
_PLAIN_ALPHA_UNDER = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_"
_LINE_TRIM = b" \t\r\"'`,;()[]{}\\"  # NEVER include `/`, `+`, `-`, `_`, `=`!
MIN_B64_BLOCK_LEN, MIN_HEX_BLOCK_LEN = 36, 48
MAX_ENCODING_DEPTH, MAX_CROSS_ENCODING_DEPTH = 8, 4

_BLK_DELIM_RE = re.compile(rb"/\*|\*/|/-|-/|\{-|-\}|<!--|-->")
_BLK_OPEN_TO_CLOSE: dict[bytes, bytes] = {
    b"/*": b"*/",
    b"/-": b"-/",
    b"{-": b"-}",
    b"<!--": b"-->",
}
_BLK_NESTABLE = frozenset({b"-/", b"-}"})
_NONWS_36_RE = re.compile(rb"[\x21-\x7e]{36,}")
_INLINE_TOK_RE = re.compile(rb"[A-Za-z0-9+/_-]{36,}={0,6}")
_DATA_URI_B64_RE = re.compile(rb"base64,([A-Za-z0-9+/_-]{20,}={0,2})")
_QUOTED_CHUNK_RE = re.compile(
    rb'(?:(?<![A-Za-z0-9_])(?:[bcBC]?[rR]#+|[bBrRuUfFlLcC]|[bBfF][rR]|[rR][bBfF]|u8))?(["\'`])([A-Za-z0-9+/_=-]{1,})\1#*'
)
_LIT_START_RE = re.compile(
    rb'(?:(?<![A-Za-z0-9_])(?:u8|[LuU])?R"([^\s()\\]{0,16})\('
    rb'|(?<![A-Za-z0-9_])[bcBC]?[rR](#*)"(?!"")'
    rb'|(?<![A-Za-z0-9_])@"'
    rb'|"""|\'\'\''
    rb'|(?<![A-Za-z0-9_])(?:[bBfF][rR]|[rR][bBfF]|[bBrRuUfFlL]|u8)\'(?![ \t\r\n,)\]\};:=+\-*/<>.]|$)'
    rb'|(?<![A-Za-z0-9_])\'|["`])'
)
_ML_LIT_START_RE = re.compile(
    rb'(?:`{3,}|(?<![A-Za-z0-9_])(?:u8|[LuU])?R"([^\s()\\]{0,16})\(|(?<![A-Za-z0-9_])[bcBC]?[rR](#*)"(?!"")|(?<![A-Za-z0-9_])@"|"""|\'\'\'|`)'
)
_ML_BS_DQ_RE = re.compile(rb'"(?:[^"\r\n\\]|\\[^\r\n])*\\\r?\n')
_ML_BS_SQ_RE = re.compile(rb"'(?:[^'\r\n\\]|\\[^\r\n])*\\\r?\n")
_BS_NL_RE = re.compile(rb"\\\r?\n")
_FMT_LIT_RE = re.compile(
    rb"^(?:%[-+0 #*]*[0-9.]*[hlLzjt]*[diuoxXfFeEgGaAcspn%]|\\[nrt0]|\\x0[ad]|\{[0-9A-Za-z_:.]*\})+$"
)
_JS_TMPL_STR_RE = re.compile(rb'\$\{[ \t]*([\"\'`])([^\"\'`\n]*)\1[ \t]*\}')
_JS_TMPL_EMPTY_RE = re.compile(rb"\$\{[ \t]*\}")
_UNESC_DQ_RE = re.compile(rb'\\(["\\])')
_UNESC_SQ_RE = re.compile(rb"\\(['\\])")
_UNESC_BT_RE = re.compile(rb"\\([`$\\])")
_GAP_WS_CMT_RE = re.compile(rb"[ \t]+(?:#|//|--|;|%)")
_GAP_PRE_SLASH_RE = re.compile(rb"(?:(?<![0-9A-Za-z_)])//|//(?![0-9A-Za-z_(]))")
_GAP_POST_CMT_RE = re.compile(rb"(?:#|%|--+|//+)")
_QGAP_CMT_RE = re.compile(rb"(?:#|//|--|;|%)[^\n]*")
_QGAP_CHARS = b" \t\r\n,+\\[]().<>|"
_ASSIGN_YAML_PREFIX_RE = re.compile(
    rb"^(?:(?:-[ \t]+)?(?:[A-Za-z0-9_.-]{1,40}:[ \t]+)+|[A-Za-z_][A-Za-z0-9_.*&:\[\] \t]{0,48}?(?:[:+.|&^-]?=(?!=)|<<)[ \t]*)(?=\S)"
)
_YAML_B85_PREFIX_RE = re.compile(rb"^(?:-[ \t]+)?[A-Za-z0-9_.-]{1,64}[ \t]*:[ \t]+")
_CMT_LEAD_BYTES = (35, 37, 42, 45, 47, 59, 62)  # `#`, `%`, `*`, `-`, `/`, `;`, `>`
_SPACED_CMT_PFX_RE = re.compile(rb"^(?:(?://+|-+|[#>;%*]+)[ \t]+)+")
_UNSPACED_CMT_PFX_RE = re.compile(rb"^(?://|--|[#>;%*]+)")
_ONE_CMT_PFX_RE = re.compile(rb"^(?:(?:(?://+|-+|[#>;%*]+)[ \t]+)+|(?://|--|[#>;%*]))")
_WS_EOL_CMT_RE = re.compile(rb"[ \t]+(?:#|//|--|;|%).*$")
_ANY_EOL_CMT_RE = re.compile(rb"(?:#|//|--|;|%)[ \t]*(.+)$")
_UNSPACED_EOL_CMT_RE = re.compile(rb"(?:(?<=[^/])//|(?<=[^-])--).*$")
_B85_UNSPACED_EOL_RE = re.compile(rb"(?:---?|///?)(?![-/]).*$")
_SPACED_B64_LINE_RE = re.compile(rb"^(?:[A-Za-z0-9+/_-]{2,35}[ \t]+)+(?:={1,6}|[A-Za-z0-9+/_-]{1,35}={0,6})$")
_SPACED_HEX_LINE_RE = re.compile(rb"^(?:(?:[0-9A-Fa-f]{2}|[0-9A-Fa-f]{4}|[0-9A-Fa-f]{8})[ \t]+)+(?:[0-9A-Fa-f]{2}|[0-9A-Fa-f]{4}|[0-9A-Fa-f]{8})$")
_BSX_HEX_RE = re.compile(rb"\\x[0-9A-Fa-f]{2}(?:[\"' \t\r\n,+\\]{0,8}\\x[0-9A-Fa-f]{2}){5,}")
_BSX_PAIR_RE = re.compile(rb"\\x([0-9A-Fa-f]{2})")
_ZEROX_ARR_RE = re.compile(rb"(?:0[xX][0-9A-Fa-f_]{1,3}(?:[ \t\r\n]*,[ \t\r\n]*|[ \t\r\n]+)){5,}0[xX][0-9A-Fa-f_]{1,3}")
_ZEROX_WORD_ARR_RE = re.compile(
    rb"(?:0[xX][0-9A-Fa-f_]{4,20}(?:[uUlL]{1,3}|_[ui](?:16|32|64))?(?:[ \t\r\n]*,[ \t\r\n]*|[ \t\r\n]+)){2,}0[xX][0-9A-Fa-f_]{4,20}(?:[uUlL]{1,3}|_[ui](?:16|32|64))?"
)
_ZEROX_LINE_RE = re.compile(
    rb"^(?:0[xX][0-9A-Fa-f_]{1,20}(?:[uUlL]{1,3}|_[ui](?:8|16|32|64))?(?:[ \t]*,[ \t]*|[ \t]+))*0[xX][0-9A-Fa-f_]{1,20}(?:[uUlL]{1,3}|_[ui](?:8|16|32|64))?,?$"
)
_HEX_WORD_SFX_RE = re.compile(rb"(?:_[ui](?:8|16|32|64|size)|[uUlL]+)$")
_VERILOG_HEX_PFX_RE = re.compile(rb"^[0-9]*'[hH]([0-9A-Fa-f_]+)$")
_LONG_0X_HEX_RE = re.compile(rb"(?:\b0[xX]|[0-9]+'[hH])([0-9A-Fa-f_]{48,})\b")
_DEC_ARR_COMMA_PRE_RE = re.compile(rb",[ \t\r\n]*[0-9]{1,3}[ \t]*,[ \t\r\n]*[0-9]{1,3}[ \t]*,[ \t\r\n]*[0-9]{1,3}[ \t]*,")
_DEC_ARR_SPACE_PRE_RE = re.compile(rb"(?:^|[\n\r\[\(\{=:])[ \t]*[0-9]{2,3}[ \t]+[0-9]{2,3}[ \t]+[0-9]{2,3}[ \t]+[0-9]{2,3}")
_DEC_ARR_RE = re.compile(rb"(?:\b[0-9]{1,3}(?:[ \t\r\n]*,[ \t\r\n]*|[ \t]+)){5,}[0-9]{1,3}\b")
_UNI_ESC_RE = re.compile(rb"\\u(?:[0-9A-Fa-f]{4}|\{[0-9A-Fa-f]{1,6}\})(?:[\"' \t\r\n,+\\]{0,8}\\u(?:[0-9A-Fa-f]{4}|\{[0-9A-Fa-f]{1,6}\})){5,}")
_UNI_TOK_RE = re.compile(rb"\\u(?:\{([0-9A-Fa-f]{1,6})\}|([0-9A-Fa-f]{4}))")
_OCT_ESC_RE = re.compile(rb"\\[0-3][0-7]{2}(?:[\"' \t\r\n,+\\]{0,8}\\[0-3][0-7]{2}){5,}")
_OCT_TOK_RE = re.compile(rb"\\([0-3][0-7]{2})")
_PCT_ESC_RE = re.compile(rb"(?:%[0-9A-Fa-f]{2}|[A-Za-z0-9_.~+-]){18,}")
_QP_PRE_RE = re.compile(rb"=[0-9A-Fa-f]{2}")
_QP_ESC_RE = re.compile(rb"(?:=[0-9A-Fa-f]{2}|=[ \t]*\r?\n|[A-Za-z0-9_ \t\r\n]){18,}")
_UTF7_RUN_RE = re.compile(rb"\+[A-Za-z0-9+/]{16,}-?")
_A85_BLOCK_RE = re.compile(rb"<~([\x21-\x75z\s]{20,})~>")
_B85_BARE_RE = re.compile(rb"[0-9A-Za-z!#$%&()*+\-;<=>?@^_`{|}~]{36,}")
_A85_BARE_RE = re.compile(rb"[\x21-\x75z]{36,}")
_PRINT_ASCII_BYTES = b"\t\n\r" + bytes(range(0x20, 0x7F))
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


def _is_valid_lzma_alone_stream(buf: bytes, match_conf: Callable[[bytes], bytes | None]) -> bool:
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
                or match_conf(out) is not None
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


def _detect_decoded_archive(data: bytes, match_conf: Callable[[bytes], bytes | None]) -> str | None:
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
                        d_raw.eof and (match_conf(out) is not None or (len(out) >= 64 and _check_plain_text_utf8(out) is None))
                    ):
                        return "zlib-fdict" if pos == 0 else "zlib-fdict(embedded)"
                except zlib.error as zerr:
                    if pos == 0 and len(data) >= 32 and (data[pos + 6] & 0x06) == 4 and "distance too far back" in str(zerr):
                        return "zlib-fdict"
                except Exception:
                    pass

    # Raw deflate (`wbits=-15`): scan 0..min(512, len-11) PLUS boundaries after >=32B repeated-byte
    # runs, >=64B printable-ASCII runs, or >=32B valid UTF-8 runs (advancing past earlier invalid bytes
    # like `\xff` at offset 512 independently — R107 `P0-2`); also recurse low-entropy text (`R104 P0-5`).
    if len(data) >= 12:
        max_lim = len(data) - 11
        lim0 = min(512, max_lim) if len(data) >= 24 else 1
        offs: list[int] = list(range(0, lim0))
        if max_lim > lim0:
            extra: set[int] = set()
            # 1. Lossless stride-16 detector for any >=32B repeated-byte run ending >= lim0.
            i = max(0, lim0 - 16)
            while i <= max_lim - 16:
                c = data[i]
                if data[i + 1] == c and data[i + 7] == c and data[i + 15] == c and data[i : i + 16] == bytes([c]) * 16:
                    p = i + 16
                    while p < max_lim and data[p] == c:
                        p += 1
                    if p >= lim0:
                        extra.update(range(p, min(p + 64, max_lim)))
                    i = (p // 16 + 1) * 16
                else:
                    i += 16
            # 2. Lossless stride-32 detector for any >=64B printable-ASCII run ending >= lim0.
            i = max(0, lim0 - 32)
            while i <= max_lim - 32:
                c0, c1, c2 = data[i], data[i + 15], data[i + 31]
                if (
                    (32 <= c0 <= 126 or c0 in (9, 10, 13))
                    and (32 <= c1 <= 126 or c1 in (9, 10, 13))
                    and (32 <= c2 <= 126 or c2 in (9, 10, 13))
                    and not data[i : i + 32].translate(None, _PRINT_ASCII_BYTES)
                ):
                    p = i + 32
                    while p < max_lim and (32 <= data[p] <= 126 or data[p] in (9, 10, 13)):
                        p += 1
                    if p >= lim0:
                        extra.update(range(p, min(p + 64, max_lim)))
                    i = (p // 32 + 1) * 32
                else:
                    i += 32
            # 3. Non-ASCII valid UTF-8 prefix transitions (up to 4 chunks, advancing past earlier invalid bytes).
            pos_u = 0
            for _ in range(4):
                if pos_u >= max_lim:
                    break
                try:
                    data[pos_u:].decode("utf-8")
                    break
                except UnicodeDecodeError as ue:
                    u_end = pos_u + ue.start
                    if u_end >= lim0 and (u_end - pos_u) >= 32:
                        s_utf = max(lim0, u_end - 4)
                        extra.update(range(s_utf, min(u_end + 64, max_lim)))
                    pos_u = u_end + 1
            if extra:
                offs.extend(sorted(extra))
        for off in offs:
            b0 = data[off]
            btype = b0 & 0x06
            if btype == 6:
                continue
            if btype == 0:
                if off + 5 > len(data) or (data[off + 1] ^ data[off + 3]) != 0xFF or (data[off + 2] ^ data[off + 4]) != 0xFF:
                    continue
            elif btype == 4:
                if (b0 >> 3) > 29 or (data[off + 1] & 0x1F) > 29:
                    continue
            try:
                d_raw = zlib.decompressobj(-15)
                o_raw = d_raw.decompress(data[off:], 2 * 1024 * 1024)
                if len(o_raw) == 2 * 1024 * 1024:
                    return "raw-deflate" if off == 0 else "raw-deflate(embedded)"
                if d_raw.eof:
                    if match_conf(o_raw) is not None:
                        return "raw-deflate" if off == 0 else "raw-deflate(embedded)"
                    if len(o_raw) >= 24 and _check_plain_text_utf8(o_raw) is None:
                        if len(o_raw) >= 64 and len(set(o_raw)) >= 16:
                            return "raw-deflate" if off == 0 else "raw-deflate(embedded)"
                        if len(d_raw.unused_data) <= 16 and (
                            b"\\" in o_raw or b"%" in o_raw or b"0x" in o_raw or b"0X" in o_raw or b"=" in o_raw or len(o_raw) >= 36
                        ):
                            sub_encs, _ = _extract_encoded_payloads(o_raw)
                            for _slbl, sdec in sub_encs:
                                if match_conf(sdec) is not None:
                                    return "raw-deflate" if off == 0 else "raw-deflate(embedded)"
            except Exception:
                pass

    if len(data) >= 18:
        for m_lz in _LZMA_HDR_RE.finditer(data):
            if _is_valid_lzma_alone_stream(data[m_lz.start() :], match_conf):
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
    if s.startswith(b"-----"):
        return s
    m = _SPACED_CMT_PFX_RE.match(s)
    if m:
        s = s[m.end() :]
        return s.lstrip(b"#>;%*").lstrip(b" \t") if s and s[0] in (35, 37, 42, 59, 62) else s
    m = _UNSPACED_CMT_PFX_RE.match(s)
    return s[m.end() :] if m else s


def _clean_js_template(body: bytes) -> bytes:
    if b"${" not in body:
        return body
    return _JS_TMPL_EMPTY_RE.sub(b"", _JS_TMPL_STR_RE.sub(rb"\2", body))


def _extract_multiline_str_bodies(buf: bytes, depth: int = 0) -> list[bytes]:
    """Extract inner bodies of multi-line string literals (`\"\"\"`, `'''`, `` ` ``, `r#*\"`, `R\"(`, `@\"`,
    and C/Python `\\`-continued `\"...\"`/`'...'`) in O(N), descending through Markdown fences and
    up to 3 levels of enclosing decoy delimiters (`R111`/`R112`/`R113-P1-2`/`R114-P2`)."""
    out_bodies: list[bytes] = []
    pos = 0
    n = len(buf)
    while pos < n:
        m = _ML_LIT_START_RE.search(buf, pos)
        if not m:
            break
        me = m.end()
        tok = m.group(0)
        if tok.startswith(b"```"):
            # Consume the fence marker only (`pos = me`) so multi-line strings inside the fence are still extracted!
            pos = me
            continue
        if m.group(1) is not None:
            end_tok = b")" + m.group(1) + b'"'
            j = buf.find(end_tok, me)
            if j < 0:
                pos = me
                continue
            body = buf[me:j]
            pos = j + len(end_tok)
        elif m.group(2) is not None:
            end_tok = b'"' + m.group(2)
            j = buf.find(end_tok, me)
            if j < 0:
                pos = me
                continue
            body = buf[me:j]
            pos = j + len(end_tok)
        elif tok == b'@"':
            cur = me
            j = -1
            while cur < n:
                k = buf.find(b'"', cur)
                if k < 0:
                    break
                if k + 1 < n and buf[k + 1] == 34:
                    cur = k + 2
                    continue
                j = k
                break
            if j < 0:
                pos = me
                continue
            body = buf[me:j].replace(b'""', b'"')
            pos = j + 1
        elif tok in (b'"""', b"'''"):
            j = buf.find(tok, me)
            if j < 0:
                pos = me
                continue
            body = buf[me:j]
            pos = j + 3
        else:
            # Single backtick JS/Go template literal: respect `\` escape parity and never close on a
            # Markdown closing fence (` ``` `) so unpaired inline backticks cannot swallow payloads (`R113-P1-2`).
            cur = me
            j = -1
            while cur < n:
                k = buf.find(b"`", cur)
                if k < 0:
                    break
                if buf[k : k + 3] == b"```" or (k >= 2 and buf[k - 2 : k + 1] == b"```"):
                    cur = k + 1
                    while cur < n and buf[cur] == 96:
                        cur += 1
                    continue
                bs = 0
                bi = k - 1
                while bi >= me and buf[bi] == 92:
                    bs += 1
                    bi -= 1
                if bs & 1:
                    cur = k + 1
                    continue
                j = k
                break
            if j < 0:
                pos = me
                continue
            raw_bt = buf[me:j]
            if b"\\" in raw_bt:
                raw_bt = _UNESC_BT_RE.sub(rb"\1", raw_bt)
            body = _clean_js_template(raw_bt)
            pos = j + 1
        if b"\n" in body and len(body.strip()) >= 16:
            out_bodies.append(body)
            if depth < 3 and (
                b'"""' in body or b"'''" in body or b'@"' in body or b'r"' in body
                or b'r#' in body or b'R"' in body or b'R#' in body or b"`" in body
            ):
                out_bodies.extend(_extract_multiline_str_bodies(body, depth=depth + 1))
    if b"\\\n" in buf or b"\\\r\n" in buf:
        for rx, q, unesc_re in ((_ML_BS_DQ_RE, b'"', _UNESC_DQ_RE), (_ML_BS_SQ_RE, b"'", _UNESC_SQ_RE)):
            pos = 0
            while pos < n:
                m = rx.search(buf, pos)
                if not m:
                    break
                if m.start() > 0 and buf[m.start() - 1 : m.start()] == b"@":
                    pos = m.end()
                    continue
                cur = m.end()
                j = -1
                while cur < n:
                    k = buf.find(q, cur)
                    if k < 0:
                        break
                    bs = 0
                    bi = k - 1
                    while bi >= m.start() + 1 and buf[bi] == 92:
                        bs += 1
                        bi -= 1
                    if bs & 1:
                        cur = k + 1
                        continue
                    j = k
                    break
                if j < 0:
                    pos = m.end()
                    continue
                joined = _BS_NL_RE.sub(b"", buf[m.start() + 1 : j])
                if b"\\" in joined:
                    joined = unesc_re.sub(rb"\1", joined)
                if len(joined.strip()) >= 16:
                    out_bodies.append(joined)
                pos = j + 1
    return out_bodies


def _find_gap_comment(gap: bytes, has_kept: bool) -> int:
    """Return byte offset of first real EOL comment in an unquoted gap, or -1 (`R111-P1-3`/`P1-4`)."""
    if not gap:
        return -1
    best = -1
    m_ws = _GAP_WS_CMT_RE.search(gap)
    if m_ws:
        best = m_ws.start()
    if has_kept:
        m_p = _GAP_POST_CMT_RE.search(gap)
        if m_p and (best < 0 or m_p.start() < best):
            best = m_p.start()
    else:
        if b"//" in gap:
            m_s = _GAP_PRE_SLASH_RE.search(gap)
            if m_s and (best < 0 or m_s.start() < best):
                best = m_s.start()
    return best


def _scan_line_literals(t: bytes) -> tuple[list[tuple[int, int, bytes]], int]:
    """Quote-aware linear O(N) literal & outside-quote EOL-comment scanner (`R108`–`R111`).

    Returns `(lits, comment_start)` where each entry in `lits` is `(start, end, unescaped_body)`
    and `comment_start` is the offset in `t` of the first EOL comment outside quotes (or `-1`).
    """
    if t.count(b'"') < 2 and t.count(b"'") < 2 and t.count(b"`") < 2:
        return [], -1
    lits: list[tuple[int, int, bytes]] = []
    has_kept = False
    comment_start = -1
    pos = 0
    n = len(t)
    while pos < n:
        m = _LIT_START_RE.search(t, pos)
        if not m:
            c_off = _find_gap_comment(t[pos:], has_kept)
            if c_off >= 0:
                comment_start = pos + c_off
            break
        ms, me = m.start(), m.end()
        c_off = _find_gap_comment(t[pos:ms], has_kept)
        if c_off >= 0:
            comment_start = pos + c_off
            break
        body: bytes
        end_pos: int
        if m.group(1) is not None:
            # C++11 raw string `R"tag(...)tag"`
            end_tok = b")" + m.group(1) + b'"'
            j = t.find(end_tok, me)
            if j < 0:
                pos = me
                continue
            body, end_pos = t[me:j], j + len(end_tok)
        elif m.group(2) is not None:
            # Rust raw string `r"..."`, `r#"..."#`, `br"..."`, `cr#"..."#` (0+ `#`, no `\` escape)
            end_tok = b'"' + m.group(2)
            j = t.find(end_tok, me)
            if j < 0:
                pos = me
                continue
            body, end_pos = t[me:j], j + len(end_tok)
        else:
            tok = m.group(0)
            if tok == b'@"':
                # C# verbatim string `@"..."` (`""` escapes `"`)
                cur = me
                j = -1
                while cur < n:
                    k = t.find(b'"', cur)
                    if k < 0:
                        break
                    if k + 1 < n and t[k + 1] == 34:
                        cur = k + 2
                        continue
                    j = k
                    break
                if j < 0:
                    j = t.find(b'"', me)
                if j < 0:
                    pos = me
                    continue
                body = t[me:j].replace(b'""', b'"')
                end_pos = j + 1
            elif tok in (b'"""', b"'''"):
                j = t.find(tok, me)
                if j < 0:
                    pos = me
                    continue
                body, end_pos = t[me:j], j + 3
            else:
                q = tok[-1:]
                cur = me
                j = -1
                used_raw = False
                while cur < n:
                    k = t.find(q, cur)
                    if k < 0:
                        break
                    bs = 0
                    bi = k - 1
                    while bi >= me and t[bi] == 92:
                        bs += 1
                        bi -= 1
                    if bs & 1:
                        cur = k + 1
                        continue
                    j = k
                    break
                if j < 0:
                    j = t.find(q, me)
                    used_raw = True
                if j < 0:
                    pos = me
                    continue
                raw_b = t[me:j]
                if q == b"`":
                    if not used_raw and b"\\" in raw_b:
                        raw_b = _UNESC_BT_RE.sub(rb"\1", raw_b)
                    body = _clean_js_template(raw_b)
                elif not used_raw and b"\\" in raw_b and len(tok) <= 2 and tok[:1] not in (b"r", b"R"):
                    body = (_UNESC_DQ_RE if q == b'"' else _UNESC_SQ_RE).sub(rb"\1", raw_b)
                else:
                    body = raw_b
                end_pos = j + 1
        lits.append((ms, end_pos, body))
        if body and b" " not in body and b"\t" not in body and not _FMT_LIT_RE.match(body):
            has_kept = True
        pos = end_pos
    return lits, comment_start


def _kept_line_lits(lits: list[tuple[int, int, bytes]]) -> list[tuple[int, int, bytes]]:
    if not lits:
        return []
    if len(lits) == 1:
        return lits
    return [it for it in lits if it[2] and b" " not in it[2] and b"\t" not in it[2] and not _FMT_LIT_RE.match(it[2])]


def _strip_str_lit_wrap(s: bytes, strip_bs: bool = False) -> bytes:
    """Convenience single-line wrapper around `_scan_line_literals` for fallback callers."""
    t = s.rstrip(b"\\") if strip_bs else s
    if not t:
        return t
    lits, _ = _scan_line_literals(t)
    kept = _kept_line_lits(lits)
    if not kept:
        return t.rstrip(b",")
    return b"".join(it[2] for it in kept)


def _partition_block_comments(data: bytes) -> list[bytes]:
    """Partition `data` by block-comment nesting depth in linear O(N) time (`R107 P0-2`)."""
    if not (
        (b"/*" in data and b"*/" in data)
        or (b"/-" in data and b"-/" in data)
        or (b"{-" in data and b"-}" in data)
        or (b"<!--" in data and b"-->" in data)
    ):
        return [data]
    depth_parts: dict[int, list[bytes]] = {0: []}
    stack: list[bytes] = []
    pos = 0
    for m in _BLK_DELIM_RE.finditer(data):
        tok = m.group(0)
        s, e = m.start(), m.end()
        if not stack:
            closer = _BLK_OPEN_TO_CLOSE.get(tok)
            if closer is not None:
                depth_parts[0].append(data[pos:s])
                stack.append(closer)
                depth_parts.setdefault(1, [])
                pos = e
        else:
            top = stack[-1]
            if tok == top:
                d = len(stack)
                seg = data[pos:s]
                if seg.strip():
                    depth_parts[d].append(seg)
                    depth_parts[d].append(b"\n")
                stack.pop()
                depth_parts[len(stack)].append(b" ")
                pos = e
            else:
                closer = _BLK_OPEN_TO_CLOSE.get(tok)
                if closer is not None and closer == top and top in _BLK_NESTABLE:
                    d = len(stack)
                    depth_parts[d].append(data[pos:s])
                    stack.append(closer)
                    depth_parts.setdefault(len(stack), [])
                    pos = e
    if pos < len(data):
        depth_parts[len(stack)].append(data[pos:])
    out_bufs: list[bytes] = []
    for d in sorted(depth_parts):
        buf = b"".join(depth_parts[d])
        if d == 0 or len(buf.strip()) >= 16:
            out_bufs.append(buf)
    return out_bufs


def _decode_hex_word_tokens(raw: bytes, out: list[tuple[str, bytes]]) -> None:
    """Decode `0x...` u8/u16/u32/u64 word arrays in both big- and little-endian (`R107 P0-2`)."""
    hs: list[bytes] = []
    for tok in re.split(rb"[\s,]+", raw.strip()):
        if not tok:
            continue
        t = tok[2:] if tok.startswith((b"0x", b"0X")) else tok
        t = _HEX_WORD_SFX_RE.sub(b"", t).replace(b"_", b"")
        if not t or len(t) > 16 or t.translate(None, _HEX_CHARS):
            return
        hs.append(t)
    if len(hs) < 3:
        return
    mx = max(len(h) for h in hs)
    w = 1 if mx <= 2 else (2 if mx <= 4 else (4 if mx <= 8 else 8))
    if len(hs) * w < (6 if w == 1 else 12):
        return
    try:
        vals = [int(h, 16) for h in hs]
    except ValueError:
        return
    if w == 1:
        out.append(("hex-array", bytes(vals)))
        return
    be = b"".join(v.to_bytes(w, "big") for v in vals)
    le = b"".join(v.to_bytes(w, "little") for v in vals)
    out.append(("hex-word-array-be", be))
    if le != be:
        out.append(("hex-word-array-le", le))


def _is_plain_ident_token(tok: bytes) -> bool:
    return (not tok.translate(None, _PLAIN_ALPHA_UNDER)) and (tok.islower() or tok.isupper())


def _extract_encoded_payloads(data: bytes) -> tuple[list[tuple[str, bytes]], bool]:
    """Single-pass `O(N)` comment-stripping token accumulator + inline/escape decoders."""
    out: list[tuple[str, bytes]] = []
    depth_exceeded = False
    if len(data) < 16:
        return out, False

    # 1. UTF-16 & UTF-32 across ALL parities regardless of BOM/NUL ratio.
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

    if _ASCII_RUN16_RE.search(data) is None:
        return out, False

    # Partition `data` by block-comment nesting depth (`/* */`, nested `/- -/` / `{- -}`, `<!-- -->`)
    # so BOTH inter-chunk comments AND payloads hidden at any nesting depth are decoded in O(N) total bytes.
    depth_bufs = _partition_block_comments(data)

    # 3. Framed Ascii85 `<~...~>` on raw `data` (catches both bare and commented `<~...~>`).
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
    covered_toks: set[bytes] = set()

    def _add_quoted_group(grp: list[bytes]) -> None:
        if len(grp) < 2:
            return
        j = b"".join(grp)
        if len(j) >= MIN_B64_BLOCK_LEN and not _is_plain_ident_token(j):
            b64_groups.append(list(grp))
        if len(j) >= MIN_HEX_BLOCK_LEN and not j.translate(None, _HEX_CHARS):
            hex_groups.append(list(grp))
        if len(j) >= 40 and not j.translate(None, _B32_CHARS):
            b32_groups.append(list(grp))

    def _scan_text_buf(buf: bytes, collect_eol: bool = True, extract_ml: bool = True, run_escapes: bool = True) -> None:
        ml_bodies: list[bytes] = []
        if extract_ml and (
            b'"""' in buf or b"'''" in buf or b"`" in buf or b'r"' in buf or b'r#' in buf
            or b'R"' in buf or b'R#' in buf or b'@"' in buf or b"\\\n" in buf or b"\\\r\n" in buf
        ):
            ml_bodies = _extract_multiline_str_bodies(buf)
        # 2. `\xHH`, `\uXXXX`/`\u{...}`, `\OOO`, `0x`/`0X`/`N'h`, comma/space decimal arrays, `%HH`, QP, UTF-7.
        if run_escapes and b"\\" in buf:
            if b"\\x" in buf and buf.count(b"\\x") >= 6:
                for m in _BSX_HEX_RE.finditer(buf):
                    try:
                        out.append(("hex-escape", bytes.fromhex(b"".join(_BSX_PAIR_RE.findall(m.group(0))).decode("ascii"))))
                    except ValueError:
                        pass
            if b"\\u" in buf and buf.count(b"\\u") >= 6:
                for m in _UNI_ESC_RE.finditer(buf):
                    try:
                        chars = [chr(int((g1 or g2).decode("ascii"), 16)) for g1, g2 in _UNI_TOK_RE.findall(m.group(0))]
                        if chars:
                            out.append(("unicode-esc", "".join(chars).encode("utf-8", errors="ignore")))
                    except Exception:
                        pass
            for m in _OCT_ESC_RE.finditer(buf):
                try:
                    bs = bytes(int(tok, 8) for tok in _OCT_TOK_RE.findall(m.group(0)) if int(tok, 8) <= 255)
                    if bs:
                        out.append(("octal-esc", bs))
                except ValueError:
                    pass

        if run_escapes and (b"0x" in buf or b"0X" in buf or b"'h" in buf or b"'H" in buf):
            ox_cnt = buf.count(b"0x") + buf.count(b"0X")
            if ox_cnt >= 6:
                for m in _ZEROX_ARR_RE.finditer(buf):
                    try:
                        vals = [int(t.replace(b"_", b""), 16) for t in re.split(rb"[\s,]+", m.group(0).strip()) if t]
                        if all(0 <= v <= 255 for v in vals):
                            out.append(("hex-array", bytes(vals)))
                    except ValueError:
                        pass
            if ox_cnt >= 3:
                for m in _ZEROX_WORD_ARR_RE.finditer(buf):
                    _decode_hex_word_tokens(m.group(0), out)
            for m in _LONG_0X_HEX_RE.finditer(buf):
                h = m.group(1).replace(b"_", b"")
                if len(h) >= 48:
                    try:
                        out.append(("hex-literal", bytes.fromhex((b"0" + h if len(h) % 2 else h).decode("ascii"))))
                    except ValueError:
                        pass

        has_dec_cand = run_escapes and (
            (buf.count(b",") >= 5 and _DEC_ARR_COMMA_PRE_RE.search(buf) is not None)
            or (b" " in buf and _DEC_ARR_SPACE_PRE_RE.search(buf) is not None)
        )
        if has_dec_cand:
            for m in _DEC_ARR_RE.finditer(buf):
                try:
                    vals = [int(t) for t in re.split(rb"[\s,]+", m.group(0).strip()) if t]
                    if len(vals) >= 6 and all(0 <= v <= 255 for v in vals):
                        out.append(("dec-array", bytes(vals)))
                except ValueError:
                    pass

        if run_escapes and b"%" in buf and buf.count(b"%") >= 6:
            for m in _PCT_ESC_RE.finditer(buf):
                if m.group(0).count(b"%") >= 6:
                    try:
                        out.append(("url-pct", urllib.parse.unquote_to_bytes(m.group(0))))
                    except Exception:
                        pass

        if run_escapes and b"=" in buf and buf.count(b"=") >= 6 and _QP_PRE_RE.search(buf) is not None:
            for m in _QP_ESC_RE.finditer(buf):
                seg = m.group(0)
                if len(_QP_PRE_RE.findall(seg)) >= 6:
                    try:
                        qp_dec = quopri.decodestring(seg)
                        if qp_dec and qp_dec != seg:
                            out.append(("quoted-printable", qp_dec))
                    except Exception:
                        pass

        if run_escapes and b"+" in buf:
            for m in _UTF7_RUN_RE.finditer(buf):
                tok = m.group(0)
                try:
                    u7 = tok.decode("utf-7", errors="ignore").encode("utf-8")
                    if len(u7) >= 6 and u7 != tok:
                        out.append(("utf-7", u7))
                except Exception:
                    pass

        # 4a. Adjacent quoted chunks (100% linear O(N), zero NFA backtrack!).
        if buf.count(b'"') >= 4 or buf.count(b"'") >= 4 or buf.count(b"`") >= 4:
            cur_q: list[bytes] = []
            last_end = -1
            for mq in _QUOTED_CHUNK_RE.finditer(buf):
                qpart = mq.group(2)
                gap_ok = False
                if last_end >= 0 and (mq.start() - last_end) <= 512:
                    g = buf[last_end : mq.start()]
                    if b"#" in g or b"//" in g or b"--" in g or b";" in g or b"%" in g:
                        g = _QGAP_CMT_RE.sub(b"", g)
                    gap_ok = not g.translate(None, _QGAP_CHARS)
                if gap_ok:
                    cur_q.append(qpart)
                else:
                    if len(cur_q) >= 2 and b"=" not in b"".join(cur_q[:-1]):
                        L0 = len(cur_q[0])
                        if all(len(p) % 4 == 0 for p in cur_q[:-1]) or (len(cur_q) > 4 and L0 >= 40 and all(len(p) == L0 for p in cur_q[:-1])):
                            covered_toks.update(cur_q)
                    _add_quoted_group(cur_q)
                    cur_q = [qpart]
                last_end = mq.end()
                if qpart.endswith(b"=") and len(cur_q) >= 2:
                    _add_quoted_group(cur_q)
                    cur_q = []
                    last_end = -1
            if len(cur_q) >= 2 and b"=" not in b"".join(cur_q[:-1]):
                L0 = len(cur_q[0])
                if all(len(p) % 4 == 0 for p in cur_q[:-1]) or (len(cur_q) > 4 and L0 >= 40 and all(len(p) == L0 for p in cur_q[:-1])):
                    covered_toks.update(cur_q)
            _add_quoted_group(cur_q)

        # 4b. Single-pass `O(N)` comment-stripping token accumulator (runs BEFORE inline
        #     `_NONWS_36_RE` so uniform multi-line string blocks like `CrossOracleS*.lean` populate
        #     `covered_toks` and avoid O(N) redundant per-line base64/raw-deflate decodes!).
        cur_b64: list[bytes] = []
        cur_b64_nosh: list[bytes] = []
        nosh_hits = 0
        cur_hex: list[bytes] = []
        cur_hexw: list[bytes] = []
        hexw_cmt_hits = 0
        cur_b32: list[bytes] = []
        cur_b85: list[bytes] = []
        cur_a85: list[bytes] = []
        cur_b85_n: list[bytes] = []
        cur_a85_n: list[bytes] = []
        cur_b85_eq: list[bytes] = []
        cur_a85_eq: list[bytes] = []
        eq85_hits = 0
        cur_b85_eol: list[bytes] = []
        cur_a85_eol: list[bytes] = []
        eol85_hits = 0
        cur_shex: list[bytes] = []
        blank_hex_gap = 0
        eol_cmt_lines: list[bytes] = []
        # Dynamic per-column multi-literal streams: keys 0..63 = column idx, -1 = last column,
        # -2 = trailing bare token after quotes (`# "note" <b64>`). Deduped at flush (`R112`/`R113-P2-1`).
        col_cur: dict[int, list[bytes]] = {}
        col_blocks: list[bytes] = []
        seen_col_blks: set[bytes] = set()

        def _flush_col(idx: int) -> None:
            blk = col_cur.pop(idx, None)
            if blk:
                if (len(blk) >= 2 and sum(len(x) for x in blk) >= 16) or (len(blk) == 1 and len(blk[0]) >= 36):
                    joined_blk = b"\n".join(blk)
                    if joined_blk not in seen_col_blks:
                        seen_col_blks.add(joined_blk)
                        col_blocks.append(joined_blk)

        def _flush_all_cols() -> None:
            if col_cur:
                for ci in list(col_cur):
                    _flush_col(ci)

        def _flush_b85_buf(b_buf: list[bytes], dst: list[list[bytes]], is_a85: bool) -> None:
            if not b_buf:
                return
            j = b"".join(b_buf)
            if len(j) >= 36 and j.translate(None, _B64_CHARS):
                if (len(set(_A85_PUNCT_RE.findall(j))) >= 2) if is_a85 else (_B85_PUNCT_RE.search(j) is not None):
                    dst.append(list(b_buf))
            b_buf.clear()

        def _flush(which: str = "all") -> None:
            nonlocal blank_hex_gap, nosh_hits, eq85_hits, eol85_hits, hexw_cmt_hits
            if which == "all" and not (
                cur_b64 or cur_b64_nosh or cur_hex or cur_hexw or cur_b32
                or cur_b85 or cur_a85 or cur_b85_n or cur_a85_n
                or cur_b85_eq or cur_a85_eq or cur_b85_eol or cur_a85_eol or cur_shex
            ):
                return
            if which in ("all", "text", "b64") and cur_b64:
                j64 = b"".join(cur_b64)
                if len(j64) >= MIN_B64_BLOCK_LEN and not _is_plain_ident_token(j64):
                    if len(cur_b64) > 4 and b"=" not in b"".join(cur_b64[:-1]):
                        L1 = len(cur_b64[1])
                        if L1 >= 40 and abs(len(cur_b64[0]) - L1) <= 2 and all(len(p) == L1 for p in cur_b64[1:-1]):
                            covered_toks.update(cur_b64)
                    b64_groups.append(list(cur_b64))
                cur_b64.clear()
            if which in ("all", "text", "b64n") and cur_b64_nosh:
                if nosh_hits > 0 and (len(cur_b64_nosh) <= 24 or nosh_hits * 2 >= len(cur_b64_nosh)):
                    j64n = b"".join(cur_b64_nosh)
                    if len(j64n) >= MIN_B64_BLOCK_LEN and not _is_plain_ident_token(j64n):
                        b64_groups.append(list(cur_b64_nosh))
                cur_b64_nosh.clear()
                nosh_hits = 0
            if which in ("all", "text", "hex") and cur_hex:
                if sum(len(x) for x in cur_hex) >= MIN_HEX_BLOCK_LEN:
                    hex_groups.append(list(cur_hex))
                cur_hex.clear(); blank_hex_gap = 0
            if which in ("all", "text", "hexw") and cur_hexw:
                if hexw_cmt_hits > 0:
                    _decode_hex_word_tokens(b" ".join(cur_hexw), out)
                cur_hexw.clear()
                hexw_cmt_hits = 0
            if which in ("all", "text", "b32") and cur_b32:
                if sum(len(x) for x in cur_b32) >= 40:
                    b32_groups.append(list(cur_b32))
                cur_b32.clear()
            if which in ("all", "b85"):
                _flush_b85_buf(cur_b85, b85_groups, False)
            if which in ("all", "a85"):
                _flush_b85_buf(cur_a85, a85_groups, True)
            if which in ("all", "b85n"):
                _flush_b85_buf(cur_b85_n, b85_groups, False)
            if which in ("all", "a85n"):
                _flush_b85_buf(cur_a85_n, a85_groups, True)
            if which in ("all", "b85e"):
                if eq85_hits > 0:
                    _flush_b85_buf(cur_b85_eq, b85_groups, False)
                else:
                    cur_b85_eq.clear()
                if not cur_a85_eq:
                    eq85_hits = 0
            if which in ("all", "a85e"):
                if eq85_hits > 0:
                    _flush_b85_buf(cur_a85_eq, a85_groups, True)
                else:
                    cur_a85_eq.clear()
                if not cur_b85_eq:
                    eq85_hits = 0
            if which in ("all", "b85l"):
                if eol85_hits > 0:
                    _flush_b85_buf(cur_b85_eol, b85_groups, False)
                else:
                    cur_b85_eol.clear()
                if not cur_a85_eol:
                    eol85_hits = 0
            if which in ("all", "a85l"):
                if eol85_hits > 0:
                    _flush_b85_buf(cur_a85_eol, a85_groups, True)
                else:
                    cur_a85_eol.clear()
                if not cur_b85_eol:
                    eol85_hits = 0
            if which in ("all", "text", "shex") and cur_shex:
                j = b"".join(cur_shex)
                if len(j) >= 12 and len(j) % 2 == 0:
                    try:
                        out.append(("spaced-hex", bytes.fromhex(j.decode("ascii"))))
                    except ValueError:
                        pass
                cur_shex.clear()

        def _has_b64_signal(toks: list[bytes]) -> bool:
            if len(toks) >= 4:
                return True
            if all(len(t) >= 8 and t.isupper() and not t.translate(None, _B32_CHARS) for t in toks):
                return True
            return any(not _is_plain_ident_token(t) and not (t[:1].isupper() and t[1:].islower() and t.isalpha()) for t in toks)

        for ln in buf.splitlines():
            s_raw = ln.strip()
            if not s_raw:
                for k in ("b64", "b64n", "b32", "hexw", "b85", "a85", "b85n", "a85n", "b85e", "a85e", "b85l", "a85l", "shex"):
                    _flush(k)
                _flush_all_cols()
                if cur_hex:
                    if blank_hex_gap == 0:
                        blank_hex_gap = 1
                    else:
                        _flush("hex")
                continue

            # Lossless fast-skip ONLY when RHS after last `:`/`=`/`<` still has spaces AND no comment/quote/spaced-b64/hex.
            has_cmt_tok = b"#" in s_raw or b"//" in s_raw or b"--" in s_raw or b";" in s_raw or b"%" in s_raw
            is_cmt_lead = s_raw[0] in _CMT_LEAD_BYTES
            has_ws = b" " in s_raw or b"\t" in s_raw
            if has_ws and not is_cmt_lead and not has_cmt_tok:
                rhs_idx = max(s_raw.rfind(b":"), s_raw.rfind(b"="), s_raw.rfind(b"<"))
                rhs = s_raw[rhs_idx + 1 :].strip() if rhs_idx >= 0 else s_raw
                if b" " in rhs and b'"' not in s_raw and b"'" not in s_raw and b"`" not in s_raw and b"0x" not in s_raw and b"0X" not in s_raw:
                    sp0 = rhs.find(b" ")
                    if sp0 not in (2, 4, 8) and rhs.strip(_LINE_TRIM).translate(None, _B64_SP_CHARS):
                        _flush()
                        _flush_all_cols()
                        continue

            # Quote-aware string-literal & EOL-comment tokenization (`R111-P1-3`/`P1-4`/`P1-5`):
            # Run `_scan_line_literals` ONCE on lines with >=2 matching quotes so `%`/`#`/`//`/`--`/`;`
            # inside quotes never truncate the line, and emit independent column streams (`col_lines`)
            # for multi-literal lines & trailing bare comment payloads (`# "note" <b64>`).
            has_quoted = s_raw.count(b'"') >= 2 or s_raw.count(b"'") >= 2 or s_raw.count(b"`") >= 2
            q_lits: list[tuple[int, int, bytes]] = []
            q_kept: list[tuple[int, int, bytes]] = []
            q_joined_raw: bytes | None = None
            q_joined_b85: bytes | None = None
            if has_quoted:
                q_src = _strip_comment_prefix(s_raw) if is_cmt_lead else s_raw
                q_lits, q_cmt_pos = _scan_line_literals(q_src)
                if q_cmt_pos >= 0:
                    s_nocom = q_src[:q_cmt_pos].strip() if not is_cmt_lead else s_raw
                    if collect_eol and not is_cmt_lead:
                        m_eol = _ANY_EOL_CMT_RE.search(q_src[q_cmt_pos:])
                        if m_eol:
                            tail = m_eol.group(1).strip()
                            if tail:
                                eol_cmt_lines.append(tail)
                else:
                    s_nocom = s_raw
                if q_lits:
                    q_kept = _kept_line_lits(q_lits)
                    if q_kept:
                        q_joined_raw = b"".join(it[2] for it in q_kept)
                        q_joined_b85 = (
                            b"".join(it[2].rstrip(b"\\") for it in q_kept)
                            if b"\\" in q_joined_raw
                            else q_joined_raw
                        )
                    if collect_eol:
                        nk = len(q_kept)
                        if nk >= 2:
                            lim_k = min(nk, 64)
                            for ci in range(lim_k):
                                col_cur.setdefault(ci, []).append(q_kept[ci][2])
                            if len(col_cur) > lim_k:
                                for ci in [k for k in col_cur if k >= lim_k]:
                                    _flush_col(ci)
                            col_cur.setdefault(-1, []).append(q_kept[-1][2])
                        elif col_cur:
                            for ci in [k for k in col_cur if k != -2]:
                                _flush_col(ci)
                        q_end_lim = q_cmt_pos if q_cmt_pos >= 0 else len(q_src)
                        after_raw = q_src[q_lits[-1][1] : q_end_lim].strip()
                        if (
                            len(after_raw) >= 4
                            and b" " not in after_raw
                            and b"\t" not in after_raw
                            and b'"' not in after_raw
                            and b"'" not in after_raw
                            and b"`" not in after_raw
                        ):
                            col_cur.setdefault(-2, []).append(after_raw)
                        elif -2 in col_cur:
                            _flush_col(-2)
                elif collect_eol:
                    _flush_all_cols()
            else:
                if collect_eol:
                    _flush_all_cols()
                # Fast path for lines without >=2 quotes: collect EOL comments & strip `_WS_EOL_CMT_RE`.
                if collect_eol and has_cmt_tok and not is_cmt_lead and (
                    has_ws or b"#" in s_raw or b";" in s_raw or b"%" in s_raw
                    or b"=" in s_raw.rstrip(b"=") or s_raw.translate(None, _B64_CHARS)
                ):
                    m_eol = _ANY_EOL_CMT_RE.search(s_raw)
                    if m_eol:
                        tail = m_eol.group(1).strip()
                        if tail:
                            eol_cmt_lines.append(tail)
                s_nocom = _WS_EOL_CMT_RE.sub(b"", s_raw).strip() if (has_cmt_tok and has_ws) else s_raw

            # Track 1 Base85/Ascii85 (raw): preserves `#`, `>`, `-`, `=`, `;`, `%`, `*` as Base85 data chars
            # (`b85_w7_hash`) AND keeps `"`/`'`/`, `/`z` untouched on Ascii85 (`a85_z_bare`, R107 `P0-2`).
            b85_raw = s_nocom
            if has_ws and b":" in s_raw:
                cpos = s_raw.find(b":")
                wspos = s_raw.find(b" ")
                tpos = s_raw.find(b"\t")
                first_ws = min(wspos, tpos) if (wspos >= 0 and tpos >= 0) else max(wspos, tpos)
                if 0 < cpos < first_ws:
                    b85_raw = _YAML_B85_PREFIX_RE.sub(b"", s_raw).strip()
                    if has_cmt_tok and not has_quoted and (b" " in b85_raw or b"\t" in b85_raw):
                        b85_raw = _WS_EOL_CMT_RE.sub(b"", b85_raw).strip()
            if b85_raw and b" " not in b85_raw and b"\t" not in b85_raw:
                sc85 = b85_raw.rstrip(b",").strip(b"\"'")
                if sc85 and not (covered_toks and sc85 in covered_toks) and not sc85.translate(None, _B85_CHARS):
                    cur_b85.append(sc85)
                elif cur_b85:
                    _flush("b85")
                if not (covered_toks and b85_raw in covered_toks) and not b85_raw.translate(None, _A85_CHARS):
                    cur_a85.append(b85_raw)
                elif cur_a85:
                    _flush("a85")
            else:
                if cur_b85: _flush("b85")
                if cur_a85: _flush("a85")

            # Track 2 Base85/Ascii85 (normalized): strip ONE leading comment marker (`#`, `//`, `--`, `;`, `>`,
            # `%`, `*`, or spaced `- `) BEFORE EOL comments, then spaced/quoted assignment/YAML prefix.
            if is_cmt_lead:
                b85_n = _ONE_CMT_PFX_RE.sub(b"", s_raw, count=1)
                if has_cmt_tok and not has_quoted and (b" " in b85_n or b"\t" in b85_n):
                    b85_n = _WS_EOL_CMT_RE.sub(b"", b85_n).strip()
            else:
                b85_n = s_nocom
            b85_n_pre = b85_n
            if q_joined_raw is not None:
                sc85_n = q_joined_raw
                sc85_b85 = q_joined_b85 if q_joined_b85 is not None else sc85_n
            else:
                if (b":" in b85_n or b"=" in b85_n or b"<<" in b85_n) and (
                    b" " in b85_n or b"\t" in b85_n or b'"' in b85_n or b"'" in b85_n or b"`" in b85_n
                ):
                    b85_n = _ASSIGN_YAML_PREFIX_RE.sub(b"", b85_n).strip()
                sc85_n = b85_n.rstrip(b",")
                sc85_b85 = sc85_n.strip(b"\"'").rstrip(b"\\") if (b'"' in sc85_n or b"'" in sc85_n or sc85_n.endswith(b"\\")) else sc85_n
                if has_cmt_tok and b"//" in sc85_b85:
                    sc85_b85 = sc85_b85.split(b"//", 1)[0]
            b85_n_valid = bool(
                sc85_b85 and b" " not in sc85_b85 and b"\t" not in sc85_b85
                and not (covered_toks and sc85_b85 in covered_toks)
                and not sc85_b85.translate(None, _B85_CHARS)
            )
            if b85_n_valid:
                cur_b85_n.append(sc85_b85)
            elif cur_b85_n:
                _flush("b85n")
            a85_n_valid = bool(
                sc85_n and b" " not in sc85_n and b"\t" not in sc85_n
                and not (covered_toks and sc85_n in covered_toks)
                and not sc85_n.translate(None, _A85_CHARS)
            )
            if a85_n_valid:
                cur_a85_n.append(sc85_n)
            elif cur_a85_n:
                _flush("a85n")

            # Track 3 Base85/Ascii85 (unspaced `=`/`:=`/`+=` assignment & trailing `\`, R107 `P0-2`):
            # Reuses Track 2 validity booleans when unchanged; gated by `eq85_hits > 0`.
            if q_joined_raw is None and (b":" in b85_n_pre or b"=" in b85_n_pre or b"<<" in b85_n_pre or b85_n_pre.endswith(b"\\")):
                b85_eq = _ASSIGN_YAML_PREFIX_RE.sub(b"", b85_n_pre).strip() if (b":" in b85_n_pre or b"=" in b85_n_pre or b"<<" in b85_n_pre) else b85_n_pre
                sc85_eq = b85_eq.rstrip(b"\\").rstrip(b",")
            else:
                sc85_eq = sc85_n
            if sc85_eq == sc85_n:
                if b85_n_valid: cur_b85_eq.append(sc85_b85)
                elif cur_b85_eq: _flush("b85e")
                if a85_n_valid: cur_a85_eq.append(sc85_n)
                elif cur_a85_eq: _flush("a85e")
            elif sc85_eq and b" " not in sc85_eq and b"\t" not in sc85_eq and not (covered_toks and sc85_eq in covered_toks):
                eq85_hits += 1
                if not sc85_eq.translate(None, _B85_CHARS): cur_b85_eq.append(sc85_eq)
                elif cur_b85_eq: _flush("b85e")
                if not sc85_eq.translate(None, _A85_CHARS): cur_a85_eq.append(sc85_eq)
                elif cur_a85_eq: _flush("a85e")
            else:
                if cur_b85_eq: _flush("b85e")
                if cur_a85_eq: _flush("a85e")

            # Track 4 Base85/Ascii85 (unspaced `--c`/`---c` / `//c`/`///c` EOL comments, R107/R110/R111-P2-4):
            # Operates on raw `s_raw` (preserving leading `%`/`#`/`;` and internal quotes/backticks on
            # bare Base85/Ascii85 lines); gated by `eol85_hits > 0`.
            if has_cmt_tok and (b"--" in s_raw or b"//" in s_raw):
                b85_eol = _B85_UNSPACED_EOL_RE.sub(b"", s_raw).strip()
                sc85_eol = b85_eol.rstrip(b",")
            else:
                sc85_eol = sc85_n
            if sc85_eol == sc85_n:
                if b85_n_valid: cur_b85_eol.append(sc85_b85)
                elif cur_b85_eol: _flush("b85l")
                if a85_n_valid: cur_a85_eol.append(sc85_n)
                elif cur_a85_eol: _flush("a85l")
            elif sc85_eol and b" " not in sc85_eol and b"\t" not in sc85_eol and not (covered_toks and sc85_eol in covered_toks):
                eol85_hits += 1
                if not sc85_eol.translate(None, _B85_CHARS): cur_b85_eol.append(sc85_eol)
                elif cur_b85_eol: _flush("b85l")
                if not sc85_eol.translate(None, _A85_CHARS): cur_a85_eol.append(sc85_eol)
                elif cur_a85_eol: _flush("a85l")
            else:
                if cur_b85_eol: _flush("b85l")
                if cur_a85_eol: _flush("a85l")

            # Strip leading comment prefix BEFORE EOL comment stripping so `; ; <chunk>`, `; <chunk> ; cmt`,
            # and `; //chunk` keep their payload intact (`R106 P0-1`).
            if q_joined_b85 is not None:
                cand_t = q_joined_b85
            else:
                if is_cmt_lead:
                    cand = _strip_comment_prefix(s_raw)
                    if has_cmt_tok and not has_quoted and (b" " in cand or b"\t" in cand):
                        cand = _WS_EOL_CMT_RE.sub(b"", cand).strip()
                else:
                    cand = s_nocom
                if not cand or (cand[0] in (45, 96) and cand.startswith((b"-----", b"```"))):
                    _flush("text"); continue
                cand_norm = cand
                if (b":" in cand_norm or b"=" in cand_norm or b"<<" in cand_norm) and (
                    b" " in cand_norm
                    or b"\t" in cand_norm
                    or b"=" in cand_norm.rstrip(b"=")
                    or cand_norm.translate(None, _B64_CHARS)
                ):
                    cand_norm = _ASSIGN_YAML_PREFIX_RE.sub(b"", cand_norm).strip()
                cand_t = cand_norm
                if has_cmt_tok:
                    if b"#" in cand_t:
                        cand_t = cand_t.split(b"#", 1)[0]
                    if b";" in cand_t:
                        cand_t = cand_t.split(b";", 1)[0]
                    if b"%" in cand_t:
                        cand_t = cand_t.split(b"%", 1)[0]
            cand_s = cand_t.strip()
            if not cand_s:
                _flush("text"); continue

            # Commented multi-line `0x...` hex word array accumulator (`u8`/`u16`/`u32`/`u64`, BE & LE).
            if b"0x" in cand_s or b"0X" in cand_s:
                cand_hw = cand_s.strip(b" \t\r()[]{}")
                if _ZEROX_LINE_RE.match(cand_hw):
                    cur_hexw.append(cand_hw)
                    if has_cmt_tok:
                        hexw_cmt_hits += 1
                elif cur_hexw:
                    _flush("hexw")
            elif cur_hexw:
                _flush("hexw")

            if b'"' in cand_s or b"'" in cand_s or b"`" in cand_s:
                cand_u = _strip_str_lit_wrap(cand_s, strip_bs=True)
            else:
                cand_u = cand_s
            sc = cand_u.strip(_LINE_TRIM)
            if not sc or (covered_toks and sc in covered_toks):
                _flush("text"); continue

            sc_ns = sc
            if has_cmt_tok and (b"//" in sc or b"--" in sc):
                sc_ns = _UNSPACED_EOL_CMT_RE.sub(b"", sc).strip(_LINE_TRIM)
                if b'"' in sc_ns or b"'" in sc_ns or b"`" in sc_ns:
                    sc_ns = _strip_str_lit_wrap(sc_ns, strip_bs=True).strip(_LINE_TRIM)
                if sc_ns and not sc_ns.translate(None, _B64_CHARS):
                    cur_b64_nosh.append(sc_ns)
                    if sc_ns != sc:
                        nosh_hits += 1
                    if sc_ns.endswith(b"="): _flush("b64n")
                elif cur_b64_nosh:
                    _flush("b64n")
            elif not sc.translate(None, _B64_CHARS):
                cur_b64_nosh.append(sc)
                if sc.endswith(b"="): _flush("b64n")
            elif cur_b64_nosh:
                _flush("b64n")

            if b" " in sc or b"\t" in sc:
                if (
                    len(sc) >= 5
                    and (sc[2:3] in (b" ", b"\t") or sc[4:5] in (b" ", b"\t") or sc[8:9] in (b" ", b"\t"))
                    and _SPACED_HEX_LINE_RE.match(sc)
                ):
                    cur_shex.append(b"".join(sc.split()))
                    if cur_b64: _flush("b64")
                    if cur_hex: _flush("hex")
                    if cur_b32: _flush("b32")
                    continue
                if cur_shex: _flush("shex")
                if len(sc) >= 5 and not sc.translate(None, _B64_SP_CHARS) and _SPACED_B64_LINE_RE.match(sc):
                    toks = sc.split()
                    if _has_b64_signal(toks):
                        sc_joined = b"".join(toks)
                        if sc_ns == sc or b" " in sc_ns or b"\t" in sc_ns:
                            sc_ns = sc_joined
                        sc = sc_joined
                    elif sc_ns != sc and b" " not in sc_ns and b"\t" not in sc_ns:
                        if cur_b64: _flush("b64")
                    else:
                        if cur_b64: _flush("b64")
                        if cur_hex: _flush("hex")
                        if cur_b32: _flush("b32")
                        continue
                elif sc_ns != sc and b" " not in sc_ns and b"\t" not in sc_ns:
                    if cur_b64: _flush("b64")
                else:
                    if cur_b64: _flush("b64")
                    if cur_hex: _flush("hex")
                    if cur_b32: _flush("b32")
                    continue
            else:
                if cur_shex: _flush("shex")

            if sc.translate(None, _B64_CHARS):
                if cur_b64: _flush("b64")
            else:
                cur_b64.append(sc)
                if sc.endswith(b"="):
                    _flush("b64")
            sc_hex = sc_ns
            if sc_hex.startswith((b"0x", b"0X")):
                sc_hex = _HEX_WORD_SFX_RE.sub(b"", sc_hex[2:])
            elif b"'h" in sc_hex or b"'H" in sc_hex:
                m_vh = _VERILOG_HEX_PFX_RE.match(sc_hex)
                if m_vh:
                    sc_hex = m_vh.group(1)
            if b"_" in sc_hex:
                sc_hex = sc_hex.replace(b"_", b"")
            if sc_hex and not sc_hex.translate(None, _HEX_CHARS):
                cur_hex.append(sc_hex); blank_hex_gap = 0
            elif cur_hex:
                _flush("hex")
            if sc_ns and not sc_ns.translate(None, _B32_CHARS):
                cur_b32.append(sc_ns)
                if sc_ns.endswith(b"="):
                    _flush("b32")
            elif cur_b32:
                _flush("b32")
        _flush()
        _flush_all_cols()
        if ml_bodies:
            _scan_text_buf(b"\n\n".join(ml_bodies), collect_eol=False, extract_ml=False)
        if collect_eol:
            if eol_cmt_lines:
                eol_buf = b"\n".join(eol_cmt_lines)
                if len(eol_buf) >= 16:
                    _scan_text_buf(eol_buf, collect_eol=False, extract_ml=False)
            for blk_buf in col_blocks:
                _scan_text_buf(blk_buf, collect_eol=False, extract_ml=False, run_escapes=False)

    for d_buf in depth_bufs:
        _scan_text_buf(d_buf)

    if b"base64," in data:
        for m in _DATA_URI_B64_RE.finditer(data):
            b64_groups.append([m.group(1)])

    # 4c. Single-pass inline >=36-char non-whitespace token scan (skips tokens already in `covered_toks`!).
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

    def _group_variants(group: list[bytes], min_single: int, align: int = 4) -> list[bytes]:
        joined = b"".join(group)
        n = len(group)
        if n <= 1:
            return [joined]
        if n > 4 and b"=" not in b"".join(group[:-1]):
            if len(joined) % align != 1 and all(len(p) % align == 0 for p in group[:-1]):
                return [joined]
            L1 = len(group[1])
            if L1 >= 1 and all(len(p) == L1 for p in group[1:-1]):
                step = L1 % align
                period = align // (2 if (align == 4 and step == 2) else (4 if (align == 8 and step == 4) else (2 if (align == 8 and step in (2, 6)) else 1)))
                k_lim = period if len(group[0]) == L1 else min(period + 1, n)
                res = [b"".join(group[k:]) for k in range(min(k_lim, n))]
                res.extend(b"".join(group[k:-1]) for k in range(min(2, n - 1)))
                return res
        vs = [joined]
        l_starts: set[int] = set(range(0, min(n if n <= 24 else 12, n)))
        if n >= 5:
            tail_len = len(group[-2])
            if tail_len >= 2:
                k = n - 2
                while k > 0 and len(group[k - 1]) == tail_len:
                    k -= 1
                if k > 0 and (n - k) >= 3:
                    for off in range(k, min(k + align, n)):
                        l_starts.add(off)
        eq_ends: set[int] = {n}
        for idx, part in enumerate(group):
            if b"=" in part:
                eq_ends.add(idx + 1)
                if idx + 1 < n and group[idx + 1] == b"=":
                    eq_ends.add(idx + 2)
        for l_drop in sorted(l_starts):
            for end_i in sorted(eq_ends):
                if end_i > l_drop:
                    for r_drop in range(0, min(4 if end_i == n else 1, end_i - l_drop)):
                        if l_drop or end_i < n or r_drop:
                            sub = group[l_drop : end_i - r_drop]
                            if sub:
                                vs.append(b"".join(sub))
        if n <= 24:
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
