#!/usr/bin/env python3
"""
bao_flash.py — Unprivileged Baochip-1x (Dabao) UF2 Flasher & Pre-Flight Guard

Zero external dependencies (Python 3 stdlib only — ready for Alpine Linux x86_64 musl).

Supports BOTH unprivileged flashing transports verified against `xous-core/bao1x-boot/boot1`:
  1. Method A (`--method msc`): Direct raw block writes to `/dev/bao-uf2` (0600, owned by `bao`)
     with ZERO `mount` / ZERO root privileges.
     - Verified in `boot1/src/platform/bao1x/usb/handlers.rs:234-271,404-407,845-907` and `glue.rs:181-232`:
       `boot1`'s virtual FAT32 USB MSC inspects every 512-byte sector write for UF2 magic
       (`0x0A324655` / `0x9E5D5157` / `0x0AB16F30`) and immediately writes valid Baochip-1x
       UF2 payloads to RRAM regardless of FAT32 directory state.
     - Writes sequentially starting at offset `0x0050_0000` (5 MiB, LBA 0x2800):
       * Past `RAMDISK_ACTUAL_LEN` (~1.6 MiB) and FAT32 metadata (`0x0041_0660`), so the
         virtual FAT32 header in `boot1` SRAM is never touched.
       * Strictly below `0x01FF_FE00` (32 MiB, LBA 0xFFFF), avoiding `boot1`'s 16-bit LBA
         truncation in `process_write_command()` (`handlers.rs:852-853`).
     - Uses `O_RDWR | O_SYNC` (plus optional `O_DIRECT` with 4 KiB-aligned `mmap` buffers)
       and writes 8 KiB chunks (`APP_BUF_LEN = 8192` in `usb/mod.rs:11`), zero-padding the
       final 4 KiB tail (ignored by `Uf2Block::from_bytes`).

  2. Method B (`--method cdc`): `boot1` serial CDC REPL `uf2` command over `/dev/bao-cdc`.
     - Auto-detects `has-crc` (`repl.rs:211-214`):
       * `true` (`uf2-spim` build): sends `uf2 <base64> <crc32_hex>\\r`, verifies
         `Wrote <len> to 0x<addr> crc <crc32>` with automatic retry on `CRC error`.
       * unrecognized (legacy build): sends `uf2 <base64>\\r`, verifies `Wrote <len> to 0x<addr>`.

HARD SAFETY INTERLOCKS (non-bypassable):
  - Rejects ANY UF2 block with `target_addr < 0x6006_0000` (`boot0`/`boot1`) or
    `target_addr >= 0x603B_0000` or `target_addr + payload_size > 0x603B_0000`
    (persisted NvStore A/B @ `0x603B_0000..0x603B_4000`, `"BKV1"` KeyVault @ `0x603D_9000`,
    OWC / ACL / Data Slots / Key Slots / IFR >= `0x603D_A000`, and SPI swap).
  - Rejects wrong UF2 magic, wrong family ID (`!= 0xA7D76373`), invalid payload length,
    duplicate block numbers, or overlapping target address ranges.
  - ALWAYS runs `bootwait check`, `altboot`, and `audit` on `/dev/bao-cdc` before flashing
    and ABORTS if:
      * `BootWaitCoding != Enable` (remote recovery safety net!)
      * `AltBootCoding != PrimaryPartition`
      * `Program counter is in: "altboot1"` (or anything other than `"boot1"`)
  - ALWAYS re-runs `audit` after flashing and verifies `boot0 partition` and `boot1 partition`
    SHA-512 hashes are byte-for-byte identical to pre-flash baseline.
  - NEVER sends `bootwait disable`, `bootwait toggle`, `altboot toggle`, `lockdown`,
    `paranoid enable`, `require-pq`, or `self_destruct`.
"""

from __future__ import annotations

import argparse
import base64
import dataclasses
import errno
import hashlib
import hmac
import math
import mmap
import os
import re
import secrets
import select
import stat
import struct
import sys
import termios
import time
import tty
import zlib
from typing import Dict, List, Optional, Protocol, Sequence, Tuple

# ---------------------------------------------------------------------------
# Hardware & Protocol Constants (grounded in xous-core bao1x-api & boot1)
# ---------------------------------------------------------------------------

UF2_BLOCK_SIZE = 512
UF2_MAX_FILE_BYTES = 8 * 1024 * 1024  # 8 MiB hard cap before reading UF2 into memory
UF2_MAGIC_START0 = 0x0A324655  # "UF2\n"
UF2_MAGIC_START1 = 0x9E5D5157
UF2_MAGIC_END = 0x0AB16F30
UF2_MAX_PAYLOAD = 476
UF2_FLAG_FAMILY_ID_PRESENT = 0x00002000
BAOCHIP_1X_UF2_FAMILY = 0xA7D76373  # bao1x_api::BAOCHIP_1X_UF2_FAMILY
BAOCHIP_USB_VID = "1d50"
BAOCHIP_USB_PID = "6196"

# RRAM bounds (xous-core/libs/bao1x-api/src/offsets/common.rs:8-16; SCB-02 / F-12)
RRAM_BOOT0_START = 0x6000_0000
RRAM_BOOT1_START = 0x6002_0000
RRAM_SAFE_START = 0x6006_0000   # BAREMETAL_START == LOADER_START
RRAM_VAULT_START = 0x603B_0000  # Persisted NvStore A/B (0x603B_0000) & BKV1 KeyVault (0x603D_9000)
RRAM_OWC_START = 0x603D_A000    # HW_RERAM_MEM + RRAM_STORAGE_LEN (OWC/ACL start here)
RRAM_SAFE_END = RRAM_VAULT_START  # Hard ceiling: protects NvStore A/B, BKV1 KeyVault, and OWC/ACL

# Virtual FAT32 MSC geometry (boot1/src/platform/bao1x/usb/handlers.rs, fat32_base.rs, mod.rs)
MSC_MBR_OFFSET = 0x0000_0000       # MBR partition table (type 0x0C, LBA start 0x80)
MSC_VBR_OFFSET = 0x0001_0000       # FAT32 VBR @ LBA 0x80 * 512 (fat32_base.rs:5-75)
MSC_ROOT_DIR_OFFSET = 0x0041_0000  # FAT32 root directory volume label (fat32_base.rs:458-463)
MSC_VOLUME_LABEL_PRIMARY = b"BAOCHIP    \x08"  # Rejects alt-boot1's b"ALTCHIP    \x08"
MSC_MIN_SAFE_OFFSET = 0x0042_0000  # Past SPARSE_FILE_DATA (ends 0x410660) & RAMDISK (~1.6 MiB)
MSC_DEFAULT_OFFSET = 0x0050_0000   # 5 MiB (LBA 0x2800), 4 KiB & 8 KiB aligned
MSC_MAX_END_OFFSET = 0x01FF_FE00   # LBA 0xFFFF * 512 (avoids 16-bit LBA wrap in handlers.rs:852)
MSC_APP_BUF_LEN = 8192             # APP_BUF_LEN = 4096 * 2 (boot1/src/platform/bao1x/usb/mod.rs:11)
MSC_PAGE_ALIGN = 4096

CDC_MAX_RX_BUF_BYTES = 1024 * 1024  # 1 MiB hard cap on CDC RX accumulation
_DEFAULT_SYSFS_ROOT = "/sys"

# Baochip-1x SignatureInFlash constants (xous-core/libs/bao1x-api/src/signatures.rs & mkuf2.py)
SIG_ENTRY_JAL_WORD = 0x3000_006F  # Canonical RISC-V `jal x0, +0x300` at 0x6006_0000 (Helium #110 MED-1)
SIGBLOCK_LEN = 0x300
UNSIGNED_LEN = 0x84
SIG_VERSION = 0x0000_0100
SIG_MAGIC_WORD0 = int.from_bytes(b"yumy", "big")
SIG_MAGIC_WORD1 = int.from_bytes(b"Bao3", "big")
FUNC_BAREMETAL = 6
DEFAULT_ANTI_ROLLBACK = 1

# Canonical Baochip-1x public keys (xous-core/libs/bao1x-api/src/pubkeys/{bao1,bao2,beta,developer}.rs)
BAOCHIP_PUBKEY_SLOTS: Tuple[Tuple[bytes, bytes], ...] = (
    (
        bytes([
            0xA8, 0x7A, 0x5F, 0x98, 0xDA, 0xAB, 0xFB, 0x51, 0x2F, 0xC3, 0xC2, 0xE5, 0x74, 0x9B, 0x3B, 0xEB,
            0x19, 0x23, 0x88, 0xD2, 0x01, 0x60, 0xA7, 0xDD, 0x58, 0x88, 0xFB, 0x9D, 0xA4, 0x09, 0x52, 0x3A,
        ]),
        b"bao1",
    ),
    (
        bytes([
            0x79, 0x13, 0x5D, 0xC6, 0x67, 0xAF, 0xF4, 0xF7, 0xD3, 0x52, 0xB9, 0x03, 0x28, 0x78, 0x8E, 0xBF,
            0x92, 0xC7, 0x86, 0x78, 0x21, 0x38, 0xB3, 0x77, 0x37, 0x0B, 0x15, 0x19, 0x4E, 0x31, 0x28, 0x88,
        ]),
        b"bao2",
    ),
    (
        bytes([
            0x80, 0x97, 0x99, 0x29, 0xED, 0xD0, 0x4E, 0x40, 0x12, 0x4B, 0x52, 0xCA, 0xE9, 0xAE, 0x54, 0xB2,
            0x4B, 0xDF, 0xF7, 0x2A, 0x7B, 0x8A, 0x00, 0x4C, 0x41, 0x06, 0x5B, 0xD1, 0x40, 0x20, 0x78, 0xA7,
        ]),
        b"beta",
    ),
    (
        bytes([
            0x1C, 0x9B, 0xEA, 0xE3, 0x2A, 0xEA, 0xC8, 0x75, 0x07, 0xC1, 0x80, 0x94, 0x38, 0x7E, 0xFF, 0x1C,
            0x74, 0x61, 0x42, 0x82, 0xAF, 0xFD, 0x81, 0x52, 0xD8, 0x71, 0x35, 0x2E, 0xDF, 0x3F, 0x58, 0xBB,
        ]),
        b"dev ",
    ),
)
_EXPECTED_PUBKEYS_RAW = b"".join(pk + tag for pk, tag in BAOCHIP_PUBKEY_SLOTS)

# Pure-Python stdlib-only RFC 8032 Ed25519ph verifier (reusing mkuf2.py curve math)
_ED_P = (1 << 255) - 19
_ED_L = (1 << 252) + 27742317777372353535851937790883648493
_ED_D = (-121665 * pow(121666, -1, _ED_P)) % _ED_P
_ED_I = pow(2, (_ED_P - 1) // 4, _ED_P)
_ED_BY = (4 * pow(5, -1, _ED_P)) % _ED_P
_DOM2_ED25519PH = b"SigEd25519 no Ed25519 collisions\x01\x00"


def _ed_recover_x(y: int, sign: int) -> int:
    if y >= _ED_P:
        raise ValueError("y out of field")
    x2 = ((y * y - 1) * pow(_ED_D * y * y + 1, -1, _ED_P)) % _ED_P
    if x2 == 0:
        if sign:
            raise ValueError("invalid sign for x=0")
        return 0
    x = pow(x2, (_ED_P + 3) // 8, _ED_P)
    if (x * x - x2) % _ED_P != 0:
        x = (x * _ED_I) % _ED_P
    if (x * x - x2) % _ED_P != 0:
        raise ValueError("point not on curve")
    if (x & 1) != sign:
        x = _ED_P - x
    return x


_ED_BX = _ed_recover_x(_ED_BY, 0)
_ED_G = (_ED_BX, _ED_BY, 1, (_ED_BX * _ED_BY) % _ED_P)
_ED_ID = (0, 1, 1, 0)


def _ed_point_add(
    p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]
) -> Tuple[int, int, int, int]:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % _ED_P
    b = ((y1 + x1) * (y2 + x2)) % _ED_P
    c = (2 * _ED_D * t1 * t2) % _ED_P
    d = (2 * z1 * z2) % _ED_P
    e = (b - a) % _ED_P
    f = (d - c) % _ED_P
    g = (d + c) % _ED_P
    h = (b + a) % _ED_P
    return ((e * f) % _ED_P, (g * h) % _ED_P, (f * g) % _ED_P, (e * h) % _ED_P)


def _ed_point_mul(s: int, pt: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    res = _ED_ID
    addend = pt
    while s > 0:
        if s & 1:
            res = _ed_point_add(res, addend)
        addend = _ed_point_add(addend, addend)
        s >>= 1
    return res


def _ed_point_encode(pt: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = pt
    zi = pow(z, -1, _ED_P)
    x = (x * zi) % _ED_P
    y = (y * zi) % _ED_P
    return (y | ((x & 1) << 255)).to_bytes(32, "little")


def _ed_point_decode(b: bytes) -> Tuple[int, int, int, int]:
    if len(b) != 32:
        raise ValueError("encoded point must be 32 bytes")
    v = int.from_bytes(b, "little")
    y = v & ((1 << 255) - 1)
    sign = (v >> 255) & 1
    x = _ed_recover_x(y, sign)
    return (x, y, 1, (x * y) % _ED_P)


def ed25519ph_verify(
    pk: bytes, message: bytes, sig: bytes, *, prehash: Optional[bytes] = None
) -> bool:
    if len(pk) != 32 or len(sig) != 64:
        return False
    r_bytes, s_bytes = sig[:32], sig[32:]
    s = int.from_bytes(s_bytes, "little")
    if s >= _ED_L:
        return False
    try:
        a_pt = _ed_point_decode(pk)
        r_pt = _ed_point_decode(r_bytes)
    except ValueError:
        return False
    if prehash is not None:
        if len(prehash) != 64:
            return False
        ph = prehash
    else:
        ph = hashlib.sha512(message).digest()
    k = int.from_bytes(hashlib.sha512(_DOM2_ED25519PH + r_bytes + pk + ph).digest(), "little") % _ED_L
    lhs = _ed_point_mul(s, _ED_G)
    rhs = _ed_point_add(r_pt, _ed_point_mul(k, a_pt))
    return _ed_point_encode(lhs) == _ed_point_encode(rhs)


def _sanitize_display(value: Optional[str]) -> str:
    """Escape non-printable / control characters before printing boot1 strings (LOW-13)."""
    if value is None:
        return ""
    out: List[str] = []
    for ch in value:
        code = ord(ch)
        if 0x20 <= code <= 0x7E:
            out.append(ch)
        elif code <= 0xFF:
            out.append(f"\\x{code:02x}")
        else:
            out.append(f"\\u{code:04x}")
    return "".join(out)

# Exact anchored ASCII ACK patterns from xous-core/bao1x-boot/boot1/src/repl.rs:192,285-290 (Helium #110 LOW-3, #115 LOW-3)
RE_UF2_ACK_CRC = re.compile(
    r"\AWrote ([0-9]+) to 0x([0-9a-fA-F]+) crc ([0-9a-fA-F]{8})\Z",
    re.ASCII,
)
RE_UF2_ACK_NOCRC = re.compile(
    r"\AWrote ([0-9]+) to 0x([0-9a-fA-F]+)\Z",
    re.ASCII,
)
RE_CRC_ERROR = re.compile(r"\ACRC error 0x([0-9a-fA-F]+)\Z", re.ASCII)


# ---------------------------------------------------------------------------
# Exceptions & Data Models
# ---------------------------------------------------------------------------


class SafetyError(RuntimeError):
    """Raised when a hard safety interlock trips. Never ignore."""


class FlashError(RuntimeError):
    """Raised on transport, protocol, or device errors during flashing."""


@dataclasses.dataclass(frozen=True)
class Uf2Block:
    index: int
    flags: int
    target_addr: int
    payload_size: int
    block_no: int
    num_blocks: int
    family_id: int
    raw: bytes

    @property
    def payload(self) -> bytes:
        return self.raw[32 : 32 + self.payload_size]

    @property
    def crc32(self) -> int:
        return zlib.crc32(self.raw) & 0xFFFFFFFF


@dataclasses.dataclass(frozen=True)
class Uf2Image:
    blocks: Tuple[Uf2Block, ...]
    min_addr: int
    max_addr_end: int
    total_payload_bytes: int
    sha256: str
    signature_key: Optional[str] = None


@dataclasses.dataclass(frozen=True)
class AuditInfo:
    raw_output: str
    board_type: Optional[str]
    boot_partition: Optional[str]
    pc_loc: Optional[str]
    semver: Optional[str]
    description: Optional[str]
    stepping: Optional[str]
    boot0_sig_line: Optional[str]
    boot0_valid: bool
    boot1_sig_line: Optional[str]
    boot1_valid: bool
    boot0_sha512: Optional[str]
    boot1_sha512: Optional[str]
    next_stage_line: Optional[str]
    next_stage_valid: bool


@dataclasses.dataclass(frozen=True)
class PreflightResult:
    bootwait: str
    altboot: str
    has_crc: bool
    usb_speed: Optional[str]
    audit: AuditInfo


# ---------------------------------------------------------------------------
# Hard Safety Gate 1: Static UF2 Validation
# ---------------------------------------------------------------------------


def _describe_forbidden_addr(addr: int, end_addr: int) -> str:
    if addr < RRAM_BOOT0_START:
        return f"below RRAM base (0x{addr:08x} < 0x{RRAM_BOOT0_START:08x})"
    if addr < RRAM_BOOT1_START:
        return f"targets boot0 region (0x{addr:08x} in 0x6000_0000..0x6002_0000)"
    if addr < RRAM_SAFE_START:
        return f"targets boot1 region (0x{addr:08x} in 0x6002_0000..0x6006_0000)"
    if end_addr > RRAM_SAFE_END:
        if addr >= 0x7000_0000:
            return f"targets external SPI swap region (0x{addr:08x}; unsupported on Dabao)"
        if end_addr > RRAM_OWC_START:
            return (
                f"reaches forbidden OWC/ACL/Slots/IFR region "
                f"(0x{addr:08x}..0x{end_addr:08x} > 0x{RRAM_OWC_START:08x})"
            )
        return (
            f"reaches protected persistent NvStore/BKV1 Vault region "
            f"(0x{addr:08x}..0x{end_addr:08x} > 0x{RRAM_SAFE_END:08x})"
        )
    return f"out of allowed RRAM bounds (0x{addr:08x}..0x{end_addr:08x})"


def verify_baochip_uf2_signature(
    blocks: Sequence[Uf2Block], *, max_addr_limit: int = RRAM_SAFE_END
) -> str:
    """Verify the embedded Baochip-1x `yumyBao3` Ed25519ph signature block at 0x6006_0000 (HIGH-1)."""
    ordered = sorted(blocks, key=lambda b: b.target_addr)
    if not ordered or ordered[0].target_addr != RRAM_SAFE_START:
        got = f"0x{ordered[0].target_addr:08x}" if ordered else "empty"
        raise SafetyError(
            f"SAFETY INTERLOCK: UF2 image must start at 0x{RRAM_SAFE_START:08x} for Baochip "
            f"`yumyBao3` signature verification (got {got}; pass --allow-unsigned only for offline test images)"
        )

    image = bytearray()
    expected_addr = RRAM_SAFE_START
    for blk in ordered:
        if blk.target_addr != expected_addr:
            raise SafetyError(
                f"SAFETY INTERLOCK: Non-contiguous UF2 block @ 0x{blk.target_addr:08x} "
                f"(expected 0x{expected_addr:08x}) breaks Baochip signature coverage"
            )
        image.extend(blk.payload)
        expected_addr += blk.payload_size

    if len(image) < SIGBLOCK_LEN + 4:
        raise SafetyError(
            f"SAFETY INTERLOCK: UF2 payload too short ({len(image)} B) for Baochip `yumyBao3` "
            "signature block (pass --allow-unsigned only for offline test images)"
        )

    entry_word = struct.unpack_from("<I", image, 0)[0]
    if entry_word != SIG_ENTRY_JAL_WORD:
        raise SafetyError(
            f"SAFETY INTERLOCK: Invalid unsigned entry word 0x{entry_word:08x} at "
            f"0x{RRAM_SAFE_START:08x} (expected canonical `jal x0, +0x300` 0x{SIG_ENTRY_JAL_WORD:08x})"
        )

    sig = bytes(image[4:68])
    (aad_len,) = struct.unpack_from("<I", image, 68)
    aad_bytes = bytes(image[72:UNSIGNED_LEN])
    ver, mw0, mw1, signed_len, fcode, arb = struct.unpack_from("<6I", image, UNSIGNED_LEN)
    pubkeys_raw = bytes(image[0xBC:0x14C])
    corrected_version, pq_enabled = struct.unpack_from("<2I", image, 0x160)
    pq_and_pad = bytes(image[0x168:SIGBLOCK_LEN])

    if ver != SIG_VERSION or mw0 != SIG_MAGIC_WORD0 or mw1 != SIG_MAGIC_WORD1:
        raise SafetyError(
            f"SAFETY INTERLOCK: Missing or invalid Baochip `yumyBao3` signature block at "
            f"0x{RRAM_SAFE_START:08x} (ver=0x{ver:x}, magic=0x{mw0:08x}/0x{mw1:08x}; "
            "pass --allow-unsigned only for offline test images)"
        )
    if aad_len != 0 or any(aad_bytes):
        raise SafetyError(
            f"SAFETY INTERLOCK: Unexpected unsigned AAD in sigblock (aad_len={aad_len})"
        )
    if fcode != FUNC_BAREMETAL:
        raise SafetyError(
            f"SAFETY INTERLOCK: Unexpected sigblock function_code={fcode} "
            f"(expected {FUNC_BAREMETAL})"
        )
    if arb < DEFAULT_ANTI_ROLLBACK:
        raise SafetyError(
            f"SAFETY INTERLOCK: sigblock anti_rollback={arb} < {DEFAULT_ANTI_ROLLBACK}"
        )
    if corrected_version != 0 or pq_enabled != 0 or any(pq_and_pad):
        raise SafetyError(
            "SAFETY INTERLOCK: Unexpected non-zero corrected_version/pq_enabled/padding in sigblock"
        )
    if pubkeys_raw != _EXPECTED_PUBKEYS_RAW:
        raise SafetyError(
            "SAFETY INTERLOCK: sigblock PUBKEY_SLOTS do not match canonical Baochip-1x keys"
        )
    if signed_len < (SIGBLOCK_LEN - UNSIGNED_LEN) + 4:
        raise SafetyError(
            f"SAFETY INTERLOCK: sigblock signed_len={signed_len} too short to cover header + code"
        )
    signed_end = UNSIGNED_LEN + signed_len
    if signed_end > len(image):
        raise SafetyError(
            f"SAFETY INTERLOCK: sigblock signed_len={signed_len} exceeds UF2 payload "
            f"({len(image) - UNSIGNED_LEN} B)"
        )
    if RRAM_SAFE_START + signed_end > max_addr_limit:
        raise SafetyError(
            f"SAFETY INTERLOCK: sigblock signed_len reaches 0x{RRAM_SAFE_START + signed_end:08x} "
            f"> max_addr 0x{max_addr_limit:08x}"
        )
    trailing = image[signed_end:]
    if len(trailing) >= ordered[-1].payload_size:
        raise SafetyError(
            f"SAFETY INTERLOCK: Unauthenticated trailing UF2 block(s) after signed_len "
            f"({len(trailing)} trailing bytes)"
        )
    if any(trailing):
        raise SafetyError(
            f"SAFETY INTERLOCK: Non-zero unauthenticated trailing bytes ({len(trailing)} B) "
            "after signed_len in final UF2 block"
        )

    protected = bytes(image[UNSIGNED_LEN:signed_end])
    # Helium #111 #5: precompute SHA-512 prehash once across all 4 pinned Baochip pubkey slots.
    ph = hashlib.sha512(protected).digest()
    for slot_idx, (pk, tag) in enumerate(BAOCHIP_PUBKEY_SLOTS):
        if ed25519ph_verify(pk, protected, sig, prehash=ph):
            return f"key {slot_idx} ({tag.decode('ascii')})"

    raise SafetyError(
        "SAFETY INTERLOCK: UF2 Ed25519ph signature verification FAILED against all pinned "
        "Baochip-1x keys (pass --allow-unsigned only for offline test images)"
    )


def validate_uf2_bytes(
    data: bytes,
    *,
    max_addr_limit: int = RRAM_SAFE_END,
    expected_sha256: Optional[str] = None,
    allow_unsigned: bool = False,
) -> Uf2Image:
    """Validate every single 512-byte UF2 block against hard Baochip-1x safety bounds."""
    if max_addr_limit > RRAM_SAFE_END or max_addr_limit <= RRAM_SAFE_START:
        raise SafetyError(
            f"Invalid --max-addr 0x{max_addr_limit:08x}: must be in "
            f"(0x{RRAM_SAFE_START:08x}, 0x{RRAM_SAFE_END:08x}]"
        )
    if not data:
        raise SafetyError("UF2 file is empty")
    if len(data) > UF2_MAX_FILE_BYTES:
        raise SafetyError(
            f"SAFETY INTERLOCK: UF2 size {len(data)} bytes exceeds maximum allowed "
            f"{UF2_MAX_FILE_BYTES} bytes (8 MiB)"
        )
    digest = hashlib.sha256(data).hexdigest()
    if expected_sha256 is not None:
        pinned = expected_sha256.strip().lower()
        if not re.fullmatch(r"[0-9a-f]{64}", pinned):
            raise SafetyError(
                f"SAFETY INTERLOCK: Invalid --expected-sha256 {expected_sha256!r} "
                "(must be 64 hex characters)"
            )
        if not hmac.compare_digest(digest, pinned):
            raise SafetyError(
                f"SAFETY INTERLOCK: UF2 SHA-256 mismatch: got {digest}, expected {pinned}"
            )
    if len(data) % UF2_BLOCK_SIZE != 0:
        raise SafetyError(
            f"UF2 file length {len(data)} is not a multiple of {UF2_BLOCK_SIZE} bytes"
        )

    total_blocks = len(data) // UF2_BLOCK_SIZE
    blocks: List[Uf2Block] = []
    seen_block_nos = set()
    intervals: List[Tuple[int, int, int]] = []  # (start, end, block_idx)
    total_payload = 0

    for idx in range(total_blocks):
        raw = data[idx * UF2_BLOCK_SIZE : (idx + 1) * UF2_BLOCK_SIZE]
        (
            magic0,
            magic1,
            flags,
            target_addr,
            payload_size,
            block_no,
            num_blocks,
            family_id,
        ) = struct.unpack_from("<8I", raw, 0)
        (magic_end,) = struct.unpack_from("<I", raw, 508)

        if (
            magic0 != UF2_MAGIC_START0
            or magic1 != UF2_MAGIC_START1
            or magic_end != UF2_MAGIC_END
        ):
            raise SafetyError(
                f"Block {idx}: invalid UF2 magic "
                f"(0x{magic0:08x}, 0x{magic1:08x}, 0x{magic_end:08x})"
            )

        if flags != UF2_FLAG_FAMILY_ID_PRESENT:
            raise SafetyError(
                f"Block {idx}: invalid UF2 flags 0x{flags:08x} "
                f"(expected 0x{UF2_FLAG_FAMILY_ID_PRESENT:08x})"
            )

        if family_id != BAOCHIP_1X_UF2_FAMILY:
            raise SafetyError(
                f"Block {idx}: wrong UF2 family ID 0x{family_id:08x} "
                f"(expected Baochip-1x 0x{BAOCHIP_1X_UF2_FAMILY:08x})"
            )

        if (target_addr & 3) != 0:
            raise SafetyError(
                f"Block {idx}: unaligned target_addr 0x{target_addr:08x} "
                "(must be 4-byte aligned)"
            )

        if payload_size == 0 or payload_size > UF2_MAX_PAYLOAD:
            raise SafetyError(
                f"Block {idx}: invalid payload_size={payload_size} "
                f"(must be 1..={UF2_MAX_PAYLOAD})"
            )

        if (payload_size & 3) != 0:
            raise SafetyError(
                f"Block {idx}: payload_size={payload_size} is not 4-byte aligned "
                "(must be a multiple of 4)"
            )

        trailing_pad = raw[32 + payload_size : 508]
        if any(trailing_pad):
            raise SafetyError(
                f"Block {idx}: non-zero trailing padding bytes in UF2 block "
                f"[32+{payload_size}:508]"
            )

        end_addr = target_addr + payload_size
        if target_addr < RRAM_SAFE_START or target_addr >= RRAM_SAFE_END or end_addr > RRAM_SAFE_END:
            raise SafetyError(
                f"SAFETY INTERLOCK: Block {idx} {_describe_forbidden_addr(target_addr, end_addr)}. "
                f"Allowed RRAM range is [0x{RRAM_SAFE_START:08x}, 0x{RRAM_SAFE_END:08x})."
            )

        if end_addr > max_addr_limit:
            raise SafetyError(
                f"SAFETY INTERLOCK: Block {idx} (0x{target_addr:08x}..0x{end_addr:08x}) "
                f"exceeds configured --max-addr 0x{max_addr_limit:08x}"
            )

        if num_blocks != total_blocks:
            raise SafetyError(
                f"Block {idx}: header num_blocks={num_blocks} != actual block count {total_blocks}"
            )
        if block_no >= total_blocks:
            raise SafetyError(
                f"Block {idx}: block_no={block_no} >= num_blocks={total_blocks}"
            )
        if block_no in seen_block_nos:
            raise SafetyError(f"Block {idx}: duplicate block_no={block_no}")
        seen_block_nos.add(block_no)

        intervals.append((target_addr, end_addr, idx))
        total_payload += payload_size
        blocks.append(
            Uf2Block(
                index=idx,
                flags=flags,
                target_addr=target_addr,
                payload_size=payload_size,
                block_no=block_no,
                num_blocks=num_blocks,
                family_id=family_id,
                raw=raw,
            )
        )

    # Check for overlapping target address ranges
    intervals.sort()
    for i in range(1, len(intervals)):
        prev_start, prev_end, prev_idx = intervals[i - 1]
        cur_start, cur_end, cur_idx = intervals[i]
        if cur_start < prev_end:
            raise SafetyError(
                f"SAFETY INTERLOCK: Overlapping UF2 blocks {prev_idx} "
                f"[0x{prev_start:08x}, 0x{prev_end:08x}) and {cur_idx} "
                f"[0x{cur_start:08x}, 0x{cur_end:08x})"
            )

    min_addr = intervals[0][0]
    max_addr_end = max(end for _, end, _ in intervals)
    signature_key: Optional[str] = None
    if not allow_unsigned:
        signature_key = verify_baochip_uf2_signature(blocks, max_addr_limit=max_addr_limit)
    return Uf2Image(
        blocks=tuple(blocks),
        min_addr=min_addr,
        max_addr_end=max_addr_end,
        total_payload_bytes=total_payload,
        sha256=digest,
        signature_key=signature_key,
    )


def load_and_validate_uf2(
    path: str,
    *,
    max_addr_limit: int = RRAM_SAFE_END,
    expected_sha256: Optional[str] = None,
    allow_unsigned: bool = False,
) -> Uf2Image:
    open_flags = os.O_RDONLY | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(path, open_flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise SafetyError(
                f"SAFETY INTERLOCK: UF2 input {path!r} is not a regular file "
                f"(st_mode=0o{st.st_mode:o})."
            )
        if st.st_size > UF2_MAX_FILE_BYTES:
            raise SafetyError(
                f"SAFETY INTERLOCK: UF2 file {path!r} size {st.st_size} bytes exceeds "
                f"maximum allowed {UF2_MAX_FILE_BYTES} bytes (8 MiB)."
            )
        with os.fdopen(fd, "rb") as f:
            fd = -1
            data = f.read(UF2_MAX_FILE_BYTES + 1)
    finally:
        if fd >= 0:
            os.close(fd)
    if len(data) > UF2_MAX_FILE_BYTES:
        raise SafetyError(
            f"SAFETY INTERLOCK: UF2 file {path!r} exceeds maximum allowed "
            f"{UF2_MAX_FILE_BYTES} bytes (8 MiB)."
        )
    return validate_uf2_bytes(
        data,
        max_addr_limit=max_addr_limit,
        expected_sha256=expected_sha256,
        allow_unsigned=allow_unsigned,
    )


# ---------------------------------------------------------------------------
# Serial CDC-ACM Transport (zero-dependency POSIX termios + mockable Protocol)
# ---------------------------------------------------------------------------


class SerialTransport(Protocol):
    def write_bytes(self, data: bytes) -> None: ...
    def flush(self) -> None: ...
    def read_some(self, timeout_s: float) -> bytes: ...
    def close(self) -> None: ...


class PosixCdcSerial:
    """Zero-dependency raw Linux CDC-ACM / TTY transport using termios + select."""

    def __init__(
        self,
        path: str,
        baudrate: int = 115200,
        *,
        sysfs_root: Optional[str] = None,
    ) -> None:
        self.path = path
        self.fd = os.open(path, os.O_RDWR | os.O_NOCTTY | os.O_NONBLOCK)
        try:
            st = os.fstat(self.fd)
            if not stat.S_ISCHR(st.st_mode):
                raise SafetyError(
                    f"SAFETY INTERLOCK: CDC target {path!r} is not a character device "
                    f"(st_mode=0o{st.st_mode:o}). Refusing serial open."
                )
            verify_cdc_usb_identity(st, cdc_dev_path=path, sysfs_root=sysfs_root)
            self._configure_raw(baudrate)
            # Clear O_NONBLOCK for writes while keeping select-driven reads
            flags = os.get_blocking(self.fd)
            if not flags:
                os.set_blocking(self.fd, True)
        except Exception:
            os.close(self.fd)
            self.fd = -1
            raise

    def _configure_raw(self, baudrate: int) -> None:
        # Raw 8N1, no echo, no flow control, no CR/LF translation
        tty.setraw(self.fd, termios.TCSANOW)
        attrs = termios.tcgetattr(self.fd)
        attrs[2] |= termios.CS8 | termios.CREAD | termios.CLOCAL
        attrs[2] &= ~(termios.CRTSCTS if hasattr(termios, "CRTSCTS") else 0)
        baud_const = getattr(termios, f"B{baudrate}", termios.B115200)
        attrs[4] = baud_const  # ispeed
        attrs[5] = baud_const  # ospeed
        attrs[6][termios.VMIN] = 0
        attrs[6][termios.VTIME] = 0
        termios.tcsetattr(self.fd, termios.TCSANOW, attrs)
        termios.tcflush(self.fd, termios.TCIOFLUSH)

    def write_bytes(self, data: bytes) -> None:
        view = memoryview(data)
        total = 0
        while total < len(data):
            written = os.write(self.fd, view[total:])
            if written <= 0:
                raise FlashError(f"Short write to {self.path}")
            total += written

    def flush(self) -> None:
        if self.fd >= 0:
            try:
                termios.tcdrain(self.fd)
            except (termios.error, OSError):
                pass

    def flush_input(self) -> None:
        if self.fd >= 0 and os.isatty(self.fd):
            try:
                termios.tcflush(self.fd, termios.TCIFLUSH)
            except (termios.error, OSError):
                pass

    def read_some(self, timeout_s: float) -> bytes:
        rlist, _, _ = select.select([self.fd], [], [], max(0.0, timeout_s))
        if not rlist:
            return b""
        try:
            data = os.read(self.fd, 4096)
        except BlockingIOError:
            return b""
        if data == b"":
            raise FlashError(f"CDC device {self.path} closed / disconnected (EOF)")
        return data

    def close(self) -> None:
        if self.fd >= 0:
            try:
                try:
                    termios.tcdrain(self.fd)
                except (termios.error, OSError):
                    pass
                os.close(self.fd)
            finally:
                self.fd = -1


# ---------------------------------------------------------------------------
# boot1 REPL Client & Pre-Flight / Post-Flash Audit Parser
# ---------------------------------------------------------------------------


class Boot1Client:
    """Structured client for `boot1` USB CDC REPL (`xous-core/bao1x-boot/boot1/src/repl.rs`)."""

    # Strict positive allowlist of exact safe `boot1` commands this tool is permitted to emit.
    _ALLOWED_EXACT_CMDS = frozenset(
        (
            "localecho on",
            "localecho off",
            "bootwait check",
            "altboot",
            "audit",
            "has-crc",
            "usb_speed",
            "boot",
        )
    )
    _RE_ALLOWED_ECHO_SENTINEL = re.compile(r"^echo __BAO_FLASH_EOF_[A-Za-z0-9_]+$")
    _RE_ALLOWED_UF2_CMD = re.compile(r"^uf2 [A-Za-z0-9+/=]{1,684}(?: [0-9a-fA-F]{8})?$")

    def __init__(
        self,
        transport: SerialTransport,
        *,
        default_timeout: float = 5.0,
        cmd_idle_s: float = 0.15,
        silent_wait_s: float = 0.25,
    ) -> None:
        self.transport = transport
        self.default_timeout = default_timeout
        self.cmd_idle_s = cmd_idle_s
        self.silent_wait_s = silent_wait_s
        self._rx_buf = bytearray()
        self._sentinel_seq = 0

    def _assert_command_allowed(self, cmd: str) -> None:
        for ch in cmd:
            code = ord(ch)
            if code < 0x20 or code > 0x7E:
                raise SafetyError(
                    f"SAFETY INTERLOCK: Refusing boot1 command containing non-printable ASCII "
                    f"(0x{code:02x}): {cmd!r}"
                )
        if (
            cmd in self._ALLOWED_EXACT_CMDS
            or self._RE_ALLOWED_ECHO_SENTINEL.fullmatch(cmd)
            or self._RE_ALLOWED_UF2_CMD.fullmatch(cmd)
        ):
            return
        raise SafetyError(
            f"SAFETY INTERLOCK: Refusing non-allowlisted boot1 command: {cmd!r}"
        )

    def _append_rx(self, chunk: bytes) -> None:
        if len(self._rx_buf) + len(chunk) > CDC_MAX_RX_BUF_BYTES:
            self._rx_buf.clear()
            raise FlashError(
                f"CDC RX buffer exceeded {CDC_MAX_RX_BUF_BYTES} byte safety cap"
            )
        self._rx_buf.extend(chunk)

    def drain(self, wait_s: float = 0.05) -> bytes:
        out = bytearray(self._rx_buf)
        self._rx_buf.clear()
        deadline = time.monotonic() + wait_s
        while True:
            rem = deadline - time.monotonic()
            if rem <= 0:
                break
            chunk = self.transport.read_some(min(rem, 0.02))
            if chunk:
                if len(out) + len(chunk) > CDC_MAX_RX_BUF_BYTES:
                    raise FlashError(
                        f"CDC RX buffer exceeded {CDC_MAX_RX_BUF_BYTES} byte safety cap during drain"
                    )
                out.extend(chunk)
            else:
                break
        return bytes(out)

    def flush_input(self) -> None:
        self._rx_buf.clear()
        flush_fn = getattr(self.transport, "flush_input", None)
        if callable(flush_fn):
            flush_fn()
            return
        fd = getattr(self.transport, "fd", None)
        if isinstance(fd, int) and fd >= 0 and os.isatty(fd):
            try:
                termios.tcflush(fd, termios.TCIFLUSH)
            except (termios.error, OSError):
                pass

    def settle_and_flush_rx(self, settle_s: float = 0.25) -> bytes:
        """Drain RX across a full settle window and flush kernel tty RX queue (`MED-08`)."""
        out = bytearray(self._rx_buf)
        self._rx_buf.clear()
        deadline = time.monotonic() + max(0.0, settle_s)
        while True:
            rem = deadline - time.monotonic()
            if rem <= 0:
                break
            chunk = self.transport.read_some(min(rem, 0.05))
            if chunk:
                if len(out) + len(chunk) > CDC_MAX_RX_BUF_BYTES:
                    raise FlashError(
                        f"CDC RX buffer exceeded {CDC_MAX_RX_BUF_BYTES} byte safety cap during settle"
                    )
                out.extend(chunk)
        self.flush_input()
        return bytes(out)

    def send_raw_line(self, cmd: str) -> None:
        self._assert_command_allowed(cmd)
        # boot1 repl.rs:61 triggers command execution on '\r' (0x0D); '\n' is ignored.
        self.transport.write_bytes(cmd.encode("ascii") + b"\r")
        self.transport.flush()

    def read_line(self, timeout_s: Optional[float] = None) -> Optional[str]:
        deadline = time.monotonic() + (
            self.default_timeout if timeout_s is None else timeout_s
        )
        while True:
            nl_idx = self._rx_buf.find(b"\n")
            if nl_idx != -1:
                line = bytes(self._rx_buf[:nl_idx]).decode("utf-8", errors="replace")
                del self._rx_buf[: nl_idx + 1]
                return line.rstrip("\r")
            rem = deadline - time.monotonic()
            if rem <= 0:
                if self._rx_buf:
                    line = bytes(self._rx_buf).decode("utf-8", errors="replace")
                    self._rx_buf.clear()
                    return line.rstrip("\r")
                return None
            chunk = self.transport.read_some(min(rem, 0.1))
            if chunk:
                self._append_rx(chunk)

    def _wait_cmd_settle(self, *, idle_s: float, silent_wait_s: float, max_wait_s: float) -> None:
        """
        Wait for `boot1` to finish executing the previous command before sending another line.

        Root cause (verified in `xous-core/bao1x-boot/boot1/src/main.rs:319-325` and empirically
        on live edge-host `boot1 v0.9.16`): `boot1` drains the entire `USB_RX` queue in a loop
        before calling `repl.process()`. Sending two commands back-to-back concatenates them into
        one `cmdline` (e.g. `altbootecho __BAO_FLASH_EOF__`). Waiting until output goes idle (or
        `silent_wait_s` for silent commands like `localecho off`) guarantees `repl.process()` and
        `abort_cmd()` have completed before the sentinel is transmitted.
        """
        start = time.monotonic()
        last_rx: Optional[float] = None
        while True:
            now = time.monotonic()
            elapsed = now - start
            if elapsed >= max_wait_s:
                break
            if last_rx is not None:
                rem_idle = idle_s - (now - last_rx)
                if rem_idle <= 0:
                    break
                poll_s = min(rem_idle, 0.05)
            else:
                rem_silent = silent_wait_s - elapsed
                if rem_silent <= 0:
                    break
                poll_s = min(rem_silent, 0.05)
            chunk = self.transport.read_some(poll_s)
            if chunk:
                self._append_rx(chunk)
                last_rx = time.monotonic()

    def run_command(
        self,
        cmd: str,
        *,
        timeout_s: Optional[float] = None,
        idle_s: Optional[float] = None,
        silent_wait_s: Optional[float] = None,
    ) -> List[str]:
        """Run a boot1 command, wait for it to finish, then confirm flush with an `echo` sentinel."""
        self._assert_command_allowed(cmd)
        eff_timeout = self.default_timeout if timeout_s is None else timeout_s
        eff_idle = self.cmd_idle_s if idle_s is None else idle_s
        eff_silent = self.silent_wait_s if silent_wait_s is None else silent_wait_s

        self.drain(0.02)
        self.send_raw_line(cmd)
        # Never pipeline `cmd\r` and `echo <sentinel>\r` in the same USB_RX drain cycle!
        self._wait_cmd_settle(
            idle_s=eff_idle,
            silent_wait_s=eff_silent,
            max_wait_s=max(eff_silent, eff_timeout * 0.75),
        )
        self._sentinel_seq += 1
        sentinel = f"__BAO_FLASH_EOF_{self._sentinel_seq}_{secrets.token_hex(8)}__"
        self.send_raw_line(f"echo {sentinel}")

        lines: List[str] = []
        deadline = time.monotonic() + eff_timeout
        while True:
            rem = deadline - time.monotonic()
            if rem <= 0:
                raise FlashError(
                    f"Timed out waiting for boot1 response to {cmd!r} "
                    f"(partial output: {lines!r})"
                )
            line = self.read_line(timeout_s=rem)
            if line is None:
                continue
            stripped = line.strip()
            # Skip local-echoed sentinel command line if echo is on
            if stripped == f"echo {sentinel}":
                continue
            if stripped == sentinel:
                break
            if stripped == cmd.strip():
                continue
            lines.append(line)
        return lines

    def set_local_echo(self, enabled: bool) -> None:
        self.run_command("localecho on" if enabled else "localecho off", timeout_s=2.0)

    def query_bootwait(self) -> str:
        lines = self.run_command("bootwait check", timeout_s=3.0)
        matches: List[str] = []
        for line in lines:
            m = re.fullmatch(r"bootwait is\s+(\w+)", line.strip())
            if m:
                matches.append(m.group(1))
        if len(matches) != 1:
            raise FlashError(
                f"Could not uniquely parse 'bootwait check' response (matches={matches!r}): {lines!r}"
            )
        return matches[0]

    def query_altboot(self) -> str:
        lines = self.run_command("altboot", timeout_s=3.0)
        matches: List[str] = []
        for line in lines:
            m = re.fullmatch(r"Boot partition is:\s*(.+)", line.strip())
            if m:
                matches.append(m.group(1).strip())
        if len(matches) != 1:
            raise FlashError(
                f"Could not uniquely parse 'altboot' response (matches={matches!r}): {lines!r}"
            )
        return matches[0]

    def query_has_crc(self) -> bool:
        lines = self.run_command("has-crc", timeout_s=3.0)
        matches: List[bool] = []
        for line in lines:
            s = line.strip()
            if s == "true":
                matches.append(True)
            elif re.fullmatch(r"Command not recognized(?::\s*has-crc)?", s):
                matches.append(False)
        if len(matches) != 1:
            raise FlashError(
                f"Ambiguous 'has-crc' response (matches={matches!r}): {lines!r}"
            )
        return matches[0]

    def query_usb_speed(self) -> Optional[str]:
        try:
            lines = self.run_command("usb_speed", timeout_s=3.0)
        except FlashError:
            return None
        matches: List[str] = []
        for line in lines:
            m = re.fullmatch(r"USB speed: ([A-Za-z0-9_-]+)", line.strip(), re.ASCII)
            if m:
                matches.append(m.group(1))
        return matches[0] if len(matches) == 1 else None

    def query_audit(self) -> AuditInfo:
        # audit may compute SHA-512 over boot0 (128 KiB) + boot1 (256 KiB) + sigchecks on v0.10+
        lines = self.run_command(
            "audit",
            timeout_s=15.0,
            idle_s=max(self.cmd_idle_s, 0.30) if self.cmd_idle_s > 0 else 0.0,
            silent_wait_s=max(self.silent_wait_s, 2.0) if self.silent_wait_s > 0 else 0.0,
        )
        return parse_audit_output("\n".join(lines))

    def send_boot(self) -> None:
        self.send_raw_line("boot")


# Positive allowlist for valid `boot1` audit signature bodies (after `Boot0:` / `Boot1:` / `Next stage:`).
# Covers:
#   - Alpha-1 v0.9.16: `key 2 (beta)`, `key 3 (dev )`
#   - v0.10.2+:        `arb 0, key 2/2 (beta), pq "No PQ sig" -> 60000000`
#                      `arb 0|0, key 3/3 (dev ), pq "No PQ sig" -> 60060000`
#   - Explicit valid:  `valid`
_RE_AUDIT_SIG_V09 = re.compile(r"^key\s+\d+(?:/\d+)?\s*\([^()]{1,32}\)$")
_RE_AUDIT_SIG_V10 = re.compile(
    r'^arb\s+\d+(?:\|\d+)?,\s*key\s+\d+(?:/\d+)?\s*\([^()]{1,32}\)'
    r'(?:,\s*pq\s+"[^"\r\n]{1,64}")?'
    r'(?:\s*->\s*(?:0x)?[0-9a-fA-F]{8})?$'
)
_RE_AUDIT_SIG_VALID = re.compile(r"^valid$", re.IGNORECASE)
_AUDIT_FAILURE_MARKERS = (
    "invalid",
    "fail",
    "error",
    "did not",
    "unverified",
    "revoked",
    "bad",
    "none",
    "missing",
    "corrupt",
    "unsigned",
    "mismatch",
    "expired",
    "unknown",
    "rejected",
    "false",
)


def _audit_sig_line_valid(line: str, prefix: str) -> bool:
    if not line.startswith(prefix):
        return False
    body = line[len(prefix) :].strip()
    if not body:
        return False
    lower = body.lower()
    if any(marker in lower for marker in _AUDIT_FAILURE_MARKERS):
        return False
    return bool(
        _RE_AUDIT_SIG_V09.fullmatch(body)
        or _RE_AUDIT_SIG_V10.fullmatch(body)
        or _RE_AUDIT_SIG_VALID.fullmatch(body)
    )


def parse_audit_output(raw: str) -> AuditInfo:
    """
    Parse `boot1` `audit` output across both Alpha-1 (`v0.9.16`) and newer (`v0.10.2+`) builds.
    """
    def _find(pattern: str) -> Optional[str]:
        m = re.search(pattern, raw, re.MULTILINE)
        return m.group(1).strip() if m else None

    def _find_unique(pattern: str) -> Optional[str]:
        matches = re.findall(pattern, raw, re.MULTILINE)
        return matches[0].strip() if len(matches) == 1 else None

    board_type = _find_unique(r"^Board type reads as:\s*(.+)$")
    # v0.9.16 prints "Boot partition is: ...", v0.10.2+ prints "First-try boot partition is: ..."
    # Fail closed on duplicate partition lines.
    boot_partition = _find_unique(r"^(?:First-try boot|Boot) partition is:\s*(.+)$")
    pc_loc_matches = re.findall(r"^Program counter is in:\s*(.+)$", raw, re.MULTILINE)
    if len(pc_loc_matches) == 1:
        pc_loc: Optional[str] = pc_loc_matches[0].strip().strip('"')
    elif len(pc_loc_matches) > 1:
        pc_loc = "<duplicate Program counter lines>"
    else:
        pc_loc = None
    semver = _find_unique(r"^Semver is:\s*(.+)$")
    description = _find(r"^Description is:\s*(.+)$")
    stepping = _find(r"^Stepping is:\s*(.+)$")
    boot0_sha512 = _find_unique(r"^boot0 partition:\s*([0-9a-fA-F]{128})$")
    boot1_sha512 = _find_unique(r"^boot1 partition:\s*([0-9a-fA-F]{128})$")

    boot0_sig_line: Optional[str] = None
    boot0_seen = 0
    boot0_failed = False
    boot0_valid = False
    boot1_sig_line: Optional[str] = None
    boot1_seen = 0
    boot1_failed = False
    boot1_valid = False
    next_stage_line: Optional[str] = None
    next_stage_seen = 0
    next_stage_failed = False
    next_stage_valid = False

    for line in raw.splitlines():
        s = line.strip()
        s_lower = s.lower()
        if s.startswith("Boot0:"):
            boot0_seen += 1
            boot0_sig_line = s
            if boot0_seen > 1 or not _audit_sig_line_valid(s, "Boot0:"):
                boot0_failed = True
            boot0_valid = (boot0_seen == 1) and not boot0_failed
        elif s.startswith("Boot0 did not validate") or (
            s.startswith("Boot0 ") and any(m in s_lower for m in _AUDIT_FAILURE_MARKERS)
        ):
            boot0_seen += 1
            boot0_sig_line = s
            boot0_failed = True
            boot0_valid = False
        elif s.startswith("Boot1:"):
            boot1_seen += 1
            boot1_sig_line = s
            if boot1_seen > 1 or not _audit_sig_line_valid(s, "Boot1:"):
                boot1_failed = True
            boot1_valid = (boot1_seen == 1) and not boot1_failed
        elif s.startswith("Boot1 did not validate") or (
            s.startswith("Boot1 ") and any(m in s_lower for m in _AUDIT_FAILURE_MARKERS)
        ):
            boot1_seen += 1
            boot1_sig_line = s
            boot1_failed = True
            boot1_valid = False
        elif s.startswith("Next stage:"):
            next_stage_seen += 1
            next_stage_line = s
            if next_stage_seen > 1 or not _audit_sig_line_valid(s, "Next stage:"):
                next_stage_failed = True
            next_stage_valid = (next_stage_seen == 1) and not next_stage_failed
        elif s.startswith("Next stage did not validate") or (
            s.startswith("Next stage ") and any(m in s_lower for m in _AUDIT_FAILURE_MARKERS)
        ):
            next_stage_seen += 1
            next_stage_line = s
            next_stage_failed = True
            next_stage_valid = False

    return AuditInfo(
        raw_output=raw,
        board_type=board_type,
        boot_partition=boot_partition,
        pc_loc=pc_loc,
        semver=semver,
        description=description,
        stepping=stepping,
        boot0_sig_line=boot0_sig_line,
        boot0_valid=boot0_valid,
        boot1_sig_line=boot1_sig_line,
        boot1_valid=boot1_valid,
        boot0_sha512=boot0_sha512.lower() if boot0_sha512 else None,
        boot1_sha512=boot1_sha512.lower() if boot1_sha512 else None,
        next_stage_line=next_stage_line,
        next_stage_valid=next_stage_valid,
    )


# ---------------------------------------------------------------------------
# Hard Safety Gate 2: Mandatory Pre-Flight & Post-Flash Integrity Checks
# ---------------------------------------------------------------------------


def _is_primary_partition(value: Optional[str]) -> bool:
    if value is None:
        return False
    return value.strip() in ("Ok(PrimaryPartition)", "PrimaryPartition")


def _is_alpha1_legacy_no_pc_loc(semver: Optional[str]) -> bool:
    """Only Alpha-1 `boot1` v0.9.16 omits the `Program counter is in:` audit line."""
    if not semver:
        return False
    return bool(re.match(r"^v?0\.9\.16(?:[-+]|$)", semver.strip()))


def run_preflight(client: Boot1Client) -> PreflightResult:
    """Verify bootwait == Enable, primary boot1 partition, and capture baseline audit state."""
    # Disable local echo during structured probing to keep parsing crisp
    try:
        client.set_local_echo(False)
    except FlashError:
        # Continue even if localecho didn't respond cleanly; run_command tolerates echo
        pass

    bootwait = client.query_bootwait()
    if bootwait != "Enable":
        raise SafetyError(
            f"SAFETY INTERLOCK: bootwait is {bootwait!r} (MUST be 'Enable')! "
            "ABORTING to preserve zero-touch remote recovery."
        )

    altboot = client.query_altboot()
    if not _is_primary_partition(altboot):
        raise SafetyError(
            f"SAFETY INTERLOCK: altboot partition is {altboot!r} (MUST be PrimaryPartition)! "
            "Refusing to flash while AlternatePartition is selected (xous-core#941)."
        )

    audit = client.query_audit()
    if not audit.board_type:
        raise SafetyError(
            "SAFETY INTERLOCK: Failed to parse `audit` output (missing Board type)."
        )
    if not _is_primary_partition(audit.boot_partition):
        raise SafetyError(
            f"SAFETY INTERLOCK: audit boot partition is {audit.boot_partition!r} "
            "(MUST be reported and equal PrimaryPartition)!"
        )
    if audit.pc_loc is None:
        if not _is_alpha1_legacy_no_pc_loc(audit.semver):
            raise SafetyError(
                f"SAFETY INTERLOCK: audit output did not report 'Program counter is in:' "
                f"(semver={audit.semver!r}; omission is only permitted on Alpha-1 boot1 v0.9.16). "
                "Refusing to flash without confirming PC is in 'boot1'."
            )
    elif audit.pc_loc != "boot1":
        raise SafetyError(
            f"SAFETY INTERLOCK: Program counter is in {audit.pc_loc!r} (MUST be 'boot1', NOT 'altboot1')! "
            "Flashing an app while running altboot1 overwrites boot1 and bricks the board."
        )
    if not audit.boot0_valid or not audit.boot1_valid:
        raise SafetyError(
            "SAFETY INTERLOCK: Pre-flight `audit` did not report valid Boot0/Boot1 signatures "
            f"(boot0={audit.boot0_sig_line!r}, boot1={audit.boot1_sig_line!r})."
        )
    if (
        audit.boot0_sha512 is None or audit.boot1_sha512 is None
    ) and not _is_alpha1_legacy_no_pc_loc(audit.semver):
        raise SafetyError(
            "SAFETY INTERLOCK: Pre-flight `audit` did not report boot0/boot1 SHA-512 hashes "
            f"(semver={audit.semver!r}; omission is only permitted on Alpha-1 boot1 v0.9.16)."
        )

    has_crc = client.query_has_crc()
    usb_speed = client.query_usb_speed()
    return PreflightResult(
        bootwait=bootwait,
        altboot=altboot,
        has_crc=has_crc,
        usb_speed=usb_speed,
        audit=audit,
    )


def verify_post_flash_audit(
    client: Boot1Client, baseline: AuditInfo
) -> AuditInfo:
    """Re-run `audit` and verify boot0/boot1 signatures and (when reported) SHA-512 hashes are unchanged."""
    after = client.query_audit()
    if not after.boot0_valid or not after.boot1_valid:
        raise SafetyError(
            "CRITICAL INTEGRITY FAILURE: Post-flash `audit` reports invalid Boot0/Boot1 signature! "
            f"(boot0={after.boot0_sig_line!r}, boot1={after.boot1_sig_line!r}). "
            "DO NOT RESET OR POWER-CYCLE!"
        )
    if after.boot0_sig_line != baseline.boot0_sig_line:
        raise SafetyError(
            "CRITICAL INTEGRITY FAILURE: Boot0 validation line changed! "
            f"before={baseline.boot0_sig_line!r} after={after.boot0_sig_line!r}. "
            "DO NOT RESET OR POWER-CYCLE!"
        )
    if after.boot1_sig_line != baseline.boot1_sig_line:
        raise SafetyError(
            "CRITICAL INTEGRITY FAILURE: Boot1 validation line changed! "
            f"before={baseline.boot1_sig_line!r} after={after.boot1_sig_line!r}. "
            "DO NOT RESET OR POWER-CYCLE!"
        )
    if after.boot_partition != baseline.boot_partition or not _is_primary_partition(after.boot_partition):
        raise SafetyError(
            "CRITICAL INTEGRITY FAILURE: Boot partition changed in post-flash `audit`! "
            f"before={baseline.boot_partition!r} after={after.boot_partition!r}. "
            "DO NOT RESET OR POWER-CYCLE!"
        )
    if after.pc_loc != baseline.pc_loc:
        raise SafetyError(
            "CRITICAL INTEGRITY FAILURE: Program counter location changed in post-flash `audit`! "
            f"before={baseline.pc_loc!r} after={after.pc_loc!r}. "
            "DO NOT RESET OR POWER-CYCLE!"
        )
    if after.semver != baseline.semver:
        raise SafetyError(
            "CRITICAL INTEGRITY FAILURE: boot1 semver changed in post-flash `audit`! "
            f"before={baseline.semver!r} after={after.semver!r}. "
            "DO NOT RESET OR POWER-CYCLE!"
        )
    if after.board_type != baseline.board_type:
        raise SafetyError(
            "CRITICAL INTEGRITY FAILURE: Board type changed in post-flash `audit`! "
            f"before={baseline.board_type!r} after={after.board_type!r}. "
            "DO NOT RESET OR POWER-CYCLE!"
        )
    if baseline.boot0_sha512 is not None:
        if after.boot0_sha512 != baseline.boot0_sha512:
            raise SafetyError(
                "CRITICAL INTEGRITY FAILURE: boot0 partition SHA-512 CHANGED! "
                f"before={baseline.boot0_sha512} after={after.boot0_sha512}. "
                "DO NOT RESET OR POWER-CYCLE!"
            )
    if baseline.boot1_sha512 is not None:
        if after.boot1_sha512 != baseline.boot1_sha512:
            raise SafetyError(
                "CRITICAL INTEGRITY FAILURE: boot1 partition SHA-512 CHANGED! "
                f"before={baseline.boot1_sha512} after={after.boot1_sha512}. "
                "DO NOT RESET OR POWER-CYCLE!"
            )
    return after


# ---------------------------------------------------------------------------
# Method A: Direct Raw `/dev/bao-uf2` Virtual FAT32 MSC Writer (No Root/Mount)
# ---------------------------------------------------------------------------


def _read_sector_at(fd: int, offset: int, use_direct: bool) -> bytes:
    """Read a 512-byte sector at a 4 KiB-aligned byte offset (page-aligned when O_DIRECT is active)."""
    if offset % MSC_PAGE_ALIGN != 0:
        raise ValueError(f"offset 0x{offset:x} must be {MSC_PAGE_ALIGN}-byte aligned")
    if use_direct:
        buf = mmap.mmap(-1, MSC_PAGE_ALIGN)
        try:
            if hasattr(os, "preadv"):
                n = os.preadv(fd, [buf], offset)
            else:
                os.lseek(fd, offset, os.SEEK_SET)
                n = os.readv(fd, [buf])
            return bytes(buf[: min(n, UF2_BLOCK_SIZE)])
        finally:
            buf.close()
    return os.pread(fd, UF2_BLOCK_SIZE, offset)


def _write_aligned_chunk(fd: int, data: bytes, use_direct: bool) -> None:
    if use_direct:
        buf = mmap.mmap(-1, len(data))
        try:
            buf.write(data)
            view = memoryview(buf)
            try:
                total = 0
                while total < len(data):
                    sub = view[total:]
                    try:
                        written = os.write(fd, sub)
                    finally:
                        sub.release()
                    if written <= 0:
                        raise FlashError(
                            f"Short MSC write: wrote {total} of {len(data)} bytes"
                        )
                    total += written
            finally:
                view.release()
        finally:
            buf.close()
    else:
        view = memoryview(data)
        try:
            total = 0
            while total < len(data):
                sub = view[total:]
                try:
                    written = os.write(fd, sub)
                finally:
                    sub.release()
                if written <= 0:
                    raise FlashError(
                        f"Short MSC write: wrote {total} of {len(data)} bytes"
                    )
                total += written
        finally:
            view.release()


def _stat_rdev_pair(st: os.stat_result) -> Optional[Tuple[int, int]]:
    rdev = getattr(st, "st_rdev", None)
    if not isinstance(rdev, int) or rdev == 0:
        return None
    return (os.major(rdev), os.minor(rdev))


def _read_sysfs_hex(path: str) -> Optional[str]:
    try:
        with open(path, "r", encoding="ascii") as f:
            val = f.read(64).strip().lower()
            return val if val else None
    except OSError:
        return None


def _resolve_sysfs_usb_device(
    dev_kind: str,
    major: int,
    minor: int,
    *,
    sysfs_root: str = "/sys",
) -> Optional[Tuple[Optional[str], Optional[str], Optional[str]]]:
    """
    Resolve Linux `/sys/dev/{char|block}/{major}:{minor}` to its parent USB device directory
    and `(idVendor, idProduct)`.

    Returns:
      - `None` if `/sys/dev/{dev_kind}/{major}:{minor}` does not exist (non-Linux, PTY, mock fd).
      - `(None, None, None)` if the sysfs node exists (real kernel device) but has NO USB parent.
      - `(usb_dir, vid_or_none, pid_or_none)` if a parent USB device directory is found.
    """
    sysfs_link = os.path.join(sysfs_root, "dev", dev_kind, f"{major}:{minor}")
    if not os.path.exists(sysfs_link):
        return None
    root_real = os.path.realpath(sysfs_root)
    cur = os.path.realpath(sysfs_link)
    while cur and cur != root_real and cur != os.path.dirname(cur):
        vid_path = os.path.join(cur, "idVendor")
        pid_path = os.path.join(cur, "idProduct")
        if os.path.isfile(vid_path) and os.path.isfile(pid_path):
            return (cur, _read_sysfs_hex(vid_path), _read_sysfs_hex(pid_path))
        cur = os.path.dirname(cur)
    return (None, None, None)


def _check_baochip_vid_pid(label: str, vid: Optional[str], pid: Optional[str]) -> None:
    if vid != BAOCHIP_USB_VID or pid != BAOCHIP_USB_PID:
        raise SafetyError(
            f"SAFETY INTERLOCK: {label} USB VID:PID {vid or '?'}:{pid or '?'} "
            f"!= expected Baochip-1x {BAOCHIP_USB_VID}:{BAOCHIP_USB_PID}. "
            "Refusing Baochip device access!"
        )


def verify_cdc_usb_identity(
    cdc_st: os.stat_result,
    *,
    cdc_dev_path: str,
    sysfs_root: Optional[str] = None,
) -> None:
    """
    On Linux when `/sys/dev/char` exists, fail closed unless `/sys/dev/char/{maj}:{min}`
    resolves to a USB device with Baochip VID:PID `1d50:6196` (MED-5).
    """
    root = _DEFAULT_SYSFS_ROOT if sysfs_root is None else sysfs_root
    if not (sys.platform.startswith("linux") and os.path.isdir(os.path.join(root, "dev", "char"))):
        return
    rdev = _stat_rdev_pair(cdc_st)
    if rdev is None:
        raise SafetyError(
            f"SAFETY INTERLOCK: CDC target {cdc_dev_path!r} has no valid char device major:minor; "
            "cannot verify Baochip USB identity!"
        )
    info = _resolve_sysfs_usb_device("char", rdev[0], rdev[1], sysfs_root=root)
    if info is None:
        raise SafetyError(
            f"SAFETY INTERLOCK: CDC target {cdc_dev_path!r} ({rdev[0]}:{rdev[1]}) has no sysfs "
            f"char entry under {root!r}; cannot verify Baochip USB identity!"
        )
    usb_dir, vid, pid = info
    if usb_dir is None:
        raise SafetyError(
            f"SAFETY INTERLOCK: CDC target {cdc_dev_path!r} ({rdev[0]}:{rdev[1]}) is not backed "
            "by a USB device in sysfs. Refusing serial open!"
        )
    _check_baochip_vid_pid(f"CDC target {cdc_dev_path!r}", vid, pid)


def verify_msc_usb_identity_and_pairing(
    msc_st: os.stat_result,
    *,
    uf2_dev_path: str,
    cdc_dev_path: Optional[str] = None,
    cdc_fd: Optional[int] = None,
    sysfs_root: Optional[str] = None,
) -> None:
    """
    On Linux with real sysfs entries, verify that:
      1. The MSC block device resolves to a USB device with Baochip VID:PID (`1d50:6196`).
      2. When a CDC device (`cdc_fd` or `cdc_dev_path`) is supplied, it resolves to the EXACT SAME
         physical parent USB device and expected Baochip VID:PID (`1d50:6196`).
    """
    root = _DEFAULT_SYSFS_ROOT if sysfs_root is None else sysfs_root
    msc_info: Optional[Tuple[Optional[str], Optional[str], Optional[str]]] = None
    msc_rdev = _stat_rdev_pair(msc_st)
    if msc_rdev is not None:
        msc_info = _resolve_sysfs_usb_device(
            "block", msc_rdev[0], msc_rdev[1], sysfs_root=root
        )
        if msc_info is None:
            if sys.platform.startswith("linux") and os.path.isdir(
                os.path.join(root, "dev", "block")
            ):
                raise SafetyError(
                    f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} "
                    f"({msc_rdev[0]}:{msc_rdev[1]}) has no sysfs block entry under "
                    f"{root!r}; cannot verify Baochip USB identity!"
                )
        else:
            msc_usb_dir, msc_vid, msc_pid = msc_info
            if msc_usb_dir is None:
                raise SafetyError(
                    f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} "
                    f"({msc_rdev[0]}:{msc_rdev[1]}) is not backed by a USB device in sysfs. "
                    "Refusing raw sector write!"
                )
            _check_baochip_vid_pid(f"MSC target {uf2_dev_path!r}", msc_vid, msc_pid)

    if cdc_fd is None and cdc_dev_path is None:
        return

    cdc_st = os.fstat(cdc_fd) if cdc_fd is not None else os.stat(cdc_dev_path)  # type: ignore[arg-type]
    cdc_info: Optional[Tuple[Optional[str], Optional[str], Optional[str]]] = None
    if stat.S_ISCHR(cdc_st.st_mode):
        cdc_rdev = _stat_rdev_pair(cdc_st)
        if cdc_rdev is not None:
            cdc_info = _resolve_sysfs_usb_device(
                "char", cdc_rdev[0], cdc_rdev[1], sysfs_root=root
            )

    if cdc_info is not None:
        cdc_usb_dir, cdc_vid, cdc_pid = cdc_info
        if cdc_usb_dir is None:
            raise SafetyError(
                f"SAFETY INTERLOCK: CDC device {cdc_dev_path!r} is not backed by a USB device "
                "in sysfs; cannot verify CDC<->MSC pairing."
            )
        _check_baochip_vid_pid(f"CDC device {cdc_dev_path!r}", cdc_vid, cdc_pid)
        if msc_info is None:
            raise SafetyError(
                f"SAFETY INTERLOCK: CDC device {cdc_dev_path!r} is a real USB device "
                f"({cdc_usb_dir}), but MSC target {uf2_dev_path!r} has no matching sysfs block "
                "entry; cannot verify CDC<->MSC pairing."
            )
        if msc_info[0] != cdc_usb_dir:
            raise SafetyError(
                f"SAFETY INTERLOCK: CDC device {cdc_dev_path!r} ({cdc_usb_dir}) and MSC target "
                f"{uf2_dev_path!r} ({msc_info[0]}) belong to DIFFERENT physical USB devices! "
                "Refusing raw sector write."
            )
    elif msc_info is not None:
        raise SafetyError(
            f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} is a real USB block device "
            f"({msc_info[0]}), but CDC device {cdc_dev_path!r} has no matching sysfs char entry; "
            "cannot verify CDC<->MSC pairing."
        )


def _get_block_device_size(fd: int) -> int:
    """Return total byte size of a block device (via Linux BLKGETSIZE64 ioctl) or regular file."""
    try:
        import fcntl

        buf = bytearray(8)
        fcntl.ioctl(fd, 0x80081272, buf)  # Linux BLKGETSIZE64
        return struct.unpack("<Q", buf)[0]
    except (ImportError, OSError):
        pass
    size = os.lseek(fd, 0, os.SEEK_END)
    os.lseek(fd, 0, os.SEEK_SET)
    return size


def _is_same_or_partition_path(src_real: str, target_real: str) -> bool:
    if src_real == target_real:
        return True
    if src_real.startswith(target_real):
        suffix = src_real[len(target_real) :]
        if suffix.isdigit() or (suffix.startswith("p") and suffix[1:].isdigit()):
            return True
    return False


def _check_msc_not_mounted(
    uf2_dev_path: str,
    msc_st: os.stat_result,
    *,
    mounts_path: str = "/proc/self/mounts",
) -> None:
    """Refuse raw MSC writes if the target block device (or any of its partitions) is mounted."""
    try:
        with open(mounts_path, "r", encoding="utf-8", errors="replace") as f:
            mount_lines = f.readlines()
    except OSError as exc:
        if sys.platform.startswith("linux"):
            raise SafetyError(
                f"SAFETY INTERLOCK: Failed to read mount table {mounts_path!r} ({exc}); "
                "refusing raw sector write without confirming target is unmounted!"
            ) from exc
        return

    target_real = os.path.realpath(uf2_dev_path)
    target_rdev = _stat_rdev_pair(msc_st)
    for line in mount_lines:
        parts = line.split()
        if len(parts) < 2:
            continue
        src_raw, mount_point = parts[0], parts[1]
        src = src_raw.replace("\\040", " ")
        if src == uf2_dev_path or _is_same_or_partition_path(os.path.realpath(src), target_real):
            raise SafetyError(
                f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} is currently mounted "
                f"(source={src!r}, mountpoint={mount_point!r}). Unmount before raw sector write!"
            )
        if target_rdev is not None and src.startswith("/"):
            try:
                src_st = os.stat(src)
            except OSError:
                continue
            if stat.S_ISBLK(src_st.st_mode) and _stat_rdev_pair(src_st) == target_rdev:
                raise SafetyError(
                    f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} (rdev {target_rdev[0]}:{target_rdev[1]}) "
                    f"is currently mounted as {src!r} at {mount_point!r}. Unmount before raw sector write!"
                )


def flash_via_raw_msc(
    image: Uf2Image,
    uf2_dev_path: str,
    *,
    start_offset: int = MSC_DEFAULT_OFFSET,
    chunk_size: int = MSC_APP_BUF_LEN,
    use_direct: bool = False,
    settle_secs: float = 0.5,
    progress_cb=None,
    cdc_dev_path: Optional[str] = None,
    cdc_fd: Optional[int] = None,
    sysfs_root: Optional[str] = None,
    mounts_path: str = "/proc/self/mounts",
) -> Dict[str, int]:
    """
    Write validated 512-byte UF2 blocks directly to `/dev/bao-uf2` with ZERO `mount`.

    Safety invariants on MSC geometry:
      - `start_offset` >= `0x0042_0000` (past boot1 virtual FAT32 metadata & SRAM ramdisk)
      - `start_offset` % 4096 == 0
      - `end_offset` <= `0x01FF_FE00` (below boot1's 16-bit SCSI WRITE(10) LBA wrap limit)
    """
    if start_offset < MSC_MIN_SAFE_OFFSET:
        raise SafetyError(
            f"MSC start_offset 0x{start_offset:x} < safe minimum 0x{MSC_MIN_SAFE_OFFSET:x} "
            "(would overlap boot1 virtual FAT32 metadata / SRAM disk)"
        )
    if start_offset % MSC_PAGE_ALIGN != 0:
        raise SafetyError(
            f"MSC start_offset 0x{start_offset:x} must be {MSC_PAGE_ALIGN}-byte aligned"
        )
    if chunk_size <= 0 or chunk_size % MSC_PAGE_ALIGN != 0:
        raise SafetyError(
            f"MSC chunk_size {chunk_size} must be a positive multiple of {MSC_PAGE_ALIGN}"
        )

    stream = b"".join(blk.raw for blk in image.blocks)
    # Pad final tail to 4096-byte boundary with zero sectors (ignored by boot1 Uf2Block::from_bytes)
    pad_len = (-len(stream)) % MSC_PAGE_ALIGN
    padded = stream + (b"\x00" * pad_len)

    end_offset = start_offset + len(padded)
    if end_offset > MSC_MAX_END_OFFSET:
        raise SafetyError(
            f"MSC write range [0x{start_offset:x}, 0x{end_offset:x}) exceeds 16-bit LBA limit "
            f"0x{MSC_MAX_END_OFFSET:x} (boot1 handlers.rs:852-853)"
        )

    open_flags = os.O_RDWR | os.O_SYNC | os.O_NONBLOCK
    # MED-4: Include O_EXCL when opening Linux block devices (atomic BLK_OPEN_EXCL holder claim
    # fails with EBUSY if mounted/busy; harmless no-op on non-block mock files in unit tests).
    if sys.platform.startswith("linux") and hasattr(os, "O_EXCL"):
        try:
            pre_st = os.stat(uf2_dev_path)
        except OSError:
            pre_st = None
        if pre_st is None or stat.S_ISBLK(pre_st.st_mode):
            open_flags |= os.O_EXCL
    direct_active = False
    try:
        if use_direct and hasattr(os, "O_DIRECT"):
            try:
                fd = os.open(uf2_dev_path, open_flags | os.O_DIRECT)
                direct_active = True
            except OSError as exc:
                if exc.errno == errno.EINVAL:
                    fd = os.open(uf2_dev_path, open_flags)
                else:
                    raise
        else:
            fd = os.open(uf2_dev_path, open_flags)
    except OSError as exc:
        if exc.errno == errno.EBUSY:
            raise SafetyError(
                f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} is busy or mounted "
                "(exclusive O_EXCL open failed with EBUSY). Refusing raw sector write!"
            ) from exc
        raise

    try:
        st = os.fstat(fd)
        if not stat.S_ISBLK(st.st_mode):
            raise SafetyError(
                f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} is not a block device "
                f"(st_mode=0o{st.st_mode:o}). Refusing raw sector write."
            )
        verify_msc_usb_identity_and_pairing(
            st,
            uf2_dev_path=uf2_dev_path,
            cdc_dev_path=cdc_dev_path,
            cdc_fd=cdc_fd,
            sysfs_root=sysfs_root,
        )
        _check_msc_not_mounted(uf2_dev_path, st, mounts_path=mounts_path)
        dev_size = _get_block_device_size(fd)
        if dev_size < end_offset:
            raise SafetyError(
                f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} size {dev_size} bytes "
                f"< required end_offset 0x{end_offset:x} ({end_offset} bytes). "
                "Refusing raw sector write to undersized device!"
            )
        os.set_blocking(fd, True)

        sector0 = _read_sector_at(fd, MSC_MBR_OFFSET, direct_active)
        if (
            len(sector0) != UF2_BLOCK_SIZE
            or sector0[510:512] != b"\x55\xaa"
            or sector0[0x1C2] != 0x0C
            or struct.unpack_from("<I", sector0, 0x1C6)[0] != 0x80
        ):
            raise SafetyError(
                f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} MBR @ 0x0 does not match "
                "Baochip-1x FAT32 partition layout (expected 0x55AA, type=0x0C, LBA=0x80). "
                "Refusing raw sector write to avoid overwriting an unrelated block device!"
            )

        vbr = _read_sector_at(fd, MSC_VBR_OFFSET, direct_active)
        if (
            len(vbr) != UF2_BLOCK_SIZE
            or vbr[510:512] != b"\x55\xaa"
            or vbr[0x52:0x5A] != b"FAT32   "
        ):
            raise SafetyError(
                f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} VBR @ 0x10000 does not match "
                "Baochip-1x FAT32 boot record (expected 0x55AA and 'FAT32   '). "
                "Refusing raw sector write to avoid overwriting an unrelated block device!"
            )

        root_dir = _read_sector_at(fd, MSC_ROOT_DIR_OFFSET, direct_active)
        if (
            len(root_dir) != UF2_BLOCK_SIZE
            or root_dir[:12] != MSC_VOLUME_LABEL_PRIMARY
        ):
            raise SafetyError(
                f"SAFETY INTERLOCK: MSC target {uf2_dev_path!r} root directory @ 0x410000 "
                f"volume label {root_dir[:12]!r} != {MSC_VOLUME_LABEL_PRIMARY!r} "
                "(rejects unrelated disks and alt-boot1 'ALTCHIP'). "
                "Refusing raw sector write!"
            )

        os.lseek(fd, start_offset, os.SEEK_SET)
        total_written = 0
        for off in range(0, len(padded), chunk_size):
            chunk = padded[off : off + chunk_size]
            _write_aligned_chunk(fd, chunk, direct_active)
            total_written += len(chunk)
            if progress_cb is not None:
                blocks_done = min(len(image.blocks), total_written // UF2_BLOCK_SIZE)
                progress_cb(blocks_done, len(image.blocks))
        os.fsync(fd)
    finally:
        os.close(fd)

    if settle_secs > 0:
        time.sleep(settle_secs)

    return {
        "start_offset": start_offset,
        "end_offset": end_offset,
        "uf2_blocks": len(image.blocks),
        "bytes_written": len(padded),
        "zero_pad_bytes": pad_len,
        "o_direct": int(direct_active),
    }


# ---------------------------------------------------------------------------
# Method B: `boot1` Serial CDC `uf2` Flasher (1-arg & 2-arg CRC32 auto-detect)
# ---------------------------------------------------------------------------


def flash_via_cdc(
    image: Uf2Image,
    client: Boot1Client,
    *,
    has_crc: bool,
    max_retries: int = 5,
    block_timeout_s: float = 5.0,
    progress_cb=None,
) -> Dict[str, int]:
    """Flash every validated UF2 block via `boot1` CDC REPL `uf2` command with per-block ACK."""
    if max_retries < 1:
        raise ValueError(f"max_retries must be >= 1, got {max_retries}")

    retries_used = 0
    for idx, blk in enumerate(image.blocks):
        b64 = base64.b64encode(blk.raw).decode("ascii")
        expected_crc = blk.crc32
        cmd = f"uf2 {b64} {expected_crc:08x}" if has_crc else f"uf2 {b64}"

        acked = False
        last_err = "no response"
        for attempt in range(1, max_retries + 1):
            if attempt > 1:
                client.settle_and_flush_rx(0.25)
            elif idx == 0:
                client.settle_and_flush_rx(0.05)
            else:
                client.drain(0.0)
            client.send_raw_line(cmd)

            deadline = time.monotonic() + block_timeout_s
            while True:
                rem = deadline - time.monotonic()
                if rem <= 0:
                    last_err = f"timeout after {block_timeout_s:.1f}s"
                    break
                line = client.read_line(timeout_s=rem)
                if line is None:
                    last_err = f"timeout after {block_timeout_s:.1f}s"
                    break
                s = line.strip()
                if "Invalid write address" in s:
                    raise SafetyError(
                        f"boot1 rejected block {idx} @ 0x{blk.target_addr:08x}: {s}"
                    )
                if "Write error" in s:
                    raise FlashError(
                        f"boot1 RRAM write error on block {idx} @ 0x{blk.target_addr:08x}: {s}"
                    )
                if "uf2 query malformed" in s or "uf2 [base64 data]" in s:
                    raise FlashError(
                        f"boot1 uf2 protocol mismatch (has_crc={has_crc}): {s}"
                    )
                if not s or s == cmd:
                    continue
                if RE_CRC_ERROR.fullmatch(s) or "Corrupt base64" in s or "Decode error" in s:
                    last_err = s
                    break

                if has_crc:
                    m = RE_UF2_ACK_CRC.fullmatch(s)
                    if m:
                        ack_len = int(m.group(1), 10)
                        ack_addr = int(m.group(2), 16)
                        ack_crc = int(m.group(3), 16)
                        if (
                            ack_len == blk.payload_size
                            and ack_addr == blk.target_addr
                            and ack_crc == expected_crc
                        ):
                            acked = True
                            break
                        last_err = (
                            f"ACK mismatch: got len={ack_len} addr=0x{ack_addr:x} crc={ack_crc:08x}, "
                            f"expected len={blk.payload_size} addr=0x{blk.target_addr:x} crc={expected_crc:08x}"
                        )
                        break
                else:
                    m = RE_UF2_ACK_NOCRC.fullmatch(s)
                    if m:
                        ack_len = int(m.group(1), 10)
                        ack_addr = int(m.group(2), 16)
                        if ack_len == blk.payload_size and ack_addr == blk.target_addr:
                            acked = True
                            break
                        last_err = (
                            f"ACK mismatch: got len={ack_len} addr=0x{ack_addr:x}, "
                            f"expected len={blk.payload_size} addr=0x{blk.target_addr:x}"
                        )
                        break

            if acked:
                break
            retries_used += 1
            if attempt == max_retries:
                raise FlashError(
                    f"Block {idx}/{len(image.blocks)} @ 0x{blk.target_addr:08x} failed after "
                    f"{max_retries} attempts (last error: {_sanitize_display(last_err)})"
                )

        if progress_cb is not None:
            progress_cb(idx + 1, len(image.blocks))

    return {
        "uf2_blocks": len(image.blocks),
        "payload_bytes": image.total_payload_bytes,
        "has_crc": int(has_crc),
        "retries": retries_used,
    }


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------


def _parse_int(value: str) -> int:
    return int(value, 0)


def _parse_positive_int(value: str) -> int:
    v = int(value, 10)
    if v < 1:
        raise argparse.ArgumentTypeError(f"must be >= 1, got {v}")
    return v


def _parse_non_negative_float(value: str) -> float:
    v = float(value)
    if not math.isfinite(v) or v < 0.0:
        raise argparse.ArgumentTypeError(f"must be finite and >= 0, got {value!r}")
    return v


def _parse_sha256_hex(value: str) -> str:
    cleaned = value.strip().lower()
    if not re.fullmatch(r"[0-9a-f]{64}", cleaned):
        raise argparse.ArgumentTypeError(
            f"expected 64-character hex SHA-256 digest, got {value!r}"
        )
    return cleaned


def _print_uf2_summary(image: Uf2Image) -> None:
    print(f"  UF2 blocks    : {len(image.blocks)} ({len(image.blocks) * UF2_BLOCK_SIZE} B file)")
    print(f"  Payload bytes : {image.total_payload_bytes} B")
    print(f"  RRAM range    : 0x{image.min_addr:08x} .. 0x{image.max_addr_end:08x}")
    print(f"  UF2 SHA-256   : {image.sha256}")
    sig_str = image.signature_key if image.signature_key else "UNSIGNED (--allow-unsigned)"
    print(f"  Ed25519ph sig : {sig_str}")


def _print_preflight_summary(pre: PreflightResult) -> None:
    desc = f" ({_sanitize_display(pre.audit.description)})" if pre.audit.description else ""
    print(f"  bootwait      : {_sanitize_display(pre.bootwait)} (OK)")
    print(f"  altboot       : {_sanitize_display(pre.altboot)} (OK)")
    print(f"  PC location   : {_sanitize_display(pre.audit.pc_loc) or 'not reported by this boot1'} (OK)")
    print(f"  board type    : {_sanitize_display(pre.audit.board_type) or 'unknown'}")
    print(f"  stepping      : {_sanitize_display(pre.audit.stepping) or 'not reported by this boot1'}")
    print(f"  boot1 semver  : {_sanitize_display(pre.audit.semver) or 'unknown'}{desc}")
    print(f"  USB speed     : {_sanitize_display(pre.usb_speed) or 'not reported by this boot1'}")
    print(f"  serial uf2    : {'2-arg CRC32 (has-crc=true)' if pre.has_crc else '1-arg legacy (no CRC)'}")
    print(f"  Boot0 sig     : {_sanitize_display(pre.audit.boot0_sig_line) or 'unknown'}")
    print(f"  Boot1 sig     : {_sanitize_display(pre.audit.boot1_sig_line) or 'unknown'}")
    if pre.audit.boot0_sha512 and pre.audit.boot1_sha512:
        print(f"  boot0 SHA-512 : {_sanitize_display(pre.audit.boot0_sha512[:24])}...")
        print(f"  boot1 SHA-512 : {_sanitize_display(pre.audit.boot1_sha512[:24])}...")
    else:
        print("  boot0/1 SHA512: not reported by this boot1 (using Boot0/Boot1 sig verification)")
    print(f"  next stage    : {_sanitize_display(pre.audit.next_stage_line) or 'unknown'}")


def _cmd_verify(args: argparse.Namespace) -> int:
    image = load_and_validate_uf2(
        args.uf2_file,
        max_addr_limit=args.max_addr,
        expected_sha256=args.expected_sha256,
        allow_unsigned=args.allow_unsigned,
    )
    print(f"[PASS] UF2 static safety gate passed: {args.uf2_file}")
    _print_uf2_summary(image)
    return 0


def _cmd_preflight(args: argparse.Namespace) -> int:
    ser = PosixCdcSerial(args.cdc)
    try:
        client = Boot1Client(ser)
        pre = run_preflight(client)
        try:
            client.set_local_echo(True)
        except (FlashError, OSError, termios.error):
            pass
    finally:
        ser.close()

    print(f"[PASS] boot1 pre-flight safety checks passed on {args.cdc}")
    _print_preflight_summary(pre)
    if args.save_audit:
        audit_flags = (
            os.O_WRONLY
            | os.O_CREAT
            | getattr(os, "O_NOFOLLOW", 0)
            | getattr(os, "O_NONBLOCK", 0)
        )
        fd = os.open(args.save_audit, audit_flags, 0o600)
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                raise SafetyError(
                    f"SAFETY INTERLOCK: --save-audit target {args.save_audit!r} is not a regular file "
                    f"(st_mode=0o{st.st_mode:o})."
                )
            os.ftruncate(fd, 0)
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                fd = -1
                f.write(pre.audit.raw_output + "\n")
        finally:
            if fd >= 0:
                os.close(fd)
        print(f"  Saved full audit log to {args.save_audit}")
    return 0


def _cmd_flash(args: argparse.Namespace) -> int:
    print(f"[1/4] Validating UF2 image: {args.uf2_file}")
    image = load_and_validate_uf2(
        args.uf2_file,
        max_addr_limit=args.max_addr,
        expected_sha256=args.expected_sha256,
        allow_unsigned=args.allow_unsigned,
    )
    _print_uf2_summary(image)

    print(f"[2/4] Running mandatory boot1 pre-flight safety checks on {args.cdc}")
    ser = PosixCdcSerial(args.cdc)
    client = Boot1Client(ser)
    boot_sent = False
    try:
        pre = run_preflight(client)
        _print_preflight_summary(pre)

        if args.dry_run:
            print("[DRY-RUN] All static & live pre-flight safety gates passed. No bytes written.")
            return 0

        def _progress(done: int, total: int) -> None:
            if done == total or done % 32 == 0:
                pct = (done * 100.0) / total
                sys.stdout.write(f"\r  Progress: {done}/{total} blocks ({pct:5.1f}%)")
                sys.stdout.flush()

        t0 = time.monotonic()
        if args.method == "msc":
            print(
                f"[3/4] Flashing via raw MSC device {args.uf2_dev} "
                f"@ offset 0x{args.msc_offset:08x} (no mount, no root)..."
            )
            stats = flash_via_raw_msc(
                image,
                args.uf2_dev,
                start_offset=args.msc_offset,
                use_direct=args.direct,
                settle_secs=args.settle_secs,
                progress_cb=_progress,
                cdc_dev_path=args.cdc,
                cdc_fd=ser.fd,
            )
        elif args.method == "cdc":
            mode = "2-arg CRC32" if pre.has_crc else "1-arg legacy"
            print(f"[3/4] Flashing via boot1 CDC serial `uf2` ({mode}) on {args.cdc}...")
            stats = flash_via_cdc(
                image,
                client,
                has_crc=pre.has_crc,
                max_retries=args.retries,
                progress_cb=_progress,
            )
        else:
            raise FlashError(f"Unsupported method: {args.method}")
        dt = time.monotonic() - t0
        print(f"\n  Transfer complete in {dt:.2f}s ({stats})")

        print("[4/4] Running post-flash `audit` integrity check...")
        after = verify_post_flash_audit(client, pre.audit)
        print(f"  Boot0 sig     : {_sanitize_display(after.boot0_sig_line)} (OK)")
        print(f"  Boot1 sig     : {_sanitize_display(after.boot1_sig_line)} (OK)")
        if pre.audit.boot0_sha512 and pre.audit.boot1_sha512:
            print("  boot0 SHA-512 : UNCHANGED (OK)")
            print("  boot1 SHA-512 : UNCHANGED (OK)")
        print(f"  next stage    : {_sanitize_display(after.next_stage_line) or 'unknown'}")

        if args.boot:
            if not after.next_stage_valid:
                raise SafetyError(
                    "SAFETY INTERLOCK: Refusing to send `boot` because post-flash `audit` "
                    f"reported invalid next-stage signature ({after.next_stage_line!r})! "
                    "Booting an unsigned image triggers die_no_std() hang."
                )
            bootwait_after = client.query_bootwait()
            if bootwait_after != "Enable":
                raise SafetyError(
                    "SAFETY INTERLOCK: Refusing to send `boot` because post-flash "
                    f"`bootwait check` returned {bootwait_after!r} (MUST be 'Enable')!"
                )
            print("[BOOT] Sending `boot` command to launch validated firmware...")
            client.send_boot()
            boot_sent = True
        else:
            print("[DONE] Image flashed & verified. Re-run with `--boot` (or send `boot\\r`) to launch.")
    finally:
        if not boot_sent:
            try:
                client.set_local_echo(True)
            except (FlashError, OSError, termios.error):
                pass
        ser.close()
    return 0


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="bao_flash.py",
        description="Unprivileged Baochip-1x UF2 Flasher & Safety Gate",
    )
    sub = p.add_subparsers(dest="cmd", required=True)

    pv = sub.add_parser("verify", help="Offline UF2 static safety gate only")
    pv.add_argument("uf2_file", help="Path to .uf2 firmware file")
    pv.add_argument(
        "--max-addr",
        type=_parse_int,
        default=RRAM_SAFE_END,
        help=f"Optional tighter upper RRAM bound (default 0x{RRAM_SAFE_END:08x})",
    )
    pv.add_argument(
        "--expected-sha256",
        type=_parse_sha256_hex,
        default=None,
        help="Pin expected 64-hex-char SHA-256 of the .uf2 file before proceeding",
    )
    pv.add_argument(
        "--allow-unsigned",
        action="store_true",
        help="Skip Baochip yumyBao3 Ed25519ph signature verification (offline synthetic tests only)",
    )
    pv.set_defaults(func=_cmd_verify)

    pp = sub.add_parser("preflight", help="Read-only boot1 pre-flight check via CDC REPL")
    pp.add_argument("--cdc", default="/dev/bao-cdc", help="CDC REPL path (default /dev/bao-cdc)")
    pp.add_argument("--save-audit", help="Save full `audit` output to file")
    pp.set_defaults(func=_cmd_preflight)

    pf = sub.add_parser("flash", help="Guarded UF2 flash via raw /dev/bao-uf2 (msc) or /dev/bao-cdc (cdc)")
    pf.add_argument("uf2_file", help="Path to .uf2 firmware file")
    pf.add_argument(
        "--method",
        choices=("msc", "cdc"),
        default="cdc",
        help="Flashing transport: 'cdc' (per-block ACK+CRC, default) or 'msc' (fast raw /dev/bao-uf2)",
    )
    pf.add_argument("--cdc", default="/dev/bao-cdc", help="CDC REPL path (default /dev/bao-cdc)")
    pf.add_argument("--uf2-dev", default="/dev/bao-uf2", help="Raw MSC block device (default /dev/bao-uf2)")
    pf.add_argument(
        "--msc-offset",
        type=_parse_int,
        default=MSC_DEFAULT_OFFSET,
        help=f"Byte offset on raw MSC device (default 0x{MSC_DEFAULT_OFFSET:08x})",
    )
    pf.add_argument(
        "--direct",
        action="store_true",
        help="Try O_DIRECT on raw MSC device (auto-falls back to O_SYNC if EINVAL)",
    )
    pf.add_argument(
        "--settle-secs",
        type=_parse_non_negative_float,
        default=0.5,
        help="Post-fsync settle time for MSC mode in seconds (>= 0, default 0.5)",
    )
    pf.add_argument(
        "--retries",
        type=_parse_positive_int,
        default=5,
        help="Max per-block retries in CDC mode (>= 1, default 5)",
    )
    pf.add_argument(
        "--max-addr",
        type=_parse_int,
        default=RRAM_SAFE_END,
        help=f"Optional tighter upper RRAM bound (default 0x{RRAM_SAFE_END:08x})",
    )
    pf.add_argument(
        "--expected-sha256",
        type=_parse_sha256_hex,
        default=None,
        help="Pin expected 64-hex-char SHA-256 of the .uf2 file BEFORE opening /dev/bao-cdc or /dev/bao-uf2",
    )
    pf.add_argument(
        "--allow-unsigned",
        action="store_true",
        help="Skip Baochip yumyBao3 Ed25519ph signature verification (offline synthetic tests only)",
    )
    pf.add_argument(
        "--dry-run",
        action="store_true",
        help="Run UF2 validation and live boot1 preflight without writing any bytes",
    )
    pf.add_argument(
        "--boot",
        action="store_true",
        help="Send `boot` after post-flash audit confirms boot0/boot1 unchanged & next stage valid",
    )
    pf.set_defaults(func=_cmd_flash)

    return p


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    try:
        return args.func(args)
    except SafetyError as exc:
        print(f"SAFETY ABORT: {_sanitize_display(str(exc))}", file=sys.stderr)
        return 2
    except (FlashError, OSError, termios.error) as exc:
        print(f"FLASH ERROR: {_sanitize_display(str(exc))}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
