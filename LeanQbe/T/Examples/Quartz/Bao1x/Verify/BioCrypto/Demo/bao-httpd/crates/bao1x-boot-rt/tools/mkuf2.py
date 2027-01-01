#!/usr/bin/env python3
"""
mkuf2.py — Self-contained Baochip-1x (Dabao) ELF32 -> Ed25519ph-signed UF2 packer,
Stage-1.5 SRAM binary exporter, cryptographic verifier, and anti-brick auditor.

Zero external dependencies (Python 3.8+ standard library only).

Verified byte-for-byte against:
  - xous-core/libs/bao1x-api/src/signatures.rs (`SignatureInFlash`, `SealedFields`)
  - xous-core/libs/bao1x-hal/src/sigcheck.rs   (`validate_image`, `HEADER_LEN = 0x400`)
  - xous-core/tools/src/sign_image.rs          (`Version::Bao1xV1`, `bin_to_uf2`)
  - xous-core/bao1x-boot/boot1/src/platform/bao1x/usb/handlers.rs (UF2 bounds & family ID)
  - dabao-sdk/tools/sign_and_uf2.py            (dev key & dual-entry 0x300/0x400 layout)

Signature block layout (768 bytes = 0x300 at 0x6006_0000):
  0x000   4    _jal_instruction  (`jal x0, +0x300` = 0x3000_006F)
  0x004  64    signature         (RFC 8032 Ed25519ph over bytes [0x84 .. 0x300 + len(code)])
  0x044   4    aad_len           (0 => pure Ed25519ph mode)
  0x048  60    aad               (zeros)
  --- UNSIGNED_LEN = 132 (0x84) ---
  0x084   4    version           (0x0000_0100 = BAOCHIP_SIG_VERSION)
  0x088   8    magic             ([u32::from_be_bytes("yumy"), u32::from_be_bytes("Bao3")])
  0x090   4    signed_len        (636 + len(code))
  0x094   4    function_code     (6 = FunctionCode::Baremetal)
  0x098   4    anti_rollback     (1 = baremetal ARB in xous-core/signing/anti-rollback.hjson)
  0x09C  16    min_semver        (zeros)
  0x0AC  16    semver            (zeros)
  0x0BC 144    pubkeys[4]        (4 x (32 B pk + 4 B tag): bao1, bao2, beta, dev )
  0x14C  20    toolchain         (zeros)
  0x160   4    corrected_version (0x0000_0000 => compat with BOTH legacy and new boot1)
  0x164   4    pq_enabled        (0)
  0x168 144    pubkeys_pq[4]     (zeros)
  0x1F8 264    padding           (zeros)
  --- SIGBLOCK_LEN = 768 (0x300) ---
  0x300   4    _entry            (`j _start` trampoline for legacy boot1 / JAL)
  0x400 ...    _start            (exact jump target of current xous-core boot1 HEADER_LEN)
"""

from __future__ import annotations

import argparse
import base64
from collections import deque
import hashlib
import struct
import sys
import zlib
from pathlib import Path
from typing import Callable, Deque, Dict, List, NamedTuple, Optional, Set, Tuple

# ---------------------------------------------------------------------------
# Baochip-1x Ground-Truth Constants
# ---------------------------------------------------------------------------
BAOCHIP_1X_UF2_FAMILY = 0xA7D76373
BAREMETAL_START = 0x60060000
SIGBLOCK_LEN = 0x300  # 768 bytes
CODE_BASE_RRAM = BAREMETAL_START + SIGBLOCK_LEN  # 0x6006_0300
BOOT1_ENTRY_ADDR = BAREMETAL_START + 0x400       # 0x6006_0400
RRAM_DAY1_MAX_ADDR = 0x60160000                  # 1 MiB Day-1 soft cap
RRAM_HARD_MAX_ADDR = 0x603B0000                  # Hard ceiling (F-12: protects persisted Vault @ 0x603B_0000 & OWCs @ 0x603D_A000)
SRAM_BASE = 0x61000000
SRAM_END = 0x61200000
IFRAM0_BASE = 0x50000000
IFRAM0_END = 0x5001F000  # Top 4 KiB (0x5001_F000..0x5002_0000) reserved for boot1/console UART DMA
IFRAM1_BASE = 0x50020000
IFRAM1_END = 0x50040000

UNSIGNED_LEN = 132  # 0x84
SIG_VERSION = 0x00000100
MAGIC_WORD0 = int.from_bytes(b"yumy", "big")
MAGIC_WORD1 = int.from_bytes(b"Bao3", "big")
FUNC_BAREMETAL = 6
DEFAULT_ANTI_ROLLBACK = 1

UF2_MAGIC_START0 = 0x0A324655
UF2_MAGIC_START1 = 0x9E5D5157
UF2_MAGIC_END = 0x0AB16F30
UF2_FLAG_FAMILY_ID_PRESENT = 0x00002000
UF2_PAYLOAD_SIZE = 256

# Canonical public keys from xous-core/libs/bao1x-api/src/pubkeys/{bao1,bao2,beta,developer}.rs
PUBKEY_SLOTS: List[Tuple[bytes, bytes]] = [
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
]

# NOTE: Intentionally public upstream xous-core Baochip developer signing key — NOT a secret,
# and never accepted by fused production boards.
DEV_KEY_PKCS8_B64 = "MC4CAQAwBQYDK2VwBCIEIKindlyNoteThisIsADevKeyDontUseForProduction"
DEV_PUB = PUBKEY_SLOTS[3][0]

# ---------------------------------------------------------------------------
# Pure-Python RFC 8032 Ed25519ph (Sign + Verify, zero pip dependencies)
# ---------------------------------------------------------------------------
_P = (1 << 255) - 19
_L = (1 << 252) + 27742317777372353535851937790883648493
_D = (-121665 * pow(121666, -1, _P)) % _P
_I = pow(2, (_P - 1) // 4, _P)
_BY = (4 * pow(5, -1, _P)) % _P


def _recover_x(y: int, sign: int) -> int:
    if y >= _P:
        raise ValueError("y out of field")
    x2 = ((y * y - 1) * pow(_D * y * y + 1, -1, _P)) % _P
    if x2 == 0:
        if sign:
            raise ValueError("invalid sign for x=0")
        return 0
    x = pow(x2, (_P + 3) // 8, _P)
    if (x * x - x2) % _P != 0:
        x = (x * _I) % _P
    if (x * x - x2) % _P != 0:
        raise ValueError("point not on curve")
    if (x & 1) != sign:
        x = _P - x
    return x


_BX = _recover_x(_BY, 0)
_G = (_BX, _BY, 1, (_BX * _BY) % _P)  # Extended homogeneous coords (X, Y, Z, T)
_ID = (0, 1, 1, 0)


def _point_add(p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % _P
    b = ((y1 + x1) * (y2 + x2)) % _P
    c = (2 * _D * t1 * t2) % _P
    d = (2 * z1 * z2) % _P
    e = (b - a) % _P
    f = (d - c) % _P
    g = (d + c) % _P
    h = (b + a) % _P
    return ((e * f) % _P, (g * h) % _P, (f * g) % _P, (e * h) % _P)


def _point_mul(s: int, pt: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    res = _ID
    addend = pt
    while s > 0:
        if s & 1:
            res = _point_add(res, addend)
        addend = _point_add(addend, addend)
        s >>= 1
    return res


def _point_encode(pt: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = pt
    zi = pow(z, -1, _P)
    x = (x * zi) % _P
    y = (y * zi) % _P
    return (y | ((x & 1) << 255)).to_bytes(32, "little")


def _point_decode(b: bytes) -> Tuple[int, int, int, int]:
    if len(b) != 32:
        raise ValueError("encoded point must be 32 bytes")
    v = int.from_bytes(b, "little")
    y = v & ((1 << 255) - 1)
    sign = (v >> 255) & 1
    x = _recover_x(y, sign)
    return (x, y, 1, (x * y) % _P)


def _clamp_scalar(h_lo: bytes) -> int:
    a = bytearray(h_lo)
    a[0] &= 248
    a[31] &= 127
    a[31] |= 64
    return int.from_bytes(a, "little")


_DOM2_ED25519PH = b"SigEd25519 no Ed25519 collisions\x01\x00"


def ed25519_pubkey_from_seed(seed: bytes) -> bytes:
    if len(seed) != 32:
        raise ValueError("Ed25519 seed must be 32 bytes")
    h = hashlib.sha512(seed).digest()
    a = _clamp_scalar(h[:32])
    return _point_encode(_point_mul(a, _G))


def ed25519ph_sign(seed: bytes, message: bytes) -> bytes:
    h = hashlib.sha512(seed).digest()
    a = _clamp_scalar(h[:32])
    prefix = h[32:]
    pk = _point_encode(_point_mul(a, _G))

    ph = hashlib.sha512(message).digest()
    r = int.from_bytes(hashlib.sha512(_DOM2_ED25519PH + prefix + ph).digest(), "little") % _L
    r_bytes = _point_encode(_point_mul(r, _G))
    k = int.from_bytes(hashlib.sha512(_DOM2_ED25519PH + r_bytes + pk + ph).digest(), "little") % _L
    s = (r + k * a) % _L
    return r_bytes + s.to_bytes(32, "little")


def ed25519ph_verify(pk: bytes, message: bytes, sig: bytes) -> bool:
    if len(pk) != 32 or len(sig) != 64:
        return False
    r_bytes, s_bytes = sig[:32], sig[32:]
    s = int.from_bytes(s_bytes, "little")
    if s >= _L:
        return False
    try:
        a_pt = _point_decode(pk)
        r_pt = _point_decode(r_bytes)
    except ValueError:
        return False
    ph = hashlib.sha512(message).digest()
    k = int.from_bytes(hashlib.sha512(_DOM2_ED25519PH + r_bytes + pk + ph).digest(), "little") % _L
    lhs = _point_mul(s, _G)
    rhs = _point_add(r_pt, _point_mul(k, a_pt))
    return _point_encode(lhs) == _point_encode(rhs)


def extract_dev_seed() -> bytes:
    der = base64.b64decode(DEV_KEY_PKCS8_B64)
    seed = der[16:]
    if len(seed) != 32:
        raise RuntimeError("Unexpected PKCS#8 dev key length")
    derived_pub = ed25519_pubkey_from_seed(seed)
    if derived_pub != DEV_PUB:
        raise RuntimeError(f"Dev pubkey mismatch: {derived_pub.hex()} != {DEV_PUB.hex()}")
    return seed


# ---------------------------------------------------------------------------
# Pure-Python ELF32 Little-Endian RISC-V Loader & Anti-Brick Auditor
# ---------------------------------------------------------------------------
PT_LOAD = 1
PF_X = 0x1
EM_RISCV = 243
SHT_PROGBITS = 1
SHT_NOBITS = 8
SHF_ALLOC = 0x2
SHF_EXECINSTR = 0x4

# BIO-BDMA write-only SFR offsets (BLEP-003: unwired APB readback in bio_bdma.sv; APB decodes [7:2]).
BIO_WO_OFFSETS = frozenset({0x84, 0x88, 0xA0, 0xA4, 0xE0, 0xE4, 0xE8, 0xEC, 0xF0, 0xF4, 0xF8, 0xFC})
BIO_SFR_CONFIG_OFFSET = 0x08


class ElfSegment(NamedTuple):
    p_paddr: int
    p_vaddr: int
    p_offset: int
    p_filesz: int
    p_memsz: int
    p_flags: int
    data: bytes


class ElfSection(NamedTuple):
    name: str
    sh_type: int
    sh_flags: int
    sh_addr: int
    sh_offset: int
    sh_size: int
    data: bytes


def parse_elf32(path: Path) -> Tuple[int, List[ElfSegment], List[ElfSection]]:
    """Return (e_entry, load_segs, sections) with strict ELF table/bounds validation.

    - load_segs: all PT_LOAD segments (including NOBITS segments with p_filesz == 0)
    - sections:  all SHT_PROGBITS sections (empty if ELF is stripped of section headers)
    """
    raw = path.read_bytes()
    file_len = len(raw)
    if file_len < 52 or raw[:4] != b"\x7fELF":
        raise ValueError(f"{path}: not an ELF file")
    ei_class, ei_data = raw[4], raw[5]
    if ei_class != 1 or ei_data != 1:
        raise ValueError(f"{path}: expected 32-bit little-endian ELF (got class={ei_class}, data={ei_data})")
    (
        _e_type,
        e_machine,
        _e_ver,
        e_entry,
        e_phoff,
        e_shoff,
        _e_flags,
        _e_ehsize,
        e_phentsize,
        e_phnum,
        e_shentsize,
        e_shnum,
        e_shstrndx,
    ) = struct.unpack_from("<HHIIIIIHHHHHH", raw, 16)
    if e_machine != EM_RISCV:
        raise ValueError(f"{path}: expected EM_RISCV (243), got {e_machine}")

    if e_phnum > 0:
        if e_phentsize < 32:
            raise ValueError(f"{path}: invalid e_phentsize {e_phentsize} (expected >= 32)")
        ph_end = e_phoff + e_phnum * e_phentsize
        if e_phoff > file_len or ph_end > file_len:
            raise ValueError(
                f"{path}: program header table [0x{e_phoff:x}..0x{ph_end:x}) truncated (file size {file_len})"
            )

    segs: List[ElfSegment] = []
    has_non_empty_load = False
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_flags, _p_align = struct.unpack_from(
            "<IIIIIIII", raw, off
        )
        if p_type == PT_LOAD:
            if p_memsz < p_filesz:
                raise ValueError(
                    f"{path}: PT_LOAD[{i}] has p_memsz (0x{p_memsz:x}) < p_filesz (0x{p_filesz:x})"
                )
            if p_filesz > 0:
                if p_offset + p_filesz > file_len:
                    raise ValueError(
                        f"{path}: PT_LOAD[{i}] data [0x{p_offset:x}..0x{p_offset + p_filesz:x}) "
                        f"truncated (file size {file_len})"
                    )
                has_non_empty_load = True
                data = raw[p_offset : p_offset + p_filesz]
            else:
                if p_offset > file_len:
                    raise ValueError(
                        f"{path}: PT_LOAD[{i}] p_offset 0x{p_offset:x} exceeds file size {file_len}"
                    )
                data = b""
            segs.append(ElfSegment(p_paddr, p_vaddr, p_offset, p_filesz, p_memsz, p_flags, data))
    if not has_non_empty_load:
        raise ValueError(f"{path}: no non-empty PT_LOAD segments found")

    # Parse section headers for accurate instruction-vs-data safety auditing & coverage checks.
    sections: List[ElfSection] = []
    if e_shoff != 0 or e_shnum != 0:
        if e_shoff == 0 or e_shnum == 0:
            raise ValueError(
                f"{path}: inconsistent ELF section header table (e_shoff=0x{e_shoff:x}, e_shnum={e_shnum})"
            )
        if e_shentsize < 40:
            raise ValueError(f"{path}: invalid e_shentsize {e_shentsize} (expected >= 40)")
        sh_end = e_shoff + e_shnum * e_shentsize
        if e_shoff > file_len or sh_end > file_len:
            raise ValueError(
                f"{path}: section header table [0x{e_shoff:x}..0x{sh_end:x}) truncated (file size {file_len})"
            )
        if e_shstrndx >= e_shnum:
            raise ValueError(f"{path}: e_shstrndx ({e_shstrndx}) out of range (e_shnum={e_shnum})")

        shstr_off = e_shoff + e_shstrndx * e_shentsize
        _, _, _, _, str_file_off, str_size, _, _, _, _ = struct.unpack_from("<IIIIIIIIII", raw, shstr_off)
        if str_file_off + str_size > file_len:
            raise ValueError(
                f"{path}: .shstrtab [0x{str_file_off:x}..0x{str_file_off + str_size:x}) "
                f"truncated (file size {file_len})"
            )
        shstrtab = raw[str_file_off : str_file_off + str_size]

        for i in range(e_shnum):
            off = e_shoff + i * e_shentsize
            sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, _, _, _, _ = struct.unpack_from(
                "<IIIIIIIIII", raw, off
            )
            if sh_name >= len(shstrtab) and sh_type != 0:
                raise ValueError(f"{path}: section[{i}] sh_name {sh_name} exceeds .shstrtab size {len(shstrtab)}")
            if sh_type != SHT_NOBITS and sh_size > 0 and sh_offset + sh_size > file_len:
                raise ValueError(
                    f"{path}: section[{i}] data [0x{sh_offset:x}..0x{sh_offset + sh_size:x}) "
                    f"truncated (file size {file_len})"
                )
            if sh_type == SHT_PROGBITS and sh_size > 0:
                end_nul = shstrtab.find(b"\x00", sh_name)
                name = shstrtab[sh_name : end_nul if end_nul != -1 else len(shstrtab)].decode(
                    "ascii", errors="replace"
                )
                sections.append(
                    ElfSection(name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, raw[sh_offset : sh_offset + sh_size])
                )

    return e_entry, segs, sections


def flatten_segments(segs: List[ElfSegment], expected_base: int, max_end: int) -> bytes:
    """Flatten sorted non-empty PT_LOAD segments by physical address (LMA), enforcing hard bounds."""
    packed = sorted((s for s in segs if s.p_filesz > 0), key=lambda s: s.p_paddr)
    if not packed:
        raise ValueError("No non-empty PT_LOAD segments to flatten")
    first_addr = packed[0].p_paddr
    if first_addr != expected_base:
        raise ValueError(
            f"First PT_LOAD physical address is 0x{first_addr:08x}, expected 0x{expected_base:08x}"
        )
    out = bytearray()
    for seg in packed:
        paddr = seg.p_paddr
        data = seg.data
        end = paddr + len(data)
        if paddr < expected_base or end > max_end:
            raise ValueError(
                f"ANTI-BRICK VIOLATION: PT_LOAD [0x{paddr:08x}..0x{end:08x}) outside allowed "
                f"[0x{expected_base:08x}..0x{max_end:08x})"
            )
        rel = paddr - expected_base
        if rel < len(out):
            raise ValueError(f"Overlapping PT_LOAD segment at 0x{paddr:08x}")
        if rel > len(out):
            out.extend(b"\x00" * (rel - len(out)))
        out.extend(data)
    return bytes(out)


def _sext(val: int, bits: int) -> int:
    sign = 1 << (bits - 1)
    return (val & (sign - 1)) - (val & sign)


def _decode_rvc_offset_lw_sw(hw: int) -> int:
    """Decode uimm[5:3|2|6] for 16-bit C.LW / C.SW."""
    return (((hw >> 5) & 1) << 6) | (((hw >> 10) & 7) << 3) | (((hw >> 6) & 1) << 2)


def _decode_rvc_offset_lwsp(hw: int) -> int:
    """Decode uimm[5|4:2|7:6] for 16-bit C.LWSP."""
    return (((hw >> 2) & 3) << 6) | (((hw >> 12) & 1) << 5) | (((hw >> 4) & 7) << 2)


def _decode_rvc_offset_swsp(hw: int) -> int:
    """Decode uimm[5:2|7:6] for 16-bit C.SWSP."""
    return (((hw >> 7) & 3) << 6) | (((hw >> 9) & 0xF) << 2)


def _is_valid_ram_range(lo: int, hi: int) -> bool:
    """Check whether [lo, hi) lies completely inside SRAM, IFRAM0 (below UART gutter), or IFRAM1."""
    if hi < lo:
        return False
    return (
        (SRAM_BASE <= lo and hi <= SRAM_END)
        or (IFRAM0_BASE <= lo and hi <= IFRAM0_END)
        or (IFRAM1_BASE <= lo and hi <= IFRAM1_END)
    )


def _is_valid_rram_range(lo: int, hi: int, max_addr: int) -> bool:
    """Check whether [lo, hi) lies completely inside safe baremetal RRAM [CODE_BASE_RRAM, max_addr]."""
    cap = min(max_addr, RRAM_HARD_MAX_ADDR)
    return hi >= lo and CODE_BASE_RRAM <= lo and hi <= cap


def _subtract_intervals(base_lo: int, base_hi: int, covered: List[Tuple[int, int]]) -> List[Tuple[int, int]]:
    """Return sub-intervals of [base_lo, base_hi) not covered by any interval in `covered`."""
    clipped = sorted((max(base_lo, lo), min(base_hi, hi)) for lo, hi in covered if hi > base_lo and lo < base_hi)
    uncovered: List[Tuple[int, int]] = []
    cur = base_lo
    for lo, hi in clipped:
        if lo > cur:
            uncovered.append((cur, lo))
        if hi > cur:
            cur = hi
    if cur < base_hi:
        uncovered.append((cur, base_hi))
    return uncovered


_U32_MASK = 0xFFFFFFFF
_MAX_CONST_SET = 8
_MAX_HAZARD_SET = 8

# RV32I callee-saved / global pointer registers preserved across standard function calls
# (x2=sp, x3=gp, x4=tp, x8=s0/fp, x9=s1, x18..x27=s2..s11).
_CALLEE_SAVED_REGS = frozenset({2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27})

# Sticky per-region overflow bitmask flags (W37-S2-MED-01): set when `hazard_consts` exceeds
# `_MAX_HAZARD_SET` so loads/stores/AMOs fail closed instead of silently dropping reaching hazards.
_HOF_RRC_ANY = 1 << 0
_HOF_RRC_AR = 1 << 1
_HOF_EVC = 1 << 2
_HOF_OWC = 1 << 3
_HOF_BOOT = 1 << 4
_HOF_BIO_WO = 1 << 5
_HOF_BIO_CFG = 1 << 6
_HOF_ALL = (
    _HOF_RRC_ANY | _HOF_RRC_AR | _HOF_EVC | _HOF_OWC | _HOF_BOOT | _HOF_BIO_WO | _HOF_BIO_CFG
)


# Audited hazard intervals `(hof_flags, lo, hi)` with exact +/- 0x800 12-bit signed immediate reach.
_HAZARD_INTERVALS: Tuple[Tuple[int, int, int], ...] = (
    (_HOF_RRC_ANY | _HOF_RRC_AR, 0x3FFFF800, 0x40010800),  # RRC (+/- 0x800)
    (_HOF_EVC, 0x40043800, 0x40045800),                    # EVC (+/- 0x800)
    (_HOF_BIO_WO | _HOF_BIO_CFG, 0x50123800, 0x50125800),  # BIO-BDMA (+/- 0x800; excludes BIO_IMEM0 @ 0x5012_5800+)
    (_HOF_BOOT, 0x5FFFF800, 0x60060800),                   # RRAM boot0/boot1 (+/- 0x800)
    (_HOF_OWC, 0x603D9800, 0x60400C00),                    # RRAM OWC/ACL/Slots/IFR (+/- 0x800)
)

# Per-region shift provenance bitmasks (`NEON27-MKUF2-01`):
# Each region `idx` in `range(len(_HAZARD_INTERVALS))` occupies a 32-bit lane
# `[idx * 32 .. idx * 32 + 31]` where bit `idx * 32 + s` (`1 <= s <= 31`) records
# that this register may hold a hazard address from `_HAZARD_INTERVALS[idx]` shifted
# left by `s` (`lshift_hof_bits`) or right by `s` (`rshift_hof_bits`).
# Strictly finite-height (`5 * 32 = 160` bits each) and monotonically OR-ed in `_join_val`.
_SHIFT_LANE_BITS = 32
_SHIFT_LANE_MASK = (1 << _SHIFT_LANE_BITS) - 1


def _shift_bit(region_idx: int, shamt: int) -> int:
    return 1 << (region_idx * _SHIFT_LANE_BITS + shamt)


def _hazard_region_flags(val: int) -> int:
    """Return sticky overflow region bitmask for an address within +/- 0x800 (exact 12-bit signed immediate reach) of an audited region."""
    flags = 0
    for region_flags, lo, hi in _HAZARD_INTERVALS:
        if lo <= val < hi:
            flags |= region_flags
    return flags


def _slli_interval_hits_target(src_lo: int, src_hi: int, sh: int, dst_lo: int, dst_hi: int) -> bool:
    """Return True iff there exists `x in [src_lo, src_hi)` with `((x << sh) & 0xFFFFFFFF) in [dst_lo, dst_hi)`."""
    if src_lo >= src_hi or dst_lo >= dst_hi:
        return False
    if sh == 0:
        return max(src_lo, dst_lo) < min(src_hi, dst_hi)
    if sh >= 32:
        return dst_lo <= 0 < dst_hi
    step = 1 << sh
    r_lo = (dst_lo + step - 1) >> sh
    r_hi = (dst_hi + step - 1) >> sh
    if r_lo >= r_hi:
        return False
    period = 1 << (32 - sh)
    if src_hi - src_lo >= period:
        return True
    mask = period - 1
    s0 = src_lo & mask
    s1 = (src_hi - 1) & mask
    if s0 <= s1:
        return max(s0, r_lo) < min(s1 + 1, r_hi)
    return r_hi > s0 or r_lo <= s1


def slli_overflow_flags(hof: int, sh: int) -> int:
    """Exact modular interval image of `hof` under `(x << sh) mod 2^32` over `_HAZARD_INTERVALS` (NEON23-MKUF2-01)."""
    sh &= 0x1F
    if hof == 0 or sh == 0:
        return hof
    out = 0
    for src_flag, src_lo, src_hi in _HAZARD_INTERVALS:
        if (hof & src_flag) == 0:
            continue
        for dst_flag, dst_lo, dst_hi in _HAZARD_INTERVALS:
            if _slli_interval_hits_target(src_lo, src_hi, sh, dst_lo, dst_hi):
                out |= dst_flag
    return out


def _slli_transform_shift_state(
    hof: int,
    lshift_bits: int,
    rshift_bits: int,
    extra_src_hof: int,
    sh: int,
) -> Tuple[int, int, int]:
    """Compute `(new_hof, new_lshift_bits, new_rshift_bits)` for `SLLI sh` (`NEON27-MKUF2-01`)."""
    sh &= 0x1F
    if sh == 0:
        return hof, lshift_bits, rshift_bits

    combined_base = hof | extra_src_hof
    new_hof = slli_overflow_flags(combined_base, sh)
    new_lshift = 0
    new_rshift = 0

    for idx, (src_flag, src_lo, src_hi) in enumerate(_HAZARD_INTERVALS):
        lane_shift = idx * _SHIFT_LANE_BITS
        # 1. Direct unshifted hazard region shifted left by `sh`
        if combined_base & src_flag:
            new_lshift |= _shift_bit(idx, sh)

        # 2. Previously left-shifted `(idx, l_prev)` shifted left again by `sh` -> `l_prev + sh`
        #    (catches split `slli 8; slli 8` from EVC/BIO/RRC into audited hazard regions)
        l_lane = (lshift_bits >> lane_shift) & _SHIFT_LANE_MASK
        while l_lane:
            lsb = l_lane & -l_lane
            l_prev = lsb.bit_length() - 1
            l_lane ^= lsb
            tot = l_prev + sh
            if 1 <= tot < 32:
                new_lshift |= _shift_bit(idx, tot)
                for dst_flag, dst_lo, dst_hi in _HAZARD_INTERVALS:
                    if _slli_interval_hits_target(src_lo, src_hi, tot, dst_lo, dst_hi):
                        new_hof |= dst_flag

        # 3. Previously right-shifted `(idx, r_prev)` shifted left by `sh`
        #    (catches `srli 12; slli 12`, `srli 1; slli 1`, and split `srli 12; slli 6; slli 6`)
        r_lane = (rshift_bits >> lane_shift) & _SHIFT_LANE_MASK
        while r_lane:
            lsb = r_lane & -r_lane
            r_prev = lsb.bit_length() - 1
            r_lane ^= lsb
            if 1 <= r_prev < 32:
                r_lo = src_lo >> r_prev
                r_hi = ((src_hi - 1) >> r_prev) + 1
                for dst_flag, dst_lo, dst_hi in _HAZARD_INTERVALS:
                    if _slli_interval_hits_target(r_lo, r_hi, sh, dst_lo, dst_hi):
                        new_hof |= dst_flag
                if sh < r_prev:
                    new_rshift |= _shift_bit(idx, r_prev - sh)
                elif sh > r_prev:
                    new_lshift |= _shift_bit(idx, sh - r_prev)

    return new_hof, new_lshift, new_rshift


def _shr_transform_shift_state(
    hof: int,
    lshift_bits: int,
    rshift_bits: int,
    extra_src_hof: int,
    sh: int,
    is_arith: bool,
) -> Tuple[int, int, int]:
    """Compute `(new_hof, new_lshift_bits, new_rshift_bits)` for `SRLI`/`SRAI sh` (`NEON27-MKUF2-01` / `Helium #105 HIGH-1`).

    Preserves incoming sticky `hof` (`new_hof = hof`) so overflowed/unbounded bases (e.g.
    `0x4000_0000 + UNKNOWN` or an unbounded increment loop reaching `0x8000_0000`) cannot evade
    auditing via `SRLI 1 -> 0x4000_0000`, while keeping direct right-shifts of unshifted
    `hazard_consts` (`hof == 0`, `extra_src_hof != 0`) recorded only in `rshift_hof_bits` and
    restoring `hof` when `slli l; srli/srai r` lands back in an audited hazard region.
    """
    sh &= 0x1F
    if sh == 0:
        return hof, lshift_bits, rshift_bits

    combined_base = hof | extra_src_hof
    new_hof = hof
    new_lshift = 0
    new_rshift = 0
    upper_limit = 0x80000000 if is_arith else (1 << 32)

    for idx, (src_flag, src_lo, src_hi) in enumerate(_HAZARD_INTERVALS):
        lane_shift = idx * _SHIFT_LANE_BITS
        # 1. Direct unshifted hazard region right-shifted by `sh`: `hof` stays 0, record `(idx, sh)`
        if combined_base & src_flag:
            new_rshift |= _shift_bit(idx, sh)

        # 2. Previously right-shifted `(idx, r_prev)` right-shifted again by `sh` -> `r_prev + sh`
        r_lane = (rshift_bits >> lane_shift) & _SHIFT_LANE_MASK
        while r_lane:
            lsb = r_lane & -r_lane
            r_prev = lsb.bit_length() - 1
            r_lane ^= lsb
            tot = r_prev + sh
            if 1 <= tot < 32:
                new_rshift |= _shift_bit(idx, tot)

        # 3. Previously left-shifted `(idx, l_prev)` right-shifted by `sh`
        l_lane = (lshift_bits >> lane_shift) & _SHIFT_LANE_MASK
        while l_lane:
            lsb = l_lane & -l_lane
            l_prev = lsb.bit_length() - 1
            l_lane ^= lsb
            if 1 <= l_prev < 32:
                for dst_flag, dst_lo, dst_hi in _HAZARD_INTERVALS:
                    t_lo = dst_lo << sh
                    t_hi = min(dst_hi << sh, upper_limit)
                    if t_lo < t_hi and _slli_interval_hits_target(src_lo, src_hi, l_prev, t_lo, t_hi):
                        new_hof |= dst_flag
                if l_prev > sh:
                    new_lshift |= _shift_bit(idx, l_prev - sh)
                elif l_prev < sh:
                    new_rshift |= _shift_bit(idx, sh - l_prev)

    return new_hof, new_lshift, new_rshift


def _is_hazard_addr(val: int) -> bool:
    """Return True if `val` lies within +/- 0x800 of an audited hardware / anti-brick MMIO or RRAM region."""
    return _hazard_region_flags(val) != 0


class _RegVal(NamedTuple):
    """Abstract register state combining bounded constant sets, preserved hazard addresses, and known-bits.

    Invariants:
      - `consts` is empty whenever `consts_overflow` is True; otherwise `len(consts) <= _MAX_CONST_SET`.
      - `hazard_consts` retains up to `_MAX_HAZARD_SET` reaching `(u32_val, orig_idx)` pairs matching
        `_is_hazard_addr` even when `consts_overflow` is True; any overflow beyond `_MAX_HAZARD_SET`
        latches sticky per-region flags in `hazard_overflow` so subsequent memory ops fail closed.
      - `lshift_hof_bits` / `rshift_hof_bits` track finite-height per-region shift provenance
        (`NEON27-MKUF2-01`) so split shifts (`slli 8; slli 8`), shift round-trips (`srli 12; slli 12`,
        `slli 1; add x0; srli 1`), and shift compositions restore `hazard_overflow` cleanly with
        zero false positives on direct `SRLI`/`SRAI`.
      - `known_ones & known_zeros == 0` (must-be-1 / must-be-0 bitmasks across all reaching paths).
      - `may_set_ones & known_zeros == 0` and `(known_ones & ~may_set_ones) == 0` (bits explicitly set to 1
        along at least one reaching path, cleared only when guaranteed 0 by `known_zeros`).
    """

    consts: Tuple[Tuple[int, int], ...]
    hazard_consts: Tuple[Tuple[int, int], ...]
    consts_overflow: bool
    has_unknown: bool
    known_ones: int
    known_zeros: int
    may_set_ones: int
    hazard_overflow: int = 0
    lshift_hof_bits: int = 0
    rshift_hof_bits: int = 0


_REG_UNKNOWN = _RegVal((), (), True, True, 0, 0, 0, 0, 0, 0)
_REG_ZERO = _RegVal(((0, -1),), (), False, False, 0, _U32_MASK, 0, 0, 0, 0)


def _reg_const(val: int, orig: int = -1) -> _RegVal:
    v = val & _U32_MASK
    pair = ((v, orig),)
    haz = pair if _is_hazard_addr(v) else ()
    return _RegVal(pair, haz, False, False, v, (~v) & _U32_MASK, v, 0, 0, 0)


def _reg_from_pairs(
    pairs: Set[Tuple[int, int]],
    has_unknown: bool,
    known_ones: int,
    known_zeros: int,
    may_set_ones: int,
    force_overflow: bool = False,
    hazard_overflow: int = 0,
    lshift_hof_bits: int = 0,
    rshift_hof_bits: int = 0,
) -> _RegVal:
    uniq = tuple(sorted(pairs))
    haz_all = tuple(p for p in uniq if _is_hazard_addr(p[0]))
    hof = hazard_overflow
    if len(haz_all) > _MAX_HAZARD_SET:
        haz = haz_all[:_MAX_HAZARD_SET]
        for p in haz_all:
            hof |= _hazard_region_flags(p[0])
        has_unknown = True
    else:
        haz = haz_all

    if force_overflow or len(uniq) > _MAX_CONST_SET:
        consts: Tuple[Tuple[int, int], ...] = ()
        consts_overflow = True
        has_unknown = True
    else:
        consts = uniq
        consts_overflow = False

    ko = known_ones & _U32_MASK
    kz = known_zeros & _U32_MASK & (~ko & _U32_MASK)
    ms = (may_set_ones | ko) & _U32_MASK & (~kz & _U32_MASK)
    return _RegVal(consts, haz, consts_overflow, has_unknown, ko, kz, ms, hof, lshift_hof_bits, rshift_hof_bits)


def _reg_reaching_pairs(rv: _RegVal) -> Tuple[Tuple[int, int], ...]:
    """Return all tracked `(u32_val, orig_idx)` pairs for `rv`."""
    return rv.hazard_consts if rv.consts_overflow else rv.consts


def _join_val(old: _RegVal, new: _RegVal) -> _RegVal:
    """Monotonic lattice join `old ⊔ new` with guaranteed finite height."""
    if old == new:
        return old

    ko = old.known_ones & new.known_ones
    kz = old.known_zeros & new.known_zeros
    ms = (old.may_set_ones | new.may_set_ones) & (~kz & _U32_MASK)
    has_unk = old.has_unknown or new.has_unknown
    hof = old.hazard_overflow | new.hazard_overflow
    lsh = old.lshift_hof_bits | new.lshift_hof_bits
    rsh = old.rshift_hof_bits | new.rshift_hof_bits

    # Hazard constants grow monotonically up to _MAX_HAZARD_SET; overflow latches sticky region flags.
    if len(old.hazard_consts) >= _MAX_HAZARD_SET:
        haz = old.hazard_consts
        for p in new.hazard_consts:
            if p not in old.hazard_consts:
                has_unk = True
                hof |= _hazard_region_flags(p[0])
    else:
        haz_set = set(old.hazard_consts)
        if new.hazard_consts:
            for p in new.hazard_consts:
                if p not in haz_set:
                    if len(haz_set) < _MAX_HAZARD_SET:
                        haz_set.add(p)
                    else:
                        has_unk = True
                        hof |= _hazard_region_flags(p[0])
        haz = tuple(sorted(haz_set))

    if old.consts_overflow or new.consts_overflow:
        consts_overflow = True
        consts: Tuple[Tuple[int, int], ...] = ()
        has_unk = True
    else:
        merged = set(old.consts)
        merged.update(new.consts)
        if len(merged) > _MAX_CONST_SET:
            consts_overflow = True
            consts = ()
            has_unk = True
        else:
            consts_overflow = False
            consts = tuple(sorted(merged))

    return _RegVal(consts, haz, consts_overflow, has_unk, ko, kz, ms, hof, lsh, rsh)


def _bits_add(a: _RegVal, b: _RegVal) -> Tuple[int, int, int]:
    """Exact known-bits carry propagation for 32-bit `a + b` with conservative `may_set_ones` preservation."""
    a_min, a_max = a.known_ones, (~a.known_zeros) & _U32_MASK
    b_min, b_max = b.known_ones, (~b.known_zeros) & _U32_MASK
    sum_min = (a_min + b_min) & _U32_MASK
    sum_max = (a_max + b_max) & _U32_MASK
    c_min = (sum_min ^ a_min ^ b_min) & _U32_MASK
    c_max = (sum_max ^ a_max ^ b_max) & _U32_MASK
    unk_a = (~(a.known_ones | a.known_zeros)) & _U32_MASK
    unk_b = (~(b.known_ones | b.known_zeros)) & _U32_MASK
    unk_c = (c_min ^ c_max) & _U32_MASK
    known_mask = (~(unk_a | unk_b | unk_c)) & _U32_MASK
    ko = sum_min & known_mask
    kz = (~sum_min) & known_mask
    # NEON23-MKUF2-02: Include carry-in `c_max` so carry propagation into higher bits
    # (e.g. `(UNKNOWN & 1) + 0x3F` carrying into bit 6) is always reflected in `may_set_ones`.
    ms = (a.may_set_ones | b.may_set_ones | ko | c_max) & (~kz & _U32_MASK)
    return ko, kz, ms


def _bits_or(a: _RegVal, b: _RegVal) -> Tuple[int, int, int]:
    return a.known_ones | b.known_ones, a.known_zeros & b.known_zeros, a.may_set_ones | b.may_set_ones


def _bits_and(a: _RegVal, b: _RegVal) -> Tuple[int, int, int]:
    ko = a.known_ones & b.known_ones
    kz = a.known_zeros | b.known_zeros
    ms = (
        (a.may_set_ones & (~b.known_zeros & _U32_MASK)) | (b.may_set_ones & (~a.known_zeros & _U32_MASK))
    ) & (~kz & _U32_MASK)
    return ko, kz, ms


def _bits_xor(a: _RegVal, b: _RegVal) -> Tuple[int, int, int]:
    ko = (a.known_ones & b.known_zeros) | (a.known_zeros & b.known_ones)
    kz = (a.known_ones & b.known_ones) | (a.known_zeros & b.known_zeros)
    flip_one = (a.known_ones & (~b.known_ones & _U32_MASK)) | (b.known_ones & (~a.known_ones & _U32_MASK))
    ms = (a.may_set_ones | b.may_set_ones | ko | flip_one) & (~kz & _U32_MASK)
    return ko, kz, ms


def _bits_shl(a: _RegVal, sh: int) -> Tuple[int, int, int]:
    sh &= 0x1F
    if sh == 0:
        return a.known_ones, a.known_zeros, a.may_set_ones
    ko = (a.known_ones << sh) & _U32_MASK
    kz = ((a.known_zeros << sh) | ((1 << sh) - 1)) & _U32_MASK
    ms = (a.may_set_ones << sh) & _U32_MASK
    return ko, kz, ms


def _bits_shr(a: _RegVal, sh: int) -> Tuple[int, int, int]:
    sh &= 0x1F
    if sh == 0:
        return a.known_ones, a.known_zeros, a.may_set_ones
    hi_mask = (_U32_MASK << (32 - sh)) & _U32_MASK
    ko = a.known_ones >> sh
    kz = (a.known_zeros >> sh) | hi_mask
    ms = a.may_set_ones >> sh
    return ko, kz, ms


def _bits_sar(a: _RegVal, sh: int) -> Tuple[int, int, int]:
    sh &= 0x1F
    if sh == 0:
        return a.known_ones, a.known_zeros, a.may_set_ones
    hi_mask = (_U32_MASK << (32 - sh)) & _U32_MASK
    ko = (a.known_ones >> sh) | (hi_mask if (a.known_ones >> 31) & 1 else 0)
    kz = (a.known_zeros >> sh) | (hi_mask if (a.known_zeros >> 31) & 1 else 0)
    ms = (a.may_set_ones >> sh) | (hi_mask if (a.may_set_ones >> 31) & 1 else 0)
    return ko, kz, ms


def _eval_unary_imm(
    a: _RegVal,
    imm_u32: int,
    op_fn: Callable[[int, int], int],
    bits_fn: Callable[[_RegVal, _RegVal], Tuple[int, int, int]],
    preserve_orig: bool = True,
) -> _RegVal:
    imm_u32 &= _U32_MASK
    if preserve_orig:
        if bits_fn is _bits_and and imm_u32 == 0:
            return _REG_ZERO
        if (bits_fn in (_bits_add, _bits_xor, _bits_or) and imm_u32 == 0) or (
            bits_fn is _bits_and and imm_u32 == _U32_MASK
        ):
            return a
    imm_rv = _reg_const(imm_u32)
    ko, kz, ms = bits_fn(a, imm_rv)
    pairs: Set[Tuple[int, int]] = set()
    hof = a.hazard_overflow if preserve_orig else 0
    for v, orig in _reg_reaching_pairs(a):
        nv = op_fn(v, imm_u32) & _U32_MASK
        pairs.add((nv, orig if preserve_orig else -1))
        ms |= nv
        # NEON23-MKUF2-01: When `consts_overflow` is True, `consts` is dropped and only
        # `_is_hazard_addr` values survive in `hazard_consts`. If a reaching `hazard_consts`
        # entry leaves `_is_hazard_addr`, latch its region flag in `hazard_overflow` so a
        # subsequent inverse op (e.g. `addi -0x800; addi +0x800` or `xori -1; xori -1`) cannot
        # silently erase the hazard.
        if preserve_orig and a.consts_overflow and not _is_hazard_addr(nv):
            hof |= _hazard_region_flags(v)
    if not a.has_unknown and pairs:
        exact_ko = _U32_MASK
        exact_kz = _U32_MASK
        for nv, _ in pairs:
            exact_ko &= nv
            exact_kz &= (~nv) & _U32_MASK
        ko |= exact_ko
        kz |= exact_kz
    lsh = a.lshift_hof_bits if preserve_orig else 0
    rsh = a.rshift_hof_bits if preserve_orig else 0
    # Helium #105 HIGH-3: Non-identity ADDI/XORI/ORI/ANDI on shifted hazard registers invalidates
    # pure shift provenance and can cross-map regions -> latch `_HOF_ALL` and clear stale shift bits.
    if preserve_orig and (lsh | rsh) != 0:
        hof |= _HOF_ALL
        lsh = 0
        rsh = 0
    elif preserve_orig and hof != 0 and bits_fn in (_bits_xor, _bits_or, _bits_and):
        hof |= _HOF_ALL
    return _reg_from_pairs(
        pairs,
        a.has_unknown,
        ko,
        kz,
        ms,
        force_overflow=a.consts_overflow,
        hazard_overflow=hof,
        lshift_hof_bits=lsh,
        rshift_hof_bits=rsh,
    )


def _regions_from_shift_bits(shift_bits: int) -> int:
    """Return the union of `_HAZARD_INTERVALS` region flags present in `shift_bits`."""
    if shift_bits == 0:
        return 0
    out = 0
    for idx, (region_flag, _lo, _hi) in enumerate(_HAZARD_INTERVALS):
        if (shift_bits >> (idx * _SHIFT_LANE_BITS)) & _SHIFT_LANE_MASK:
            out |= region_flag
    return out


def _eval_shift_imm(
    a: _RegVal,
    sh: int,
    op_fn: Callable[[int, int], int],
    bits_fn: Callable[[_RegVal, int], Tuple[int, int, int]],
) -> _RegVal:
    sh &= 0x1F
    if sh == 0:
        return a
    # NEON23-MKUF2-02: Sound over-approximation for UNKNOWN operands in shifts — any bit not
    # proven known-zero in an UNKNOWN operand may be 1 and shift into bits [7:6] (`slli UNKNOWN, 6`).
    a_ms = (a.may_set_ones | ((~a.known_zeros) & _U32_MASK)) if a.has_unknown else a.may_set_ones
    ko, kz, ms = bits_fn(a._replace(may_set_ones=a_ms), sh)
    pairs: Set[Tuple[int, int]] = set()
    extra_src_hof = 0
    for v, orig in _reg_reaching_pairs(a):
        nv = op_fn(v, sh) & _U32_MASK
        pairs.add((nv, orig))
        ms |= nv
        if a.consts_overflow and not _is_hazard_addr(nv):
            extra_src_hof |= _hazard_region_flags(v)
    if not a.has_unknown and pairs:
        exact_ko = _U32_MASK
        exact_kz = _U32_MASK
        for nv, _ in pairs:
            exact_ko &= nv
            exact_kz &= (~nv) & _U32_MASK
        ko |= exact_ko
        kz |= exact_kz
    # NEON27-MKUF2-01: Finite-height per-region shift bitmasks (`lshift_hof_bits` & `rshift_hof_bits`):
    # - `SLLI`: checks modular interval image for `hof`, every `(region, l_prev)` at `l_prev + sh`
    #   (catching split `slli 8; slli 8`), and every `(region, r_prev)` (catching `srli 12; slli 12`
    #   and `srli 1; slli 1`).
    # - `SRLI`/`SRAI`: keeps `hof = 0` for direct right-shifts (0 false positives on real ELF) while
    #   recording `(region, sh)` in `rshift_hof_bits` and restoring `hof` on `slli l; srli/srai r`.
    if bits_fn is _bits_shl:
        hof, lsh, rsh = _slli_transform_shift_state(
            a.hazard_overflow, a.lshift_hof_bits, a.rshift_hof_bits, extra_src_hof, sh
        )
    elif bits_fn is _bits_shr:
        hof, lsh, rsh = _shr_transform_shift_state(
            a.hazard_overflow, a.lshift_hof_bits, a.rshift_hof_bits, extra_src_hof, sh, is_arith=False
        )
    elif bits_fn is _bits_sar:
        hof, lsh, rsh = _shr_transform_shift_state(
            a.hazard_overflow, a.lshift_hof_bits, a.rshift_hof_bits, extra_src_hof, sh, is_arith=True
        )
    else:
        hof, lsh, rsh = 0, 0, 0
    return _reg_from_pairs(
        pairs,
        a.has_unknown,
        ko,
        kz,
        ms,
        force_overflow=a.consts_overflow,
        hazard_overflow=hof,
        lshift_hof_bits=lsh,
        rshift_hof_bits=rsh,
    )


def _rv32m_div(a: int, b: int) -> int:
    """RV32M signed 32-bit division truncating toward zero (div-by-0 -> -1, INT_MIN/-1 -> INT_MIN)."""
    sa = _sext(a, 32)
    sb = _sext(b, 32)
    if sb == 0:
        return _U32_MASK
    if sa == -0x80000000 and sb == -1:
        return 0x80000000
    q = abs(sa) // abs(sb)
    if (sa < 0) ^ (sb < 0):
        q = -q
    return q & _U32_MASK


def _rv32m_divu(a: int, b: int) -> int:
    """RV32M unsigned 32-bit division (div-by-0 -> 0xFFFFFFFF)."""
    ua = a & _U32_MASK
    ub = b & _U32_MASK
    if ub == 0:
        return _U32_MASK
    return ua // ub


def _rv32m_rem(a: int, b: int) -> int:
    """RV32M signed 32-bit remainder with dividend sign (div-by-0 -> dividend, INT_MIN%-1 -> 0)."""
    sa = _sext(a, 32)
    sb = _sext(b, 32)
    if sb == 0:
        return a & _U32_MASK
    if sa == -0x80000000 and sb == -1:
        return 0
    q = abs(sa) // abs(sb)
    if (sa < 0) ^ (sb < 0):
        q = -q
    return (sa - q * sb) & _U32_MASK


def _rv32m_remu(a: int, b: int) -> int:
    """RV32M unsigned 32-bit remainder (div-by-0 -> dividend)."""
    ua = a & _U32_MASK
    ub = b & _U32_MASK
    if ub == 0:
        return ua
    return ua % ub


def _eval_binary(
    a: _RegVal,
    b: _RegVal,
    op_fn: Callable[[int, int], int],
    bits_fn: Optional[Callable[[_RegVal, _RegVal], Tuple[int, int, int]]],
    preserve_orig: bool = True,
) -> _RegVal:
    # Helium #63 MKUF2-02: Sound over-approximation for UNKNOWN operands in binary ops —
    # any bit not proven known-zero in an UNKNOWN operand may be 1 (`~known_zeros`, 0xFFFFFFFF
    # for `_REG_UNKNOWN`), so `or`/`add`/`and`/`xor`/etc. never silently drop `may_set_ones`.
    a_ms = (a.may_set_ones | ((~a.known_zeros) & _U32_MASK)) if a.has_unknown else a.may_set_ones
    b_ms = (b.may_set_ones | ((~b.known_zeros) & _U32_MASK)) if b.has_unknown else b.may_set_ones
    a_eff = a._replace(may_set_ones=a_ms)
    b_eff = b._replace(may_set_ones=b_ms)
    if bits_fn is not None:
        ko, kz, ms = bits_fn(a_eff, b_eff)
    else:
        # Conservatively preserve `may_set_ones` across SUB/MUL/DIV/REM/non-const shifts (W37-S2-HIGH-01),
        # and fail closed (`_U32_MASK`) whenever either operand has unknown bits (NEON23-MKUF2-02)
        # because borrows/carries (e.g. `0 - (UNKNOWN & 1)`) can set arbitrary high bits.
        ko, kz = 0, 0
        ms = _U32_MASK if (a.has_unknown or b.has_unknown) else ((a_ms | b_ms) & _U32_MASK)
    has_unk = a.has_unknown or b.has_unknown
    overflow = a.consts_overflow or b.consts_overflow
    hof = (a.hazard_overflow | b.hazard_overflow) if preserve_orig else 0
    lsh = (a.lshift_hof_bits | b.lshift_hof_bits) if preserve_orig else 0
    rsh = (a.rshift_hof_bits | b.rshift_hof_bits) if preserve_orig else 0
    # Helium #63 MKUF2-01: Preserve hazard region overflow flags whenever a hazard address is
    # combined with an UNKNOWN operand or a non-hazard overflowed operand (empty reaching pairs
    # on the other side must NEVER silently drop a reaching hazard base!).
    if preserve_orig:
        if b.has_unknown or b.consts_overflow:
            for hv, _ in a.hazard_consts:
                hof |= _hazard_region_flags(hv)
        if a.has_unknown or a.consts_overflow:
            for hv, _ in b.hazard_consts:
                hof |= _hazard_region_flags(hv)
    a_pairs = _reg_reaching_pairs(a)
    b_pairs = _reg_reaching_pairs(b)
    pairs: Set[Tuple[int, int]] = set()
    if a_pairs and b_pairs:
        overflow_pairs = False
        scanned = 0
        for v1, o1 in a_pairs:
            for v2, o2 in b_pairs:
                if scanned >= 64:
                    overflow = True
                    has_unk = True
                    if preserve_orig:
                        for hv, _ in a.hazard_consts:
                            hof |= _hazard_region_flags(hv)
                        for hv, _ in b.hazard_consts:
                            hof |= _hazard_region_flags(hv)
                    break
                scanned += 1
                nv = op_fn(v1, v2) & _U32_MASK
                orig = (o1 if o1 != -1 else o2) if preserve_orig else -1
                if not overflow_pairs:
                    pairs.add((nv, orig))
                    ms |= nv
                    if len(pairs) > _MAX_CONST_SET * 2:
                        overflow_pairs = True
                        overflow = True
                        has_unk = True
                        if preserve_orig:
                            hof |= _hazard_region_flags(nv)
                            for hv, _ in a.hazard_consts:
                                hof |= _hazard_region_flags(hv)
                            for hv, _ in b.hazard_consts:
                                hof |= _hazard_region_flags(hv)
                        ms |= nv
                    elif preserve_orig and overflow and not _is_hazard_addr(nv):
                        # NEON27-MKUF2-01: When `overflow` is True, non-hazard `nv` is dropped
                        # by `_reg_from_pairs`; latch input hazard region flags so inverse binary
                        # ops (e.g. `sub a0, a0, c; add a0, a0, c`) cannot erase a reaching hazard.
                        hof |= _hazard_region_flags(v1) | _hazard_region_flags(v2)
                else:
                    if preserve_orig:
                        hof |= _hazard_region_flags(nv)
                        if not _is_hazard_addr(nv):
                            hof |= _hazard_region_flags(v1) | _hazard_region_flags(v2)
                    ms |= nv
            if scanned >= 64:
                break
    if not has_unk and pairs:
        exact_ko = _U32_MASK
        exact_kz = _U32_MASK
        for nv, _ in pairs:
            exact_ko &= nv
            exact_kz &= (~nv) & _U32_MASK
        ko |= exact_ko
        kz |= exact_kz
    return _reg_from_pairs(
        pairs,
        has_unk,
        ko,
        kz,
        ms,
        force_overflow=overflow,
        hazard_overflow=hof,
        lshift_hof_bits=lsh,
        rshift_hof_bits=rsh,
    )


def _eval_shift_reg(
    s1: _RegVal,
    s2: _RegVal,
    op_fn: Callable[[int, int], int],
    bits_fn: Callable[[_RegVal, int], Tuple[int, int, int]],
) -> _RegVal:
    """Evaluate variable-amount register shifts `SLL`/`SRL`/`SRA` (`Helium #89 HIGH`).

    - When `s2` is a known finite constant set (`len >= 1`), joins `_eval_shift_imm` over every
      distinct shift amount `v & 0x1F` so non-singleton shift sets (e.g. `{12, 0}`) never drop
      `lshift_hof_bits`/`rshift_hof_bits` transformations.
    - When `s2` is unknown or overflowed, unions shift-state transforms over all feasible
      `sh in 0..32` consistent with `s2.known_ones`/`s2.known_zeros` on bits `[4:0]`.
    """
    if not s2.has_unknown and not s2.consts_overflow and s2.consts:
        shifts = sorted({v & 0x1F for v, _ in s2.consts})
        acc = _eval_shift_imm(s1, shifts[0], op_fn, bits_fn)
        for sh in shifts[1:]:
            acc = _join_val(acc, _eval_shift_imm(s1, sh, op_fn, bits_fn))
        return acc

    base = _eval_binary(s1, s2, lambda a, b: op_fn(a, b & 0x1F), None)
    if not (s1.hazard_overflow or s1.lshift_hof_bits or s1.rshift_hof_bits or s1.hazard_consts):
        return base

    extra_src_hof = 0
    for hv, _ in s1.hazard_consts:
        extra_src_hof |= _hazard_region_flags(hv)
    k1 = s2.known_ones & 0x1F
    k0 = s2.known_zeros & 0x1F
    u_hof = 0
    u_lsh = 0
    u_rsh = 0
    zero_feasible = (k1 == 0)
    for sh in range(32):
        if (sh & k1) != k1 or (sh & k0) != 0:
            continue
        if bits_fn is _bits_shl:
            h, l, r = _slli_transform_shift_state(
                s1.hazard_overflow, s1.lshift_hof_bits, s1.rshift_hof_bits, extra_src_hof, sh
            )
        else:
            h, l, r = _shr_transform_shift_state(
                s1.hazard_overflow,
                s1.lshift_hof_bits,
                s1.rshift_hof_bits,
                extra_src_hof,
                sh,
                is_arith=(bits_fn is _bits_sar),
            )
        u_hof |= h
        u_lsh |= l
        u_rsh |= r
    if zero_feasible:
        u_hof |= extra_src_hof
    pair_hof = 0
    for hv, _ in base.hazard_consts:
        pair_hof |= _hazard_region_flags(hv)
    return base._replace(
        hazard_overflow=u_hof | pair_hof,
        lshift_hof_bits=u_lsh,
        rshift_hof_bits=u_rsh,
    )


def _intervals_overlap_mod32(lo1: int, hi1: int, lo2: int, hi2: int) -> bool:
    """Check if modular half-open intervals `[lo1, hi1)` (length < 2^32) and `[lo2, hi2)` overlap mod 2^32."""
    lo1 &= _U32_MASK
    hi1 &= _U32_MASK
    lo2 &= _U32_MASK
    hi2 &= _U32_MASK
    parts1 = [(lo1, hi1)] if lo1 < hi1 else ([(lo1, 1 << 32), (0, hi1)] if hi1 > 0 else [(lo1, 1 << 32)])
    parts2 = [(lo2, hi2)] if lo2 < hi2 else ([(lo2, 1 << 32), (0, hi2)] if hi2 > 0 else [(lo2, 1 << 32)])
    for a0, a1 in parts1:
        for b0, b1 in parts2:
            if max(a0, b0) < min(a1, b1):
                return True
    return False


def _shifted_add_sub_const_hof(lsh: int, rsh: int, delta: int, negate_shifted: bool = False) -> int:
    """Exact mod-2^32 hazard check for `(shifted_hazard + delta)` or `(delta - shifted_hazard)`."""
    out = 0
    delta &= _U32_MASK
    for idx, (_src_flag, src_lo, src_hi) in enumerate(_HAZARD_INTERVALS):
        lane_shift = idx * _SHIFT_LANE_BITS
        r_lane = (rsh >> lane_shift) & _SHIFT_LANE_MASK
        while r_lane:
            lsb = r_lane & -r_lane
            r_prev = lsb.bit_length() - 1
            r_lane ^= lsb
            if 1 <= r_prev < 32:
                iv_lo = src_lo >> r_prev
                iv_hi = ((src_hi - 1) >> r_prev) + 1
                if negate_shifted:
                    res_lo = (delta - (iv_hi - 1)) & _U32_MASK
                    res_hi = (delta - iv_lo + 1) & _U32_MASK
                else:
                    res_lo = (iv_lo + delta) & _U32_MASK
                    res_hi = (iv_hi + delta) & _U32_MASK
                for dst_flag, dst_lo, dst_hi in _HAZARD_INTERVALS:
                    if _intervals_overlap_mod32(res_lo, res_hi, dst_lo, dst_hi):
                        out |= dst_flag

        l_lane = (lsh >> lane_shift) & _SHIFT_LANE_MASK
        while l_lane:
            lsb = l_lane & -l_lane
            l_prev = lsb.bit_length() - 1
            l_lane ^= lsb
            if 1 <= l_prev < 32:
                for dst_flag, dst_lo, dst_hi in _HAZARD_INTERVALS:
                    if negate_shifted:
                        t_lo = (delta - (dst_hi - 1)) & _U32_MASK
                        t_hi = (delta - dst_lo + 1) & _U32_MASK
                    else:
                        t_lo = (dst_lo - delta) & _U32_MASK
                        t_hi = (dst_hi - delta) & _U32_MASK
                    parts = [(t_lo, t_hi)] if t_lo < t_hi else ([(t_lo, 1 << 32), (0, t_hi)] if t_hi > 0 else [(t_lo, 1 << 32)])
                    for p_lo, p_hi in parts:
                        if _slli_interval_hits_target(src_lo, src_hi, l_prev, p_lo, p_hi):
                            out |= dst_flag
                            break
    return out


def _propagate_shifted_arith(res: _RegVal, s1: _RegVal, s2: _RegVal, kind: str) -> _RegVal:
    """Conservatively propagate shifted/tainted hazard registers across `ADD`/`SUB`/`MUL`/`DIV` (`Helium #89 HIGH` / `Helium #105 HIGH-1..3`)."""
    any_shift = s1.lshift_hof_bits | s1.rshift_hof_bits | s2.lshift_hof_bits | s2.rshift_hof_bits
    any_hof = s1.hazard_overflow | s2.hazard_overflow
    extra_hof = res.hazard_overflow | any_hof
    new_lsh = res.lshift_hof_bits
    new_rsh = res.rshift_hof_bits
    if (any_shift | any_hof) != 0:
        if kind == "mul":
            for val_rv, factor_rv in ((s1, s2), (s2, s1)):
                v_lsh, v_rsh = val_rv.lshift_hof_bits, val_rv.rshift_hof_bits
                if (v_lsh | v_rsh | val_rv.hazard_overflow) == 0:
                    continue
                if not factor_rv.has_unknown and not factor_rv.consts_overflow and factor_rv.consts:
                    for fv, _ in factor_rv.consts:
                        if fv in (0, 1):
                            continue
                        if (fv & (fv - 1)) == 0:
                            sh = fv.bit_length() - 1
                            h, l, r = _slli_transform_shift_state(val_rv.hazard_overflow, v_lsh, v_rsh, 0, sh)
                            extra_hof |= h
                            new_lsh |= l
                            new_rsh |= r
                        else:
                            # Helium #105 HIGH-2: Non-power-of-two MUL can cross-map BOOT/OWC -> RRC.
                            extra_hof |= _HOF_ALL
                else:
                    extra_hof |= _HOF_ALL
        elif kind in ("div", "divu", "rem"):
            if (s1.lshift_hof_bits | s1.rshift_hof_bits | s1.hazard_overflow) != 0:
                if kind == "divu" and not s2.has_unknown and not s2.consts_overflow and s2.consts:
                    for dv, _ in s2.consts:
                        if dv == 1:
                            continue
                        if dv > 1 and (dv & (dv - 1)) == 0:
                            sh = dv.bit_length() - 1
                            h, l, r = _shr_transform_shift_state(
                                s1.hazard_overflow, s1.lshift_hof_bits, s1.rshift_hof_bits, 0, sh, is_arith=False
                            )
                            extra_hof |= h
                            new_lsh |= l
                            new_rsh |= r
                        else:
                            # Helium #105 HIGH-2: Non-power-of-two DIVU (or div-by-0) latches `_HOF_ALL`.
                            extra_hof |= _HOF_ALL
                else:
                    # Helium #105 HIGH-2: DIV/REM/REMU or unknown/overflowed divisor latches `_HOF_ALL`.
                    extra_hof |= _HOF_ALL
            if (s2.lshift_hof_bits | s2.rshift_hof_bits | s2.hazard_overflow) != 0:
                extra_hof |= _HOF_ALL
        elif kind == "mulh":
            extra_hof |= _HOF_ALL
        else:  # "add" / "sub" with two non-zero operands
            s1_sh = s1.lshift_hof_bits | s1.rshift_hof_bits
            s2_sh = s2.lshift_hof_bits | s2.rshift_hof_bits
            s1_taint = s1_sh | s1.hazard_overflow
            s2_taint = s2_sh | s2.hazard_overflow
            if s1_taint != 0 and s2_taint != 0:
                # Combining two shifted/overflowed hazard registers (e.g. `mv a1, a0; add a0, a0, a1`
                # or `sub a1, x0, a0; sub a0, a0, a1`) can double or cross-map into another region.
                extra_hof |= _regions_from_shift_bits(s1_sh | s2_sh)
                h1, l1, r1 = _slli_transform_shift_state(
                    s1.hazard_overflow | s2.hazard_overflow,
                    s1.lshift_hof_bits | s2.lshift_hof_bits,
                    s1.rshift_hof_bits | s2.rshift_hof_bits,
                    0,
                    1,
                )
                extra_hof |= h1
                new_lsh |= l1
                new_rsh |= r1
            elif s1_sh != 0:
                # Helium #105 HIGH-3: Shifted hazard + unknown/overflowed OR non-zero constant delta
                # invalidates pure shift provenance -> latch `_HOF_ALL` and clear stale shift bits.
                if s2.has_unknown or s2.consts_overflow or not s2.consts:
                    extra_hof |= _HOF_ALL
                    new_lsh = 0
                    new_rsh = 0
                else:
                    has_nonzero_delta = False
                    for cv, _ in s2.consts:
                        delta = (-cv) & _U32_MASK if kind == "sub" else cv
                        if delta != 0:
                            has_nonzero_delta = True
                            extra_hof |= _shifted_add_sub_const_hof(
                                s1.lshift_hof_bits, s1.rshift_hof_bits, delta, negate_shifted=False
                            )
                    if has_nonzero_delta:
                        extra_hof |= _HOF_ALL
                        new_lsh = 0
                        new_rsh = 0
            elif s2_sh != 0:
                if s1.has_unknown or s1.consts_overflow or not s1.consts:
                    extra_hof |= _HOF_ALL
                    new_lsh = 0
                    new_rsh = 0
                else:
                    has_nonzero_or_neg = False
                    for cv, _ in s1.consts:
                        if cv != 0 or kind == "sub":
                            has_nonzero_or_neg = True
                            extra_hof |= _shifted_add_sub_const_hof(
                                s2.lshift_hof_bits,
                                s2.rshift_hof_bits,
                                cv,
                                negate_shifted=(kind == "sub"),
                            )
                    if has_nonzero_or_neg:
                        extra_hof |= _HOF_ALL
                        new_lsh = 0
                        new_rsh = 0
    return res._replace(hazard_overflow=extra_hof, lshift_hof_bits=new_lsh, rshift_hof_bits=new_rsh)


def _eval_bitwise_reg(
    s1: _RegVal,
    s2: _RegVal,
    op_fn: Callable[[int, int], int],
    bits_fn: Callable[[_RegVal, _RegVal], Tuple[int, int, int]],
) -> _RegVal:
    """Evaluate `XOR`/`OR`/`AND` (+ RVC) with conservative shifted/overflowed hazard latching (`Helium #105 HIGH-3`)."""
    if bits_fn is _bits_and:
        if s1 == _REG_ZERO or s2 == _REG_ZERO:
            return _REG_ZERO
        if not s2.has_unknown and not s2.consts_overflow and len(s2.consts) == 1 and s2.consts[0][0] == _U32_MASK:
            return s1
        if not s1.has_unknown and not s1.consts_overflow and len(s1.consts) == 1 and s1.consts[0][0] == _U32_MASK:
            return s2
        # Rust/LLVM slice length-mask idiom (e.g. `core::slice::<[u16]>::contains` emitting
        # `lui 0x40000; addi -32; and len, len, 0x3FFF_FFE0`): masking an untainted UNKNOWN value
        # with an exact `(1 << 30) - 2^k` bitmask (`0x3FFF_F800 <= m < 0x4000_0000`) clears bits
        # [31:30] (strictly excluding every audited region >= 0x4000_0000) and carries no hazard.
        for unk_rv, mask_rv in ((s1, s2), (s2, s1)):
            if (
                unk_rv.has_unknown
                and unk_rv.hazard_overflow == 0
                and unk_rv.lshift_hof_bits == 0
                and unk_rv.rshift_hof_bits == 0
                and not unk_rv.hazard_consts
                and not mask_rv.has_unknown
                and not mask_rv.consts_overflow
                and mask_rv.hazard_overflow == 0
                and mask_rv.lshift_hof_bits == 0
                and mask_rv.rshift_hof_bits == 0
                and len(mask_rv.consts) == 1
            ):
                m = mask_rv.consts[0][0]
                if 0x3FFFF800 <= m < 0x40000000 and (m + (m & -m)) == 0x40000000:
                    unk_ms = unk_rv.may_set_ones | ((~unk_rv.known_zeros) & _U32_MASK)
                    ko, kz, ms = _bits_and(unk_rv._replace(may_set_ones=unk_ms), mask_rv)
                    return _RegVal((), (), True, True, ko, kz, ms, 0, 0, 0)
    elif bits_fn in (_bits_or, _bits_xor):
        if s1 == _REG_ZERO:
            return s2
        if s2 == _REG_ZERO:
            return s1
    res = _eval_binary(s1, s2, op_fn, bits_fn)
    if (
        s1.lshift_hof_bits
        | s1.rshift_hof_bits
        | s2.lshift_hof_bits
        | s2.rshift_hof_bits
        | s1.hazard_overflow
        | s2.hazard_overflow
    ) != 0:
        res = res._replace(
            hazard_overflow=res.hazard_overflow | _HOF_ALL,
            lshift_hof_bits=0,
            rshift_hof_bits=0,
        )
    return res


def _eval_add_regs(rs1: int, rs2: int, s1: _RegVal, s2: _RegVal) -> _RegVal:
    """Evaluate `ADD`/`C.ADD` preserving identity moves, exact `ADD(a,a)==SLLI 1`, and shifted-hazard taint."""
    if s1 == _REG_ZERO:
        return s2
    if s2 == _REG_ZERO:
        return s1
    if rs1 == rs2:
        res = _eval_shift_imm(s1, 1, lambda v, s: v << s, _bits_shl)
        if s1.hazard_overflow:
            res = res._replace(hazard_overflow=res.hazard_overflow | s1.hazard_overflow)
        return res
    res = _propagate_shifted_arith(_eval_binary(s1, s2, lambda a, b: a + b, _bits_add), s1, s2, "add")
    # Helium #105 HIGH-1: Non-identical register aliases sharing identical provenance
    # (e.g. `mv a1, a0; add a0, a0, a1`) act as `SLLI 1` on hazard/shift state without falsely
    # asserting `known_zeros |= 1` on distinct unknown registers.
    if s1 == s2 and (s1.hazard_overflow or s1.lshift_hof_bits or s1.rshift_hof_bits or s1.hazard_consts):
        doubled = _eval_shift_imm(s1, 1, lambda v, s: v << s, _bits_shl)
        res = res._replace(
            hazard_overflow=res.hazard_overflow | doubled.hazard_overflow,
            lshift_hof_bits=res.lshift_hof_bits | doubled.lshift_hof_bits,
            rshift_hof_bits=res.rshift_hof_bits | doubled.rshift_hof_bits,
        )
    return res


def _decode_direct_branch_info(pc: int, width: int, insn: int) -> Tuple[str, Optional[int]]:
    """Classify control-flow instruction.

    Returns `(kind, target_pc)` where `kind` is one of:
      - `"normal"`: non-control-flow instruction
      - `"branch"`: conditional direct branch (fall-through + taken target)
      - `"jump"`: unconditional direct jump (`JAL x0` / `C.J`; taken target only)
      - `"call"`: direct call (`JAL rd!=0` / `C.JAL`; taken target + callee-saved fall-through)
      - `"ijump"`: unconditional indirect jump (`JALR x0` / `C.JR`; no fall-through)
      - `"icall"`: indirect call (`JALR rd!=0` / `C.JALR`; callee-saved fall-through)
      - `"trap"`: `ECALL` / `EBREAK` / `MRET` / `SRET` / `C.EBREAK` (no fall-through)
    """
    if width == 4:
        op = insn & 0x7F
        if op == 0x63:  # B-type conditional branch
            imm_b = (
                (((insn >> 31) & 1) << 12)
                | (((insn >> 7) & 1) << 11)
                | (((insn >> 25) & 0x3F) << 5)
                | (((insn >> 8) & 0xF) << 1)
            )
            return "branch", (pc + _sext(imm_b, 13)) & _U32_MASK
        if op == 0x6F:  # JAL
            rd = (insn >> 7) & 0x1F
            imm_j = (
                (((insn >> 31) & 1) << 20)
                | (((insn >> 12) & 0xFF) << 12)
                | (((insn >> 20) & 1) << 11)
                | (((insn >> 21) & 0x3FF) << 1)
            )
            target = (pc + _sext(imm_j, 21)) & _U32_MASK
            return ("jump" if rd == 0 else "call"), target
        if op == 0x67:  # JALR
            rd = (insn >> 7) & 0x1F
            return ("ijump" if rd == 0 else "icall"), None
        if op == 0x73:  # SYSTEM
            if insn in (0x00000073, 0x00100073, 0x30200073, 0x10200073):  # ECALL/EBREAK/MRET/SRET only (SFENCE.VMA/WFI fall through)
                return "trap", None
        return "normal", None

    # 16-bit RVC
    q = insn & 0x3
    f3 = (insn >> 13) & 0x7
    if q == 1:
        if f3 in (1, 5):  # C.JAL (f3=1) / C.J (f3=5)
            imm_cj = (
                (((insn >> 12) & 1) << 11)
                | (((insn >> 8) & 1) << 10)
                | (((insn >> 9) & 3) << 8)
                | (((insn >> 6) & 1) << 7)
                | (((insn >> 7) & 1) << 6)
                | (((insn >> 2) & 1) << 5)
                | (((insn >> 11) & 1) << 4)
                | (((insn >> 3) & 7) << 1)
            )
            target = (pc + _sext(imm_cj, 12)) & _U32_MASK
            return ("call" if f3 == 1 else "jump"), target
        if f3 in (6, 7):  # C.BEQZ / C.BNEZ
            imm_cb = (
                (((insn >> 12) & 1) << 8)
                | (((insn >> 5) & 3) << 6)
                | (((insn >> 2) & 1) << 5)
                | (((insn >> 10) & 3) << 3)
                | (((insn >> 3) & 3) << 1)
            )
            return "branch", (pc + _sext(imm_cb, 9)) & _U32_MASK
    elif q == 2 and f3 == 4:
        bit12 = (insn >> 12) & 1
        crd = (insn >> 7) & 0x1F
        crs2 = (insn >> 2) & 0x1F
        if crs2 == 0:
            if bit12 == 0 and crd != 0:
                return "ijump", None  # C.JR
            if bit12 == 1:
                return ("trap" if crd == 0 else "icall"), None  # C.EBREAK / C.JALR
    return "normal", None


def _audit_exec_region(
    region_name: str,
    base_addr: int,
    data: bytes,
    fatal_errors: List[str],
    literal_warnings: List[str],
) -> int:
    """Scan an executable RV32IMAC byte region with CFG worklist constant & known-bits propagation.

    - Builds basic blocks and CFG edges across conditional branches, direct jumps, loops, and calls.
    - Runs an iterative fixed-point worklist over a finite-height lattice combining:
        * Bounded reaching constant sets + preserved hazardous-region base addresses (HIGH-01)
        * Exact known-one / known-zero / may-set-one bitmasks for BLEP-002 RMW tracking (HIGH-02)
    - Returns the number of WFI instructions found.
    """
    rrc_range = (0x40000000, 0x40010000, "RRC (RRC_CR read bricks chip; 0xF0 wipes all RRAM)")
    evc_range = (0x40044000, 0x40045000, "EVC (tamper/OWC event routing)")
    owc_range = (0x603DA000, 0x60400400, "RRAM OWC/ACL/Slots/IFR")
    boot_rram_range = (0x60000000, 0x60060000, "RRAM boot0/boot1 (< 0x6006_0000)")
    bio_range = (0x50124000, 0x50125000, "BIO-BDMA")

    insns: List[Tuple[int, int, int]] = []
    off = 0
    while off + 2 <= len(data):
        hw = struct.unpack_from("<H", data, off)[0]
        if (hw & 0x3) != 0x3:
            insns.append((base_addr + off, 2, hw))
            off += 2
        elif off + 4 <= len(data):
            insns.append((base_addr + off, 4, struct.unpack_from("<I", data, off)[0]))
            off += 4
        else:
            break

    if not insns:
        return 0

    n_insns = len(insns)
    pc_to_idx: Dict[int, int] = {pc: idx for idx, (pc, _w, _i) in enumerate(insns)}
    cf_info: List[Tuple[str, Optional[int]]] = [_decode_direct_branch_info(pc, w, insn) for pc, w, insn in insns]

    # Phase 1: Partition into basic blocks & build CFG edges.
    leaders: Set[int] = {0}
    for idx, (kind, target_pc) in enumerate(cf_info):
        if target_pc is not None:
            t_idx = pc_to_idx.get(target_pc)
            if t_idx is not None:
                leaders.add(t_idx)
        if kind != "normal" and idx + 1 < n_insns:
            leaders.add(idx + 1)

    sorted_leaders = sorted(leaders)
    n_blocks = len(sorted_leaders)
    idx_to_bb: Dict[int, int] = {start: bb for bb, start in enumerate(sorted_leaders)}
    blocks: List[Tuple[int, int]] = []
    for bb, start in enumerate(sorted_leaders):
        end = sorted_leaders[bb + 1] if bb + 1 < n_blocks else n_insns
        blocks.append((start, end))

    # Precompute outgoing static edges: (dst_bb, is_call_return_fallthrough)
    bb_succs: List[List[Tuple[int, bool]]] = [[] for _ in range(n_blocks)]
    in_degree = [0] * n_blocks
    for bb, (start, end) in enumerate(blocks):
        last_idx = end - 1
        kind, target_pc = cf_info[last_idx]
        next_bb = bb + 1 if bb + 1 < n_blocks else None
        target_bb = idx_to_bb.get(pc_to_idx[target_pc]) if (target_pc is not None and target_pc in pc_to_idx) else None

        if kind == "normal":
            if next_bb is not None:
                bb_succs[bb].append((next_bb, False))
                in_degree[next_bb] += 1
        elif kind == "branch":
            if next_bb is not None:
                bb_succs[bb].append((next_bb, False))
                in_degree[next_bb] += 1
            if target_bb is not None:
                bb_succs[bb].append((target_bb, False))
                in_degree[target_bb] += 1
        elif kind == "jump":
            if target_bb is not None:
                bb_succs[bb].append((target_bb, False))
                in_degree[target_bb] += 1
        elif kind == "call":
            if target_bb is not None:
                bb_succs[bb].append((target_bb, False))
                in_degree[target_bb] += 1
            if next_bb is not None:
                bb_succs[bb].append((next_bb, True))
                in_degree[next_bb] += 1
        elif kind == "icall":
            if next_bb is not None:
                bb_succs[bb].append((next_bb, True))
                in_degree[next_bb] += 1
        # "ijump" and "trap" have no static fall-through.

    # Record audited LUI/AUIPC origins once (keyed by instruction idx).
    origin_records: Dict[int, Tuple[int, str, int, str, List[bool]]] = {}
    for idx, (pc, width, insn) in enumerate(insns):
        if width == 4:
            op = insn & 0x7F
            rd = (insn >> 7) & 0x1F
            if rd != 0 and op in (0x37, 0x17):
                if op == 0x37:
                    mnem, val = "LUI", insn & 0xFFFFF000
                else:
                    mnem, val = "AUIPC", (pc + (insn & 0xFFFFF000)) & _U32_MASK
                if rrc_range[0] <= val < rrc_range[1]:
                    origin_records[idx] = (pc, mnem, val, "rrc", [False, False])
                elif evc_range[0] <= val < evc_range[1]:
                    origin_records[idx] = (pc, mnem, val, "evc", [False, False])
                elif owc_range[0] <= val < owc_range[1]:
                    origin_records[idx] = (pc, mnem, val, "owc", [False, False])

    seen_fatals: Set[str] = set()
    seen_warnings: Set[str] = set()

    def add_fatal(msg: str) -> None:
        if msg not in seen_fatals:
            seen_fatals.add(msg)
            fatal_errors.append(msg)

    def add_warning(msg: str) -> None:
        if msg not in seen_warnings:
            seen_warnings.add(msg)
            literal_warnings.append(msg)

    def mark_fatal(orig: int) -> None:
        rec = origin_records.get(orig)
        if rec is not None:
            rec[4][0] = True

    def mark_rrc_safe_write(orig: int, pc: int, target: int) -> None:
        rec = origin_records.get(orig)
        if rec is not None:
            rec[4][1] = True
        else:
            add_warning(
                f"  {region_name} @ 0x{pc:08x}: write-only RRC_CR store to 0x{target:08x} (0 loads, 0 0xF0)"
            )

    def check_blep002(pc: int, op_name: str, target: int, orig: int, val_rv: _RegVal) -> None:
        for cv, _ in _reg_reaching_pairs(val_rv):
            if (cv & 0xC0) != 0:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} to BIO SFR_CONFIG 0x{target:08x} "
                    f"with value 0x{cv:08x} (FATAL BLEP-002: bits [7:6] = 0x{cv & 0xC0:02x} set!)"
                )
                mark_fatal(orig)
                return
        bad_bits = (val_rv.known_ones | val_rv.may_set_ones) & 0xC0
        if bad_bits != 0:
            kind_str = "known-ones" if (val_rv.known_ones & 0xC0) else "may-set-ones"
            add_fatal(
                f"  {region_name} @ 0x{pc:08x}: {op_name} to BIO SFR_CONFIG 0x{target:08x} "
                f"with RMW {kind_str} mask 0x{bad_bits:02x} (FATAL BLEP-002: bits [7:6] set!)"
            )
            mark_fatal(orig)

    def check_load(pc: int, op_name: str, base_rv: _RegVal, imm: int) -> None:
        for base_val, orig in _reg_reaching_pairs(base_rv):
            target = (base_val + imm) & _U32_MASK
            if rrc_range[0] <= target < rrc_range[1]:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} from RRC 0x{target:08x} (FATAL: reading RRC_CR bricks chip!)"
                )
                mark_fatal(orig)
            elif evc_range[0] <= target < evc_range[1]:
                add_fatal(f"  {region_name} @ 0x{pc:08x}: {op_name} from forbidden EVC 0x{target:08x}")
                mark_fatal(orig)
            elif bio_range[0] <= target < bio_range[1] and (target & 0xFC) in BIO_WO_OFFSETS:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} from BIO write-only SFR 0x{target:08x} "
                    f"(FATAL BLEP-003: unwired APB readback)"
                )
                mark_fatal(orig)
        hof = base_rv.hazard_overflow
        if hof:
            if hof & _HOF_RRC_ANY:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} from overflowed RRC base (FATAL fail-closed: >{_MAX_HAZARD_SET} reaching RRC addresses)"
                )
            if hof & _HOF_EVC:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} from overflowed EVC base (FATAL fail-closed)"
                )
            if hof & _HOF_BIO_WO:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} from overflowed BIO-BDMA base (FATAL BLEP-003 fail-closed)"
                )

    def check_store(pc: int, op_name: str, base_rv: _RegVal, imm: int, val_rv: _RegVal) -> None:
        for base_val, orig in _reg_reaching_pairs(base_rv):
            target = (base_val + imm) & _U32_MASK
            if rrc_range[0] <= target < rrc_range[1]:
                if 0x0F0 <= (target & 0xFFF) < 0x0F4:
                    add_fatal(
                        f"  {region_name} @ 0x{pc:08x}: {op_name} to RRC_AR self-destruct 0x{target:08x} "
                        f"(FATAL: wipes all RRAM!)"
                    )
                    mark_fatal(orig)
                elif target == rrc_range[0] and op_name in ("SW", "C.SW", "C.SWSP"):  # Strictly full-word 32-bit SW/C.SW/C.SWSP to offset 0x000 (RRC_CR = 0x4000_0000)
                    mark_rrc_safe_write(orig, pc, target)
                elif target == rrc_range[0]:
                    # Helium #105 MED-1: Reject partial SB/SH (or non-SW) writes to RRC_CR!
                    add_fatal(
                        f"  {region_name} @ 0x{pc:08x}: {op_name} partial/non-SW store to RRC_CR 0x{target:08x} "
                        f"(FATAL: only write-only 32-bit SW to RRC_CR @ 0x40000000 is allowlisted!)"
                    )
                    mark_fatal(orig)
                else:
                    add_fatal(
                        f"  {region_name} @ 0x{pc:08x}: {op_name} to non-RRC_CR RRC offset 0x{target:08x} "
                        f"(FATAL: only write-only RRC_CR @ 0x40000000 is allowlisted!)"
                    )
                    mark_fatal(orig)
            elif evc_range[0] <= target < evc_range[1]:
                add_fatal(f"  {region_name} @ 0x{pc:08x}: {op_name} to forbidden EVC 0x{target:08x}")
                mark_fatal(orig)
            elif boot_rram_range[0] <= target < boot_rram_range[1]:
                add_fatal(f"  {region_name} @ 0x{pc:08x}: {op_name} to forbidden boot0/boot1 0x{target:08x}")
                mark_fatal(orig)
            elif owc_range[0] <= target < owc_range[1]:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} to forbidden OWC/ACL/Slots/IFR 0x{target:08x}"
                )
                mark_fatal(orig)
            elif bio_range[0] <= target < bio_range[1] and (target & 0xFC) == BIO_SFR_CONFIG_OFFSET:
                # W37-S2-HIGH-02: BIO-BDMA APB decodes paddr[7:2] uniformly for SB/SH/SW/C.SW/C.SWSP.
                check_blep002(pc, op_name, target, orig, val_rv)
        hof = base_rv.hazard_overflow
        if hof:
            if hof & (_HOF_RRC_ANY | _HOF_RRC_AR):
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} to overflowed RRC/RRC_AR base "
                    f"(FATAL fail-closed: >{_MAX_HAZARD_SET} reaching RRC addresses)"
                )
            if hof & _HOF_EVC:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} to overflowed EVC base (FATAL fail-closed)"
                )
            if hof & _HOF_BOOT:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} to overflowed boot0/boot1 base (FATAL fail-closed)"
                )
            if hof & _HOF_OWC:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: {op_name} to overflowed OWC/ACL/Slots/IFR base (FATAL fail-closed)"
                )
            if hof & _HOF_BIO_CFG:
                check_blep002(pc, op_name, bio_range[0] + BIO_SFR_CONFIG_OFFSET, -1, val_rv)

    def check_amo(pc: int, insn: int, base_rv: _RegVal, val_rv: _RegVal) -> None:
        f5 = (insn >> 27) & 0x1F
        for target, orig in _reg_reaching_pairs(base_rv):
            if rrc_range[0] <= target < rrc_range[1]:
                add_fatal(f"  {region_name} @ 0x{pc:08x}: AMO targeting forbidden RRC 0x{target:08x}")
                mark_fatal(orig)
            elif evc_range[0] <= target < evc_range[1]:
                add_fatal(f"  {region_name} @ 0x{pc:08x}: AMO targeting forbidden EVC 0x{target:08x}")
                mark_fatal(orig)
            elif boot_rram_range[0] <= target < boot_rram_range[1]:
                add_fatal(f"  {region_name} @ 0x{pc:08x}: AMO targeting forbidden boot0/boot1 0x{target:08x}")
                mark_fatal(orig)
            elif owc_range[0] <= target < owc_range[1]:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: AMO targeting forbidden OWC/ACL/Slots/IFR 0x{target:08x}"
                )
                mark_fatal(orig)
            elif bio_range[0] <= target < bio_range[1]:
                if (target & 0xFC) in BIO_WO_OFFSETS:
                    add_fatal(
                        f"  {region_name} @ 0x{pc:08x}: AMO on BIO write-only SFR 0x{target:08x} "
                        f"(FATAL BLEP-003: unwired APB readback)"
                    )
                    mark_fatal(orig)
                # LR.W (0x02) does not write; AMOAND.W (0x0C) only clears bits.
                if (target & 0xFC) == BIO_SFR_CONFIG_OFFSET and f5 not in (0x02, 0x0C):
                    check_blep002(pc, "AMO", target, orig, val_rv)
        hof = base_rv.hazard_overflow
        if hof:
            if hof & (_HOF_RRC_ANY | _HOF_RRC_AR):
                add_fatal(f"  {region_name} @ 0x{pc:08x}: AMO targeting overflowed RRC base (FATAL fail-closed)")
            if hof & _HOF_EVC:
                add_fatal(f"  {region_name} @ 0x{pc:08x}: AMO targeting overflowed EVC base (FATAL fail-closed)")
            if hof & _HOF_BOOT:
                add_fatal(f"  {region_name} @ 0x{pc:08x}: AMO targeting overflowed boot0/boot1 base (FATAL fail-closed)")
            if hof & _HOF_OWC:
                add_fatal(
                    f"  {region_name} @ 0x{pc:08x}: AMO targeting overflowed OWC/ACL/Slots/IFR base (FATAL fail-closed)"
                )
            if hof & _HOF_BIO_WO:
                add_fatal(f"  {region_name} @ 0x{pc:08x}: AMO on overflowed BIO-BDMA base (FATAL BLEP-003 fail-closed)")
            if (hof & _HOF_BIO_CFG) and f5 not in (0x02, 0x0C):
                check_blep002(pc, "AMO", bio_range[0] + BIO_SFR_CONFIG_OFFSET, -1, val_rv)

    def execute_block(bb: int, state_in: Dict[int, _RegVal], audit: bool) -> Tuple[Dict[int, _RegVal], int]:
        regs: Dict[int, _RegVal] = dict(state_in)
        local_wfi = 0
        start, end = blocks[bb]

        def get_r(r: int) -> _RegVal:
            if r == 0:
                return _REG_ZERO
            return regs.get(r, _REG_UNKNOWN)

        def set_r(r: int, val: _RegVal) -> None:
            if r == 0:
                return
            if val == _REG_UNKNOWN:
                regs.pop(r, None)
            else:
                regs[r] = val

        for idx in range(start, end):
            pc, width, insn = insns[idx]
            if width == 4:
                if insn == 0x10500073:
                    if audit:
                        local_wfi += 1
                        add_fatal(
                            f"  {region_name} @ 0x{pc:08x}: WFI instruction (FATAL: fclk_fd /2 erratum, xous-core#843)"
                        )
                    continue

                op = insn & 0x7F
                rd = (insn >> 7) & 0x1F
                f3 = (insn >> 12) & 0x7
                rs1 = (insn >> 15) & 0x1F
                rs2 = (insn >> 20) & 0x1F

                if op == 0x37:  # LUI
                    if rd != 0:
                        val = insn & 0xFFFFF000
                        orig = idx if idx in origin_records else -1
                        set_r(rd, _reg_const(val, orig))
                elif op == 0x17:  # AUIPC
                    if rd != 0:
                        val = (pc + (insn & 0xFFFFF000)) & _U32_MASK
                        orig = idx if idx in origin_records else -1
                        set_r(rd, _reg_const(val, orig))
                elif op == 0x03:  # LB/LH/LW/LBU/LHU
                    if audit:
                        check_load(pc, "LOAD", get_r(rs1), _sext((insn >> 20) & 0xFFF, 12))
                    set_r(rd, _REG_UNKNOWN)
                elif op == 0x23:  # SB/SH/SW
                    if audit:
                        simm = _sext((((insn >> 25) & 0x7F) << 5) | ((insn >> 7) & 0x1F), 12)
                        op_name = {0: "SB", 1: "SH", 2: "SW"}.get(f3, "STORE")
                        check_store(pc, op_name, get_r(rs1), simm, get_r(rs2))
                elif op == 0x2F:  # AMO (LR/SC/AMO*)
                    if audit:
                        check_amo(pc, insn, get_r(rs1), get_r(rs2))
                    set_r(rd, _REG_UNKNOWN)
                elif op == 0x13:  # OP-IMM
                    if rd != 0:
                        src = get_r(rs1)
                        imm12 = _sext((insn >> 20) & 0xFFF, 12)
                        imm_u = imm12 & _U32_MASK
                        if f3 == 0:  # ADDI
                            if imm12 == 0:
                                set_r(rd, src)
                            else:
                                set_r(rd, _eval_unary_imm(src, imm_u, lambda v, m: v + m, _bits_add))
                        elif f3 == 4:  # XORI
                            set_r(rd, _eval_unary_imm(src, imm_u, lambda v, m: v ^ m, _bits_xor))
                        elif f3 == 6:  # ORI
                            set_r(rd, _eval_unary_imm(src, imm_u, lambda v, m: v | m, _bits_or))
                        elif f3 == 7:  # ANDI
                            set_r(rd, _eval_unary_imm(src, imm_u, lambda v, m: v & m, _bits_and))
                        elif f3 == 1 and (insn >> 25) == 0:  # SLLI
                            set_r(rd, _eval_shift_imm(src, (insn >> 20) & 0x1F, lambda v, s: v << s, _bits_shl))
                        elif f3 == 5 and (insn >> 25) == 0:  # SRLI
                            set_r(rd, _eval_shift_imm(src, (insn >> 20) & 0x1F, lambda v, s: v >> s, _bits_shr))
                        elif f3 == 5 and (insn >> 25) == 0x20:  # SRAI
                            set_r(
                                rd,
                                _eval_shift_imm(src, (insn >> 20) & 0x1F, lambda v, s: _sext(v, 32) >> s, _bits_sar),
                            )
                        elif f3 == 2:  # SLTI (result is 0 or 1 -> bits [31:1] known 0)
                            set_r(
                                rd,
                                _eval_unary_imm(
                                    src,
                                    imm_u,
                                    lambda v, m: 1 if _sext(v, 32) < _sext(m, 32) else 0,
                                    lambda _a, _b: (0, 0xFFFFFFFE, 0),
                                    preserve_orig=False,
                                ),
                            )
                        elif f3 == 3:  # SLTIU (result is 0 or 1 -> bits [31:1] known 0)
                            set_r(
                                rd,
                                _eval_unary_imm(
                                    src,
                                    imm_u,
                                    lambda v, m: 1 if v < m else 0,
                                    lambda _a, _b: (0, 0xFFFFFFFE, 0),
                                    preserve_orig=False,
                                ),
                            )
                        else:
                            set_r(rd, _REG_UNKNOWN)
                elif op == 0x33:  # OP (RV32I + RV32M)
                    if rd != 0:
                        s1 = get_r(rs1)
                        s2 = get_r(rs2)
                        f7 = (insn >> 25) & 0x7F
                        if f7 == 0x00:
                            if f3 == 0:  # ADD
                                set_r(rd, _eval_add_regs(rs1, rs2, s1, s2))
                            elif f3 == 1:  # SLL
                                set_r(rd, _eval_shift_reg(s1, s2, lambda v, s: v << s, _bits_shl))
                            elif f3 == 2:  # SLT
                                set_r(
                                    rd,
                                    _eval_binary(
                                        s1,
                                        s2,
                                        lambda a, b: 1 if _sext(a, 32) < _sext(b, 32) else 0,
                                        lambda _a, _b: (0, 0xFFFFFFFE, 0),
                                        preserve_orig=False,
                                    ),
                                )
                            elif f3 == 3:  # SLTU
                                set_r(
                                    rd,
                                    _eval_binary(
                                        s1,
                                        s2,
                                        lambda a, b: 1 if a < b else 0,
                                        lambda _a, _b: (0, 0xFFFFFFFE, 0),
                                        preserve_orig=False,
                                    ),
                                )
                            elif f3 == 4:  # XOR
                                set_r(rd, _eval_bitwise_reg(s1, s2, lambda a, b: a ^ b, _bits_xor))
                            elif f3 == 5:  # SRL
                                set_r(rd, _eval_shift_reg(s1, s2, lambda v, s: v >> s, _bits_shr))
                            elif f3 == 6:  # OR
                                set_r(rd, _eval_bitwise_reg(s1, s2, lambda a, b: a | b, _bits_or))
                            elif f3 == 7:  # AND
                                set_r(rd, _eval_bitwise_reg(s1, s2, lambda a, b: a & b, _bits_and))
                            else:
                                set_r(rd, _REG_UNKNOWN)
                        elif f7 == 0x20:
                            if f3 == 0:  # SUB
                                if s2 == _REG_ZERO:
                                    set_r(rd, s1)
                                else:
                                    set_r(
                                        rd,
                                        _propagate_shifted_arith(
                                            _eval_binary(s1, s2, lambda a, b: a - b, None), s1, s2, "sub"
                                        ),
                                    )
                            elif f3 == 5:  # SRA
                                set_r(rd, _eval_shift_reg(s1, s2, lambda v, s: _sext(v, 32) >> s, _bits_sar))
                            else:
                                set_r(rd, _REG_UNKNOWN)
                        elif f7 == 0x01:  # RV32M (MUL/MULH/MULHSU/MULHU/DIV/DIVU/REM/REMU)
                            if f3 == 0:  # MUL
                                if s1 == _REG_ZERO or s2 == _REG_ZERO:
                                    set_r(rd, _REG_ZERO)
                                else:
                                    set_r(
                                        rd,
                                        _propagate_shifted_arith(
                                            _eval_binary(s1, s2, lambda a, b: a * b, None), s1, s2, "mul"
                                        ),
                                    )
                            elif f3 == 1:  # MULH
                                set_r(
                                    rd,
                                    _propagate_shifted_arith(
                                        _eval_binary(s1, s2, lambda a, b: (_sext(a, 32) * _sext(b, 32)) >> 32, None),
                                        s1,
                                        s2,
                                        "mulh",
                                    ),
                                )
                            elif f3 == 2:  # MULHSU
                                set_r(
                                    rd,
                                    _propagate_shifted_arith(
                                        _eval_binary(
                                            s1, s2, lambda a, b: (_sext(a, 32) * (b & _U32_MASK)) >> 32, None
                                        ),
                                        s1,
                                        s2,
                                        "mulh",
                                    ),
                                )
                            elif f3 == 3:  # MULHU
                                set_r(
                                    rd,
                                    _propagate_shifted_arith(
                                        _eval_binary(
                                            s1, s2, lambda a, b: ((a & _U32_MASK) * (b & _U32_MASK)) >> 32, None
                                        ),
                                        s1,
                                        s2,
                                        "mulh",
                                    ),
                                )
                            elif f3 == 4:  # DIV
                                set_r(
                                    rd,
                                    _propagate_shifted_arith(
                                        _eval_binary(s1, s2, _rv32m_div, None), s1, s2, "div"
                                    ),
                                )
                            elif f3 == 5:  # DIVU
                                set_r(
                                    rd,
                                    _propagate_shifted_arith(
                                        _eval_binary(s1, s2, _rv32m_divu, None), s1, s2, "divu"
                                    ),
                                )
                            elif f3 == 6:  # REM
                                set_r(
                                    rd,
                                    _propagate_shifted_arith(
                                        _eval_binary(s1, s2, _rv32m_rem, None), s1, s2, "rem"
                                    ),
                                )
                            elif f3 == 7:  # REMU
                                set_r(
                                    rd,
                                    _propagate_shifted_arith(
                                        _eval_binary(s1, s2, _rv32m_remu, None), s1, s2, "rem"
                                    ),
                                )
                        else:
                            set_r(rd, _REG_UNKNOWN)
                elif op in (0x6F, 0x67):  # JAL / JALR
                    if rd != 0:
                        set_r(rd, _REG_UNKNOWN)
                elif op == 0x73:  # SYSTEM (CSR*)
                    if f3 != 0 and rd != 0:
                        set_r(rd, _REG_UNKNOWN)
                elif op in (0x63, 0x0F):  # BRANCH / FENCE
                    pass
                else:
                    set_r(rd, _REG_UNKNOWN)
            else:
                # 16-bit RVC
                q = insn & 0x3
                f3 = (insn >> 13) & 0x7
                if q == 0:
                    if f3 == 0:  # C.ADDI4SPN
                        crd = 8 + ((insn >> 2) & 7)
                        nzuimm = (
                            (((insn >> 7) & 0xF) << 6)
                            | (((insn >> 11) & 0x3) << 4)
                            | (((insn >> 5) & 1) << 3)
                            | (((insn >> 6) & 1) << 2)
                        )
                        sp_rv = get_r(2)
                        if nzuimm != 0 and sp_rv is not _REG_UNKNOWN:
                            set_r(crd, _eval_unary_imm(sp_rv, nzuimm, lambda v, m: v + m, _bits_add))
                        else:
                            set_r(crd, _REG_UNKNOWN)
                    elif f3 == 2:  # C.LW
                        crs1 = 8 + ((insn >> 7) & 7)
                        crd = 8 + ((insn >> 2) & 7)
                        if audit:
                            check_load(pc, "C.LW", get_r(crs1), _decode_rvc_offset_lw_sw(insn))
                        set_r(crd, _REG_UNKNOWN)
                    elif f3 == 6:  # C.SW
                        crs1 = 8 + ((insn >> 7) & 7)
                        crs2 = 8 + ((insn >> 2) & 7)
                        if audit:
                            check_store(pc, "C.SW", get_r(crs1), _decode_rvc_offset_lw_sw(insn), get_r(crs2))
                elif q == 1:
                    if f3 == 0:  # C.NOP / C.ADDI
                        crd = (insn >> 7) & 0x1F
                        if crd != 0:
                            imm6 = _sext((((insn >> 12) & 1) << 5) | ((insn >> 2) & 0x1F), 6)
                            if imm6 != 0:
                                set_r(crd, _eval_unary_imm(get_r(crd), imm6 & _U32_MASK, lambda v, m: v + m, _bits_add))
                    elif f3 == 1:  # C.JAL
                        set_r(1, _REG_UNKNOWN)
                    elif f3 == 2:  # C.LI
                        crd = (insn >> 7) & 0x1F
                        if crd != 0:
                            imm6 = _sext((((insn >> 12) & 1) << 5) | ((insn >> 2) & 0x1F), 6)
                            set_r(crd, _reg_const(imm6, -1))
                    elif f3 == 3:  # C.ADDI16SP / C.LUI
                        crd = (insn >> 7) & 0x1F
                        if crd == 2:
                            nzimm_sp = _sext(
                                (((insn >> 12) & 1) << 9)
                                | (((insn >> 3) & 3) << 7)
                                | (((insn >> 5) & 1) << 6)
                                | (((insn >> 2) & 1) << 5)
                                | (((insn >> 6) & 1) << 4),
                                10,
                            )
                            sp_rv = get_r(2)
                            if nzimm_sp != 0 and sp_rv is not _REG_UNKNOWN:
                                set_r(2, _eval_unary_imm(sp_rv, nzimm_sp & _U32_MASK, lambda v, m: v + m, _bits_add))
                            else:
                                set_r(2, _REG_UNKNOWN)
                        elif crd != 0:
                            nzimm = _sext((((insn >> 12) & 1) << 5) | ((insn >> 2) & 0x1F), 6) << 12
                            set_r(crd, _reg_const(nzimm, -1))
                    elif f3 == 4:  # C.SRLI / C.SRAI / C.ANDI / C.SUB / C.XOR / C.OR / C.AND
                        crd = 8 + ((insn >> 7) & 7)
                        sub2 = (insn >> 10) & 3
                        src = get_r(crd)
                        if sub2 == 0:  # C.SRLI
                            set_r(crd, _eval_shift_imm(src, (insn >> 2) & 0x1F, lambda v, s: v >> s, _bits_shr))
                        elif sub2 == 1:  # C.SRAI
                            set_r(
                                crd,
                                _eval_shift_imm(src, (insn >> 2) & 0x1F, lambda v, s: _sext(v, 32) >> s, _bits_sar),
                            )
                        elif sub2 == 2:  # C.ANDI
                            imm6 = _sext((((insn >> 12) & 1) << 5) | ((insn >> 2) & 0x1F), 6)
                            set_r(crd, _eval_unary_imm(src, imm6 & _U32_MASK, lambda v, m: v & m, _bits_and))
                        else:
                            crs2 = 8 + ((insn >> 2) & 7)
                            s2 = get_r(crs2)
                            op2 = (insn >> 5) & 3
                            if ((insn >> 12) & 1) == 0:
                                if op2 == 0:  # C.SUB
                                    if s2 == _REG_ZERO:
                                        set_r(crd, src)
                                    else:
                                        set_r(
                                            crd,
                                            _propagate_shifted_arith(
                                                _eval_binary(src, s2, lambda a, b: a - b, None), src, s2, "sub"
                                            ),
                                        )
                                elif op2 == 1:  # C.XOR
                                    set_r(crd, _eval_bitwise_reg(src, s2, lambda a, b: a ^ b, _bits_xor))
                                elif op2 == 2:  # C.OR
                                    set_r(crd, _eval_bitwise_reg(src, s2, lambda a, b: a | b, _bits_or))
                                elif op2 == 3:  # C.AND
                                    set_r(crd, _eval_bitwise_reg(src, s2, lambda a, b: a & b, _bits_and))
                            else:
                                set_r(crd, _REG_UNKNOWN)
                    # f3 in (5, 6, 7): C.J / C.BEQZ / C.BNEZ (no rd written)
                elif q == 2:
                    if f3 == 0:  # C.SLLI
                        crd = (insn >> 7) & 0x1F
                        if crd != 0:
                            set_r(crd, _eval_shift_imm(get_r(crd), (insn >> 2) & 0x1F, lambda v, s: v << s, _bits_shl))
                    elif f3 == 2:  # C.LWSP
                        crd = (insn >> 7) & 0x1F
                        if audit:
                            check_load(pc, "C.LWSP", get_r(2), _decode_rvc_offset_lwsp(insn))
                        set_r(crd, _REG_UNKNOWN)
                    elif f3 == 4:
                        bit12 = (insn >> 12) & 1
                        crd = (insn >> 7) & 0x1F
                        crs2 = (insn >> 2) & 0x1F
                        if bit12 == 0:
                            if crs2 != 0 and crd != 0:  # C.MV
                                set_r(crd, get_r(crs2))
                        else:
                            if crs2 == 0 and crd != 0:  # C.JALR
                                set_r(1, _REG_UNKNOWN)
                            elif crs2 != 0 and crd != 0:  # C.ADD
                                set_r(crd, _eval_add_regs(crd, crs2, get_r(crd), get_r(crs2)))
                    elif f3 == 6:  # C.SWSP
                        crs2 = (insn >> 2) & 0x1F
                        if audit:
                            check_store(pc, "C.SWSP", get_r(2), _decode_rvc_offset_swsp(insn), get_r(crs2))

        return regs, local_wfi

    # Phase 2: Iterative CFG fixed-point worklist propagation.
    in_states: List[Optional[Dict[int, _RegVal]]] = [None] * n_blocks
    worklist: Deque[int] = deque()
    in_queue: List[bool] = [False] * n_blocks

    def enqueue(bb: int) -> None:
        if not in_queue[bb]:
            in_queue[bb] = True
            worklist.append(bb)

    def merge_into(dst: int, outgoing: Dict[int, _RegVal]) -> None:
        cur = in_states[dst]
        if cur is None:
            in_states[dst] = dict(outgoing)
            enqueue(dst)
            return
        changed = False
        for r in list(cur.keys()):
            ov = cur[r]
            nv = outgoing.get(r, _REG_UNKNOWN)
            jv = _join_val(ov, nv)
            if jv != ov:
                if jv == _REG_UNKNOWN:
                    del cur[r]
                else:
                    cur[r] = jv
                changed = True
        for r, nv in outgoing.items():
            if r not in cur:
                jv = _join_val(_REG_UNKNOWN, nv)
                if jv != _REG_UNKNOWN:
                    cur[r] = jv
                    changed = True
        if changed:
            enqueue(dst)

    # Seed all CFG entry / zero-in-degree blocks with all-unknown register state.
    for bb in range(n_blocks):
        if in_degree[bb] == 0:
            in_states[bb] = {}
            enqueue(bb)

    def drain_worklist() -> None:
        while worklist:
            bb = worklist.popleft()
            in_queue[bb] = False
            st = in_states[bb]
            if st is None:
                continue
            out_state, _ = execute_block(bb, st, audit=False)
            succs = bb_succs[bb]
            if not succs:
                continue
            callee_saved_out: Optional[Dict[int, _RegVal]] = None
            for dst, is_call_fallthrough in succs:
                if is_call_fallthrough:
                    if callee_saved_out is None:
                        callee_saved_out = {r: v for r, v in out_state.items() if r in _CALLEE_SAVED_REGS}
                    merge_into(dst, callee_saved_out)
                else:
                    merge_into(dst, out_state)

    drain_worklist()

    # Guarantee 100% coverage of unreachable cycles (e.g., indirectly called loop-at-entry functions).
    for bb in range(n_blocks):
        if in_states[bb] is None:
            in_states[bb] = {}
            enqueue(bb)
            drain_worklist()

    # Phase 3: Single deterministic audit pass over every basic block in address order.
    wfi_count = 0
    for bb in range(n_blocks):
        st = in_states[bb]
        _, local_wfi = execute_block(bb, st if st is not None else {}, audit=True)
        wfi_count += local_wfi

    for _orig_idx, (opc, mnem, oval, kind, flags_pair) in origin_records.items():
        found_fatal, saw_rrc_safe_write = flags_pair
        if not found_fatal:
            if kind == "rrc":
                note = "write-only RRC_CR SW (0 loads, 0 0xF0)" if saw_rrc_safe_write else f"constant {mnem} (no load/store)"
                add_warning(f"  {region_name} @ 0x{opc:08x}: {mnem} 0x{oval:08x} [{note}]")
            elif kind == "evc":
                add_warning(
                    f"  {region_name} @ 0x{opc:08x}: {mnem} 0x{oval:08x} [constant/non-write ref to {evc_range[2]}]"
                )
            elif kind == "owc":
                add_warning(
                    f"  {region_name} @ 0x{opc:08x}: {mnem} 0x{oval:08x} [constant/non-write ref to {owc_range[2]}]"
                )

    return wfi_count


def audit_elf_safety(
    segs: List[ElfSegment],
    sections: List[ElfSection],
    mode: str,
    max_addr: int = RRAM_HARD_MAX_ADDR,
    e_entry: Optional[int] = None,
) -> Tuple[int, List[str], List[str]]:
    """Audit executable (.text / .sram_hot / PF_X PT_LOAD), segments, and data sections for Baochip-1x hazards.

    Returns `(wfi_count, fatal_errors, literal_warnings)`:
    - `fatal_errors` are NEVER suppressible (F-21 / SCB-01 / BLEP-002 / BLEP-003):
      1. Stripped ELFs lacking section headers (fail-closed) or uncovered `SHT_PROGBITS | SHF_ALLOC` sections.
      2. Any `PT_LOAD` segment (`p_paddr`/`p_vaddr` + `p_memsz`) or allocated section touching `< 0x6006_0000`
         (boot0/boot1), `>= max_addr` / `>= 0x603B_0000` (persisted Vault/OWC/ACL/Slots/IFR), or RAM outside
         `SRAM (0x6100_0000..=0x6120_0000)` / `IFRAM0 (0x5000_0000..=0x5001_F000)` / `IFRAM1 (0x5002_0000..=0x5004_0000)`.
      3. Any `WFI` (`0x1050_0073`) instruction in any executable section or `PF_X` segment.
      4. `LUI` / `AUIPC` + basic-block constant-propagated references targeting:
         - `RRC` (`0x4000_0000..0x4000_FFFF`): ANY LOAD/AMO, ANY STORE to `0x0F0..0x0F3` (`RRC_AR`),
           or ANY STORE to any RRC offset other than strictly `0x000` (`RRC_CR = 0x4000_0000`).
         - `EVC` (`0x4004_4000..0x4004_4FFF`): ANY LOAD/STORE/AMO.
         - `boot0`/`boot1` (`0x6000_0000..0x6005_FFFF`) or `OWC/ACL/Slots/IFR` (`0x603D_A000..0x6040_03FF`): ANY STORE/AMO.
         - `BIO-BDMA` (`0x5012_4000..0x5012_4FFF`): ANY LOAD/AMO to write-only SFRs (`BLEP-003`), or
           ANY STORE/AMO to `SFR_CONFIG` (`0x5012_4008`) with known constant value having bit 6 (`0x40`) or bit 7 (`0x80`) set (`BLEP-002`).
    - `literal_warnings` (suppressible via `--allow-literal-warnings`):
      - Non-load/store `LUI`/`AUIPC` constants (e.g., `1 << 30` Vec capacity checks, bounds-guard comparisons).
      - Write-only `SW` strictly to `RRC_CR` (`0x4000_0000`, e.g., `HardwareRram::commit_word32_icache`).
      - 32-bit aligned constants in non-executable `.rodata`/`.data` sections falling in forbidden ranges.
    """
    rrc_range = (0x40000000, 0x40010000, "RRC (RRC_CR read bricks chip; 0xF0 wipes all RRAM)")
    evc_range = (0x40044000, 0x40045000, "EVC (tamper/OWC event routing)")
    owc_range = (0x603DA000, 0x60400400, "RRAM OWC/ACL/Slots/IFR")
    forbidden_mmio_and_owc = [rrc_range, evc_range, owc_range]

    effective_max_rram = min(max_addr, RRAM_HARD_MAX_ADDR)
    fatal_errors: List[str] = []
    literal_warnings: List[str] = []
    wfi_count = 0

    # HIGH-2 / W37-S2-LOW-01: Fail-closed if section headers are stripped or lack SHF_ALLOC sections.
    if not any(s.sh_flags & SHF_ALLOC for s in sections):
        fatal_errors.append(
            f"  Stripped ELF (no SHT_PROGBITS|SHF_ALLOC section headers found in {mode} mode): fail-closed audit requires allocated section headers"
        )

    # 1. Hard PT_LOAD segment bounds check (paddr + p_filesz AND vaddr + p_memsz).
    packed_segs: List[ElfSegment] = [s for s in segs if s.p_filesz > 0]
    for seg_idx, seg in enumerate(segs):
        paddr, vaddr, p_filesz, p_memsz = seg.p_paddr, seg.p_vaddr, seg.p_filesz, seg.p_memsz
        if p_memsz < p_filesz:
            fatal_errors.append(
                f"  PT_LOAD[{seg_idx}] has p_memsz (0x{p_memsz:x}) < p_filesz (0x{p_filesz:x})"
            )

        vend = vaddr + p_memsz
        if vend > 0x100000000:
            fatal_errors.append(f"  PT_LOAD[{seg_idx}] vaddr [0x{vaddr:08x}..0x{vend:x}) wraps 32-bit address space")
        else:
            if 0x60000000 <= vaddr < BAREMETAL_START or (vaddr < 0x60000000 < vend):
                fatal_errors.append(
                    f"  PT_LOAD[{seg_idx}] vaddr [0x{vaddr:08x}..0x{vend:08x}) overlaps forbidden boot0/boot1 (< 0x6006_0000)"
                )
            if 0x60000000 <= vaddr < 0x61000000 and (vaddr >= RRAM_HARD_MAX_ADDR or vend > RRAM_HARD_MAX_ADDR):
                fatal_errors.append(
                    f"  PT_LOAD[{seg_idx}] vaddr [0x{vaddr:08x}..0x{vend:08x}) overlaps persisted Vault/OWC (>= 0x{RRAM_HARD_MAX_ADDR:08x})"
                )
            if p_memsz > 0:
                if mode == "rram-uf2":
                    if not (
                        _is_valid_rram_range(vaddr, vend, effective_max_rram) or _is_valid_ram_range(vaddr, vend)
                    ):
                        fatal_errors.append(
                            f"  PT_LOAD[{seg_idx}] vaddr [0x{vaddr:08x}..0x{vend:08x}) outside valid RRAM "
                            f"[0x{CODE_BASE_RRAM:08x}..0x{effective_max_rram:08x}], SRAM [0x{SRAM_BASE:08x}..0x{SRAM_END:08x}], "
                            f"or IFRAM0/IFRAM1"
                        )
                else:  # sram-bin
                    if not _is_valid_ram_range(vaddr, vend):
                        fatal_errors.append(
                            f"  PT_LOAD[{seg_idx}] vaddr [0x{vaddr:08x}..0x{vend:08x}) outside valid SRAM "
                            f"[0x{SRAM_BASE:08x}..0x{SRAM_END:08x}] or IFRAM0/IFRAM1"
                        )

        if p_filesz > 0:
            pend = paddr + p_filesz
            if 0x60000000 <= paddr < BAREMETAL_START or (paddr < 0x60000000 < pend):
                fatal_errors.append(
                    f"  PT_LOAD[{seg_idx}] paddr [0x{paddr:08x}..0x{pend:08x}) overlaps forbidden boot0/boot1 (< 0x6006_0000)"
                )
            if 0x60000000 <= paddr < 0x61000000 and (paddr >= RRAM_HARD_MAX_ADDR or pend > RRAM_HARD_MAX_ADDR):
                fatal_errors.append(
                    f"  PT_LOAD[{seg_idx}] paddr [0x{paddr:08x}..0x{pend:08x}) overlaps persisted Vault/OWC (>= 0x{RRAM_HARD_MAX_ADDR:08x})"
                )
            if mode == "rram-uf2":
                if not _is_valid_rram_range(paddr, pend, effective_max_rram):
                    fatal_errors.append(
                        f"  PT_LOAD[{seg_idx}] paddr [0x{paddr:08x}..0x{pend:08x}) outside allowed RRAM "
                        f"[0x{CODE_BASE_RRAM:08x}..0x{effective_max_rram:08x})"
                    )
            else:  # sram-bin
                if not (SRAM_BASE <= paddr and pend <= SRAM_END):
                    fatal_errors.append(
                        f"  PT_LOAD[{seg_idx}] paddr [0x{paddr:08x}..0x{pend:08x}) outside SRAM "
                        f"[0x{SRAM_BASE:08x}..0x{SRAM_END:08x})"
                    )

    # 2. Section bounds, SHF_ALLOC -> PT_LOAD coverage (MED-5), and executable/data audits.
    exec_sections: List[ElfSection] = []
    for sec in sections:
        name, flags, base_addr, data = sec.name, sec.sh_flags, sec.sh_addr, sec.data
        if (flags & SHF_ALLOC) == 0:
            continue
        sec_end = base_addr + len(data)
        if 0x60000000 <= base_addr < BAREMETAL_START:
            fatal_errors.append(
                f"  section {name} [0x{base_addr:08x}..0x{sec_end:08x}) placed in forbidden boot0/boot1 (< 0x6006_0000)"
            )
        if 0x60000000 <= base_addr < 0x61000000 and (base_addr >= RRAM_HARD_MAX_ADDR or sec_end > RRAM_HARD_MAX_ADDR):
            fatal_errors.append(
                f"  section {name} [0x{base_addr:08x}..0x{sec_end:08x}) exceeds hard Vault ceiling 0x{RRAM_HARD_MAX_ADDR:08x}"
            )
        if mode == "rram-uf2":
            if not (_is_valid_rram_range(base_addr, sec_end, effective_max_rram) or _is_valid_ram_range(base_addr, sec_end)):
                fatal_errors.append(
                    f"  section {name} [0x{base_addr:08x}..0x{sec_end:08x}) outside valid RRAM/SRAM/IFRAM regions"
                )
        else:
            if not _is_valid_ram_range(base_addr, sec_end):
                fatal_errors.append(
                    f"  section {name} [0x{base_addr:08x}..0x{sec_end:08x}) outside valid SRAM/IFRAM regions"
                )

        # MED-5: Every non-empty SHT_PROGBITS | SHF_ALLOC section (including .sram_hot and .data)
        # must be covered by a packed PT_LOAD segment in the allowed load window.
        covered_by_packed = False
        for seg in packed_segs:
            if (
                seg.p_vaddr <= sec.sh_addr
                and sec_end <= seg.p_vaddr + seg.p_filesz
                and seg.p_offset <= sec.sh_offset
                and sec.sh_offset + sec.sh_size <= seg.p_offset + seg.p_filesz
                and (sec.sh_addr - seg.p_vaddr) == (sec.sh_offset - seg.p_offset)
            ):
                seg_pend = seg.p_paddr + seg.p_filesz
                if mode == "rram-uf2":
                    if _is_valid_rram_range(seg.p_paddr, seg_pend, effective_max_rram):
                        covered_by_packed = True
                        break
                else:
                    if SRAM_BASE <= seg.p_paddr and seg_pend <= SRAM_END:
                        covered_by_packed = True
                        break
        if not covered_by_packed:
            fatal_errors.append(
                f"  section {name} (SHT_PROGBITS|SHF_ALLOC, vaddr=0x{base_addr:08x}, size=0x{sec.sh_size:x}) "
                f"is NOT covered by a packed PT_LOAD segment in allowed load range"
            )

        if flags & SHF_EXECINSTR:
            exec_sections.append(sec)
            wfi_count += _audit_exec_region(name, base_addr, data, fatal_errors, literal_warnings)
        else:
            for off in range(0, len(data) - 3, 4):
                word = struct.unpack_from("<I", data, off)[0]
                for lo, hi, desc in forbidden_mmio_and_owc:
                    if lo <= word < hi:
                        literal_warnings.append(
                            f"  {name} @ 0x{base_addr + off:08x}: literal 0x{word:08x} in forbidden {desc}"
                        )

    # HIGH-2: Also scan every PT_LOAD segment with PF_X for any byte sub-ranges not covered by SHF_EXECINSTR sections.
    scanned_exec_ranges: List[Tuple[int, int]] = [(s.sh_addr, s.sh_addr + len(s.data)) for s in exec_sections]
    for seg_idx, seg in enumerate(packed_segs):
        if (seg.p_flags & PF_X) == 0:
            continue
        seg_off_lo = seg.p_offset
        seg_off_hi = seg.p_offset + seg.p_filesz
        covered_ranges = [
            (s.sh_offset, s.sh_offset + s.sh_size)
            for s in exec_sections
            if (s.sh_addr - seg.p_vaddr) == (s.sh_offset - seg.p_offset)
        ]
        for u_lo, u_hi in _subtract_intervals(seg_off_lo, seg_off_hi, covered_ranges):
            if u_hi - u_lo < 2:
                continue
            rel = u_lo - seg_off_lo
            sub_vaddr = seg.p_vaddr + rel
            sub_data = seg.data[rel : rel + (u_hi - u_lo)]
            scanned_exec_ranges.append((sub_vaddr, sub_vaddr + len(sub_data)))
            wfi_count += _audit_exec_region(
                f"PT_LOAD[{seg_idx}]@0x{sub_vaddr:08x}", sub_vaddr, sub_data, fatal_errors, literal_warnings
            )

    # W37-S2-LOW-01 / LOW-6: Verify ELF entry point is 2-byte aligned and fits inside a scanned executable region.
    if e_entry is not None and (
        (e_entry & 1) != 0
        or not any(lo <= e_entry and e_entry + 2 <= hi for lo, hi in scanned_exec_ranges)
    ):
        fatal_errors.append(
            f"  ELF entry point 0x{e_entry:08x} is unaligned or does not fall inside any scanned executable region"
        )

    return wfi_count, fatal_errors, literal_warnings


# ---------------------------------------------------------------------------
# Baochip-1x Signature Block & UF2 Builder / Verifier
# ---------------------------------------------------------------------------
def make_jal_x0(offset: int) -> bytes:
    if offset % 2 != 0 or not (-(1 << 20) <= offset < (1 << 20)):
        raise ValueError(f"JAL offset out of range: {offset}")
    imm = offset & 0x1FFFFF
    instr = (
        (((imm >> 20) & 1) << 31)
        | (((imm >> 1) & 0x3FF) << 21)
        | (((imm >> 11) & 1) << 20)
        | (((imm >> 12) & 0xFF) << 12)
        | 0x6F
    )
    return struct.pack("<I", instr)


def build_sigblock(
    code_bin: bytes,
    sign: bool = True,
    anti_rollback: int = DEFAULT_ANTI_ROLLBACK,
    function_code: int = FUNC_BAREMETAL,
) -> bytes:
    """Build the 768-byte Baochip-1x `SignatureInFlash` header + padding."""
    if not (DEFAULT_ANTI_ROLLBACK <= anti_rollback <= 0xFFFFFFFF):
        raise ValueError(
            f"anti_rollback ({anti_rollback}) out of range [{DEFAULT_ANTI_ROLLBACK}..0xFFFFFFFF]"
        )
    signed_len = (SIGBLOCK_LEN - UNSIGNED_LEN) + len(code_bin)

    sealed = bytearray()
    sealed += struct.pack("<I", SIG_VERSION)
    sealed += struct.pack("<II", MAGIC_WORD0, MAGIC_WORD1)
    sealed += struct.pack("<I", signed_len)
    sealed += struct.pack("<I", function_code)
    sealed += struct.pack("<I", anti_rollback)
    sealed += bytes(16)  # min_semver
    sealed += bytes(16)  # semver
    for pk, tag in PUBKEY_SLOTS:
        assert len(pk) == 32 and len(tag) == 4
        sealed += pk + tag
    sealed += bytes(20)  # toolchain
    sealed += struct.pack("<I", 0)  # corrected_version = 0 (compat with old & new boot1)
    sealed += struct.pack("<I", 0)  # pq_enabled = 0
    sealed += bytes(4 * 36)  # pubkeys_pq[4] = zeros

    assert len(sealed) == 372, f"Expected SealedFields=372 B, got {len(sealed)}"
    padding_len = SIGBLOCK_LEN - UNSIGNED_LEN - len(sealed)
    assert padding_len == 264, f"Expected PADDING_LEN=264 B, got {padding_len}"
    protected = bytes(sealed) + bytes(padding_len) + code_bin
    assert len(protected) == signed_len

    if sign:
        seed = extract_dev_seed()
        signature = ed25519ph_sign(seed, protected)
        if not ed25519ph_verify(DEV_PUB, protected, signature):
            raise RuntimeError("INTERNAL ERROR: self-verification of Ed25519ph signature failed!")
    else:
        signature = bytes(64)

    jal = make_jal_x0(SIGBLOCK_LEN)
    header = jal + signature + struct.pack("<I", 0) + bytes(60) + bytes(sealed) + bytes(padding_len)
    assert len(header) == SIGBLOCK_LEN
    return header


def pack_uf2(
    image: bytes,
    base_addr: int,
    family_id: int = BAOCHIP_1X_UF2_FAMILY,
    max_addr: int = RRAM_HARD_MAX_ADDR,
) -> bytes:
    """Pack raw image bytes into 512-byte UF2 blocks with hard RRAM bounds checks."""
    if len(image) == 0:
        raise ValueError("Cannot pack empty image into UF2")
    if max_addr > RRAM_HARD_MAX_ADDR:
        raise ValueError(
            f"ANTI-BRICK VIOLATION: max_addr 0x{max_addr:08x} exceeds hard limit 0x{RRAM_HARD_MAX_ADDR:08x}"
        )
    if base_addr < BAREMETAL_START or base_addr + len(image) > max_addr:
        raise ValueError(
            f"ANTI-BRICK VIOLATION: UF2 range [0x{base_addr:08x}..0x{base_addr + len(image):08x}) "
            f"outside safe RRAM [0x{BAREMETAL_START:08x}..0x{max_addr:08x})"
        )

    nblocks = (len(image) + UF2_PAYLOAD_SIZE - 1) // UF2_PAYLOAD_SIZE
    out = bytearray()
    zero_pad = bytes(512 - 32 - UF2_PAYLOAD_SIZE - 4)
    for i in range(nblocks):
        off = i * UF2_PAYLOAD_SIZE
        chunk = image[off : off + UF2_PAYLOAD_SIZE]
        if len(chunk) < UF2_PAYLOAD_SIZE:
            chunk += bytes(UF2_PAYLOAD_SIZE - len(chunk))
        addr = base_addr + off
        if addr < BAREMETAL_START or addr + UF2_PAYLOAD_SIZE > max_addr:
            raise ValueError(
                f"ANTI-BRICK VIOLATION: UF2 block {i} [0x{addr:08x}..0x{addr + UF2_PAYLOAD_SIZE:08x}) "
                f"outside safe RRAM [0x{BAREMETAL_START:08x}..0x{max_addr:08x})"
            )
        out += struct.pack(
            "<IIIIIIII",
            UF2_MAGIC_START0,
            UF2_MAGIC_START1,
            UF2_FLAG_FAMILY_ID_PRESENT,
            addr,
            UF2_PAYLOAD_SIZE,
            i,
            nblocks,
            family_id,
        )
        out += chunk
        out += zero_pad
        out += struct.pack("<I", UF2_MAGIC_END)
    return bytes(out)


def verify_uf2(uf2_path: Path, max_addr: int = RRAM_HARD_MAX_ADDR) -> None:
    """Independently inspect and cryptographically verify a Baochip-1x UF2 image."""
    if max_addr > RRAM_HARD_MAX_ADDR:
        raise ValueError(f"max_addr 0x{max_addr:08x} exceeds hard limit 0x{RRAM_HARD_MAX_ADDR:08x}")
    if max_addr <= CODE_BASE_RRAM:
        raise ValueError(f"max_addr 0x{max_addr:08x} must exceed CODE_BASE_RRAM 0x{CODE_BASE_RRAM:08x}")
    raw = uf2_path.read_bytes()
    if len(raw) == 0 or len(raw) % 512 != 0:
        raise ValueError(f"{uf2_path}: UF2 size {len(raw)} is not a positive multiple of 512")

    nblocks = len(raw) // 512
    image = bytearray()
    prev_end: Optional[int] = None
    first_addr: Optional[int] = None
    seen_block_nos: Set[int] = set()
    seen_addrs: Set[int] = set()
    expected_block_pad = bytes(476 - UF2_PAYLOAD_SIZE)

    for idx in range(nblocks):
        blk = raw[idx * 512 : (idx + 1) * 512]
        m0, m1, flags, addr, psize, bno, nblk, fid = struct.unpack_from("<IIIIIIII", blk, 0)
        mend = struct.unpack_from("<I", blk, 508)[0]
        if m0 != UF2_MAGIC_START0 or m1 != UF2_MAGIC_START1 or mend != UF2_MAGIC_END:
            raise ValueError(f"block {idx}: bad UF2 magic (m0=0x{m0:08x}, m1=0x{m1:08x}, mend=0x{mend:08x})")
        if flags != UF2_FLAG_FAMILY_ID_PRESENT:
            raise ValueError(
                f"block {idx}: unexpected flags 0x{flags:08x} (expected 0x{UF2_FLAG_FAMILY_ID_PRESENT:08x})"
            )
        if fid != BAOCHIP_1X_UF2_FAMILY:
            raise ValueError(f"block {idx}: wrong family_id 0x{fid:08x} (expected 0x{BAOCHIP_1X_UF2_FAMILY:08x})")
        if nblk == 0 or nblk != nblocks:
            raise ValueError(
                f"block {idx}: num_blocks mismatch ({nblk} != file block count {nblocks}; "
                f"truncated or trailing data after num_blocks * 512)"
            )
        if bno in seen_block_nos:
            raise ValueError(f"block {idx}: duplicate block_no {bno}")
        if bno != idx:
            raise ValueError(f"block {idx}: non-monotonic/out-of-sequence block_no {bno} (expected {idx})")
        seen_block_nos.add(bno)
        if psize != UF2_PAYLOAD_SIZE:
            raise ValueError(f"block {idx}: unexpected payload size {psize} (expected {UF2_PAYLOAD_SIZE})")
        if blk[32 + psize : 508] != expected_block_pad:
            raise ValueError(f"block {idx}: non-zero trailing padding in UF2 block data[{psize}..476]")
        end_addr = addr + psize
        if end_addr > 0x100000000 or addr < BAREMETAL_START or end_addr > max_addr:
            raise ValueError(
                f"ANTI-BRICK VIOLATION: block {idx} [0x{addr:08x}..0x{end_addr:08x}) "
                f"outside [0x{BAREMETAL_START:08x}..0x{max_addr:08x})"
            )
        if addr in seen_addrs:
            raise ValueError(f"block {idx}: duplicate block address 0x{addr:08x}")
        if prev_end is not None:
            if addr < prev_end:
                raise ValueError(
                    f"block {idx}: overlapping payload range 0x{addr:08x} < previous end 0x{prev_end:08x}"
                )
            if addr > prev_end:
                raise ValueError(f"block {idx}: non-contiguous address 0x{addr:08x} (expected 0x{prev_end:08x})")
        seen_addrs.add(addr)
        if first_addr is None:
            first_addr = addr
        prev_end = end_addr
        image.extend(blk[32 : 32 + psize])

    if first_addr != BAREMETAL_START:
        raise ValueError(f"UF2 must start at 0x{BAREMETAL_START:08x}, got 0x{first_addr or 0:08x}")
    if len(image) < SIGBLOCK_LEN + 0x104:
        raise ValueError(f"UF2 image too short ({len(image)} B) for sigblock + dual-entry header")

    jal = struct.unpack_from("<I", image, 0)[0]
    sig = bytes(image[4:68])
    aad_len = struct.unpack_from("<I", image, 68)[0]
    aad_bytes = bytes(image[72:UNSIGNED_LEN])
    ver, mw0, mw1, signed_len, fcode, arb = struct.unpack_from("<IIIIII", image, UNSIGNED_LEN)
    pubkeys_raw = bytes(image[0xBC:0x14C])
    expected_pubkeys_raw = b"".join(pk + tag for pk, tag in PUBKEY_SLOTS)
    corrected_version, pq_enabled = struct.unpack_from("<II", image, 0x160)
    pq_and_pad = bytes(image[0x168:SIGBLOCK_LEN])

    if jal != struct.unpack("<I", make_jal_x0(SIGBLOCK_LEN))[0]:
        raise ValueError(f"Unexpected JAL instruction at +0x000: 0x{jal:08x}")
    if ver != SIG_VERSION or mw0 != MAGIC_WORD0 or mw1 != MAGIC_WORD1:
        raise ValueError(f"Bad sigblock version/magic: ver=0x{ver:x} magic={mw0:08x}/{mw1:08x}")
    if aad_len != 0:
        raise ValueError(f"Expected aad_len=0 (Ed25519ph), got {aad_len}")
    if any(aad_bytes):
        raise ValueError("Non-zero bytes in unsigned sigblock AAD field [0x48..0x84) when aad_len == 0")
    if fcode != FUNC_BAREMETAL:
        raise ValueError(f"Unexpected function_code {fcode} (expected FUNC_BAREMETAL={FUNC_BAREMETAL})")
    if arb < DEFAULT_ANTI_ROLLBACK:
        raise ValueError(f"anti_rollback ({arb}) is below minimum DEFAULT_ANTI_ROLLBACK ({DEFAULT_ANTI_ROLLBACK})")
    if corrected_version != 0:
        raise ValueError(f"Unexpected corrected_version 0x{corrected_version:08x} (expected 0)")
    if pq_enabled != 0:
        raise ValueError(f"Unexpected pq_enabled {pq_enabled} (expected 0)")
    if any(pq_and_pad):
        raise ValueError("Non-zero bytes in sigblock pubkeys_pq/padding [0x168..0x300) when pq_enabled == 0")
    if pubkeys_raw != expected_pubkeys_raw:
        raise ValueError("Sigblock PUBKEY_SLOTS do not match canonical Baochip-1x keys")
    if signed_len < (SIGBLOCK_LEN - UNSIGNED_LEN) + 0x104:
        raise ValueError(f"signed_len ({signed_len}) too short to cover sigblock + dual-entry header")
    signed_end = UNSIGNED_LEN + signed_len
    if signed_end > len(image):
        raise ValueError(f"signed_len ({signed_len}) exceeds UF2 payload ({len(image) - UNSIGNED_LEN})")
    if BAREMETAL_START + signed_end > max_addr:
        raise ValueError(
            f"ANTI-BRICK VIOLATION: sigblock signed_len reaches OOB address "
            f"0x{BAREMETAL_START + signed_end:08x} > max_addr 0x{max_addr:08x}"
        )
    trailing_payload = image[signed_end:]
    if len(trailing_payload) >= UF2_PAYLOAD_SIZE:
        raise ValueError(
            f"Unauthenticated trailing UF2 block(s) after signed_len ({len(trailing_payload)} trailing bytes)"
        )
    if any(trailing_payload):
        raise ValueError(
            f"Non-zero unauthenticated trailing bytes ({len(trailing_payload)} B) after signed_len in final UF2 block"
        )

    protected = bytes(image[UNSIGNED_LEN:signed_end])
    sig_ok = ed25519ph_verify(DEV_PUB, protected, sig)

    entry_word = struct.unpack_from("<I", image, SIGBLOCK_LEN)[0]
    start_word = struct.unpack_from("<I", image, 0x400)[0]
    expected_entry_trampoline = struct.unpack("<I", make_jal_x0(0x100))[0]
    if entry_word != expected_entry_trampoline:
        raise ValueError(
            f"Unexpected legacy trampoline at +0x300: 0x{entry_word:08x} "
            f"(expected JAL x0, +0x100 = 0x{expected_entry_trampoline:08x})"
        )
    if (start_word & 0xFFFF) in (0x0000, 0xFFFF) or start_word in (0x00000000, 0xFFFFFFFF):
        raise ValueError(f"Invalid/uninitialized _start instruction at +0x400: 0x{start_word:08x}")
    if start_word == 0x10500073:
        raise ValueError(f"Forbidden WFI instruction at _start (+0x400): 0x{start_word:08x}")
    if not sig_ok:
        raise ValueError("Ed25519ph signature verification FAILED against Baochip dev key!")

    print(f"UF2 VERIFY OK: {uf2_path}")
    print(f"  Blocks:         {nblocks} ({len(raw)} bytes)")
    print(f"  Family ID:      0x{BAOCHIP_1X_UF2_FAMILY:08x}")
    print(f"  Address range:  0x{first_addr:08x} .. 0x{prev_end:08x} (strictly inside safe RRAM)")
    print(f"  Sigblock:       version=0x{ver:x}, magic='yumyBao3', func={fcode}, arb={arb}, signed_len={signed_len}")
    print(f"  Ed25519ph dev:  VALID")
    print(f"  Entry @0x300:   0x{entry_word:08x} (legacy trampoline)")
    print(f"  Start @0x400:   0x{start_word:08x} (boot1 HEADER_LEN jump target)")


def main() -> int:
    ap = argparse.ArgumentParser(description="Baochip-1x ELF32 -> signed UF2 packer & verifier")
    ap.add_argument("input", type=Path, help="Input riscv32imac ELF (or UF2 when --verify is set)")
    ap.add_argument("-o", "--output", type=Path, help="Output .uf2 (or .bin in --mode sram)")
    ap.add_argument(
        "--mode",
        choices=["rram-uf2", "sram-bin"],
        default="rram-uf2",
        help="rram-uf2: signed UF2 @ 0x6006_0000 (default); sram-bin: raw SRAM .bin @ 0x6100_0000",
    )
    ap.add_argument(
        "--max-addr",
        type=lambda s: int(s, 0),
        default=RRAM_HARD_MAX_ADDR,
        help="Maximum allowed RRAM end address (default & hard cap 0x603B0000 to protect persisted Vault; pass e.g. 0x60160000 for tighter Day-1 cap)",
    )
    ap.add_argument("--anti-rollback", type=int, default=DEFAULT_ANTI_ROLLBACK)
    ap.add_argument("--unsigned", action="store_true", help="Emit zero signature (offline inspection only; boot1 REJECTS!)")
    ap.add_argument("--verify", action="store_true", help="Verify an existing .uf2 file instead of packing")
    ap.add_argument(
        "--allow-literal-warnings",
        action="store_true",
        help="Suppress non-load/store constant LUI, write-only RRC_CR SW, and .rodata/.data literal warnings ONLY (NEVER suppresses WFI, RRC_CR loads, RRC_AR 0xF0 self-destruct, EVC/boot0-1/OWC stores, or <0x60060000 / >=0x603B0000 segments)",
    )
    args = ap.parse_args()

    if args.max_addr > RRAM_HARD_MAX_ADDR:
        ap.error(f"--max-addr 0x{args.max_addr:08x} exceeds hard anti-brick/Vault limit 0x{RRAM_HARD_MAX_ADDR:08x}")
    if args.max_addr <= CODE_BASE_RRAM:
        ap.error(f"--max-addr 0x{args.max_addr:08x} must exceed CODE_BASE_RRAM 0x{CODE_BASE_RRAM:08x}")
    if not (DEFAULT_ANTI_ROLLBACK <= args.anti_rollback <= 0xFFFFFFFF):
        ap.error(
            f"--anti-rollback {args.anti_rollback} out of range [{DEFAULT_ANTI_ROLLBACK}..0xFFFFFFFF]"
        )

    if args.verify:
        verify_uf2(args.input, max_addr=args.max_addr)
        return 0

    if not args.output:
        ap.error("-o/--output is required when packing")

    e_entry, segs, sections = parse_elf32(args.input)
    wfi_count, fatal_errors, literal_warnings = audit_elf_safety(
        segs, sections, args.mode, max_addr=args.max_addr, e_entry=e_entry
    )
    if fatal_errors:
        print("FATAL ANTI-BRICK / ERRATA AUDIT FAILURE (cannot be suppressed):", file=sys.stderr)
        for err in fatal_errors:
            print(err, file=sys.stderr)
        return 2
    if literal_warnings:
        print("ANTI-BRICK LITERAL / WRITE-ONLY WARNING (suppressible via --allow-literal-warnings):", file=sys.stderr)
        for w in literal_warnings:
            print(w, file=sys.stderr)
        if not args.allow_literal_warnings:
            return 2

    if args.mode == "sram-bin":
        if e_entry != SRAM_BASE:
            raise ValueError(f"SRAM ELF entry is 0x{e_entry:08x}, expected 0x{SRAM_BASE:08x}")
        code_bin = flatten_segments(segs, SRAM_BASE, SRAM_END)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_bytes(code_bin)
        crc = zlib.crc32(code_bin) & 0xFFFFFFFF
        print(f"Packed SRAM binary: {args.output}")
        print(f"  Load/Entry: 0x{SRAM_BASE:08x}")
        print(f"  Size:       {len(code_bin)} bytes")
        print(f"  CRC-32:     0x{crc:08x}")
        print(
            f"  Audit:      0 fatal hazards ({wfi_count} WFI, 0 OOB, 0 RRC reads/0xF0, 0 BLEP-002/003), "
            f"{len(literal_warnings)} literal warning(s)"
        )
        return 0

    # RRAM UF2 mode
    if e_entry not in (CODE_BASE_RRAM, BOOT1_ENTRY_ADDR):
        raise ValueError(
            f"ELF entry is 0x{e_entry:08x}, expected 0x{CODE_BASE_RRAM:08x} or 0x{BOOT1_ENTRY_ADDR:08x}"
        )
    code_bin = flatten_segments(segs, CODE_BASE_RRAM, args.max_addr)
    if len(code_bin) < 0x104:
        raise ValueError(f"Flattened binary too short ({len(code_bin)} B); missing _start at 0x6006_0400")

    sigblock = build_sigblock(code_bin, sign=not args.unsigned, anti_rollback=args.anti_rollback)
    full_image = sigblock + code_bin
    uf2_bytes = pack_uf2(full_image, BAREMETAL_START, BAOCHIP_1X_UF2_FAMILY, max_addr=args.max_addr)

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(uf2_bytes)

    nblocks = len(uf2_bytes) // 512
    print(f"Packed Baochip-1x UF2: {args.output}")
    print(f"  ELF entry:      0x{e_entry:08x} (trampoline @ 0x{CODE_BASE_RRAM:08x}, _start @ 0x{BOOT1_ENTRY_ADDR:08x})")
    print(f"  Code payload:   {len(code_bin)} bytes (0x{CODE_BASE_RRAM:08x}..0x{CODE_BASE_RRAM + len(code_bin):08x})")
    print(f"  Signed image:   {len(full_image)} bytes (0x{BAREMETAL_START:08x}..0x{BAREMETAL_START + len(full_image):08x})")
    print(f"  UF2 blocks:     {nblocks} blocks ({len(uf2_bytes)} bytes), family=0x{BAOCHIP_1X_UF2_FAMILY:08x}")
    print(f"  Signature:      {'Ed25519ph dev-key (SELF-VERIFIED)' if not args.unsigned else 'UNSIGNED (boot1 will reject!)'}")
    print(
        f"  Anti-brick:     0 fatal hazards ({wfi_count} WFI, 0 OOB, 0 RRC reads/0xF0, 0 BLEP-002/003), "
        f"{len(literal_warnings)} literal warning(s)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
