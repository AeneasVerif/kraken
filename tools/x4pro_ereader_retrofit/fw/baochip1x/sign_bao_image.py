#!/usr/bin/env python3
"""
sign_bao_image.py — Two-Tier `SignatureInFlash` (`768 B` / `0x300`) RFC 8032 §5.1 `Ed25519ph`
                    Image Signer for Baochip-1x Stage-A (`0x6006_0000`) & Stage-B (`0x6006_8000`)

Closes R1-H13, R1-M30, R1-L23r, R2K-H1 (b), R2K-L2 (2)-(4), R1-C03 & R2-M7:
  - Matches upstream `betrusted-io/xous-core` (`libs/bao1x-api/src/signatures.rs` &
    `tools/src/sign_image.rs` `Version::Bao1xV1`) byte-for-byte:
      * `+0x000` (`4 B`)  : `_jal_instruction = 0x3000006F` (`jal x0, +0x300` -> `.text.entry`)
      * `+0x004` (`64 B`) : `signature` = RFC 8032 §5.1 `Ed25519ph` over `image[132 : 132 + signed_len]`
      * `+0x044` (`4 B`)  : `aad_len = 0` (pure `Ed25519ph`)
      * `+0x048` (`60 B`) : `aad` (60 zero bytes)
      * `+0x084` (`220 B`): `sealed_data`:
          - `+0x084` (`4 B`)  : `version = 0x00000100` (`BAOCHIP_SIG_VERSION`)
          - `+0x088` (`8 B`)  : `magic = [0x79756D79, 0x42616F33]` (`"yumy"`, `"Bao3"`)
          - `+0x090` (`4 B`)  : `signed_len = len(image) - 132`
          - `+0x094` (`4 B`)  : `function_code` (`Loader = 4` for Stage-A, `App = 0x10_0000` for Stage-B)
          - `+0x098` (`4 B`)  : `anti_rollback`
          - `+0x09C` (`16 B`) : `min_semver`
          - `+0x0AC` (`16 B`) : `semver`
          - `+0x0BC` (`144 B`): `pubkeys[4]` (`pubkeys[0] = { embed_pubkey, b"x4p1" }`, `pubkeys[1..3] = 0`)
          - `+0x14C` (`20 B`) : `toolchain`
      * `+0x160..+0x2FF` (`416 B`): zero padding (`PADDING_LEN = 768 - 352 = 416`)
  - Supports two-hop trust separation (`--signing-key-file` vs `--embed-pubkey-file` + `--embed-pubkey-tag`):
      * Stage-A (`--function-code loader` = 4): `--signing-key-file` signs outer `signature[64]`
        (using upstream `xous-core` `boot1` Slot 3 developer key `1c9beae3...58bb` for stock
        Baochip-1x engineering bring-up, or Baochip OEM countersigning key for production), while
        `--embed-pubkey-file` embeds the project HSM public key (`3d595cf7...4d8f`, tag `"x4p1"`)
        into `Stage-A.sealed_data.pubkeys[0]` (`pubkeys[1..3]` zeroed).
      * Stage-B (`--function-code app` = 0x100000 / `updated-app` = 0x100001): signed by the project
        HSM key (`3d595cf7...4d8f`).
  - Hard Security Guards:
      * Unconditionally bans RFC 8032 §7.1 Test-1 (`9d61b19d...` / `d75a9801...`) & small-order points!
      * Unconditionally forbids `"dev "` tag or `developer::PUB` (`1c9beae3...58bb`) from EVER being
        embedded into `sealed_data.pubkeys[0..3]` on ANY image, or from signing Stage-B!
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Tuple

# =========================================================================
# 1. Pure-Python RFC 8032 Ed25519 & §5.1 Ed25519ph (`dom2(1, "")` + SHA-512)
# =========================================================================

_P = (1 << 255) - 19
_L = (1 << 252) + 27742317777372353535851937790883648493
_D = (-121665 * pow(121666, _P - 2, _P)) % _P
_I = pow(2, (_P - 1) // 4, _P)  # sqrt(-1) mod P

DOM2_ED25519PH_EMPTY = b"SigEd25519 no Ed25519 collisions\x01\x00"
assert len(DOM2_ED25519PH_EMPTY) == 34


def _xrecover(y: int) -> int:
    xx = (y * y - 1) * pow(_D * y * y + 1, _P - 2, _P) % _P
    x = pow(xx, (_P + 3) // 8, _P)
    if (x * x - xx) % _P != 0:
        x = (x * _I) % _P
    if (x * x - xx) % _P != 0:
        raise ValueError("No square root exists on Ed25519 curve")
    if x % 2 != 0:
        x = _P - x
    return x


_BY = (4 * pow(5, _P - 2, _P)) % _P
_BX = _xrecover(_BY)
_B: Tuple[int, int, int, int] = (_BX, _BY, 1, (_BX * _BY) % _P)
_ID: Tuple[int, int, int, int] = (0, 1, 1, 0)


def _point_add(
    p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]
) -> Tuple[int, int, int, int]:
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
    return (
        (e * f) % _P,
        (g * h) % _P,
        (f * g) % _P,
        (e * h) % _P,
    )


def _scalar_mult(s: int, pt: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    q = _ID
    addend = pt
    k = s
    while k > 0:
        if k & 1:
            q = _point_add(q, addend)
        addend = _point_add(addend, addend)
        k >>= 1
    return q


def _encode_point(pt: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = pt
    zi = pow(z, _P - 2, _P)
    ax = (x * zi) % _P
    ay = (y * zi) % _P
    enc = ay | ((ax & 1) << 255)
    return enc.to_bytes(32, "little")


def _decode_point(b: bytes) -> Tuple[int, int, int, int]:
    if len(b) != 32:
        raise ValueError("Encoded point must be 32 bytes")
    enc = int.from_bytes(b, "little")
    sign = (enc >> 255) & 1
    y = enc & ((1 << 255) - 1)
    if y >= _P:
        raise ValueError("Non-canonical y coordinate")
    xx = (y * y - 1) * pow(_D * y * y + 1, _P - 2, _P) % _P
    x = pow(xx, (_P + 3) // 8, _P)
    if (x * x - xx) % _P != 0:
        x = (x * _I) % _P
    if (x * x - xx) % _P != 0:
        raise ValueError("Point not on Ed25519 curve")
    if x == 0 and sign == 1:
        raise ValueError("RFC 8032 non-canonical x=0 with sign=1")
    if (x & 1) != sign:
        x = _P - x
    return (x, y, 1, (x * y) % _P)


def _expand_seed(seed: bytes) -> Tuple[int, bytes]:
    if len(seed) != 32:
        raise ValueError(f"Ed25519 seed must be 32 bytes, got {len(seed)}")
    h = hashlib.sha512(seed).digest()
    a_bytes = bytearray(h[:32])
    a_bytes[0] &= 248
    a_bytes[31] &= 127
    a_bytes[31] |= 64
    a = int.from_bytes(a_bytes, "little")
    return a, h[32:]


def ed25519_derive_pubkey(seed: bytes) -> bytes:
    a, _ = _expand_seed(seed)
    return _encode_point(_scalar_mult(a, _B))


def ed25519_is_small_order(pt_bytes: bytes) -> bool:
    if len(pt_bytes) != 32:
        return True
    if pt_bytes == (b"\x01" + b"\x00" * 31):
        return True
    try:
        pt = _decode_point(pt_bytes)
    except ValueError:
        return True
    p8 = _scalar_mult(8, pt)
    return _encode_point(p8) == (b"\x01" + b"\x00" * 31)


def ed25519_sign(seed: bytes, msg: bytes) -> bytes:
    a, prefix = _expand_seed(seed)
    pub = _encode_point(_scalar_mult(a, _B))
    r = int.from_bytes(hashlib.sha512(prefix + msg).digest(), "little") % _L
    r_enc = _encode_point(_scalar_mult(r, _B))
    k = int.from_bytes(hashlib.sha512(r_enc + pub + msg).digest(), "little") % _L
    s = (r + k * a) % _L
    return r_enc + s.to_bytes(32, "little")


def ed25519_verify(sig: bytes, msg: bytes, pubkey: bytes) -> bool:
    if len(sig) != 64 or len(pubkey) != 32:
        return False
    r_enc = sig[:32]
    s = int.from_bytes(sig[32:], "little")
    if s >= _L:
        return False
    if ed25519_is_small_order(pubkey) or ed25519_is_small_order(r_enc):
        return False
    try:
        a_pt = _decode_point(pubkey)
        r_pt = _decode_point(r_enc)
    except ValueError:
        return False
    k = int.from_bytes(hashlib.sha512(r_enc + pubkey + msg).digest(), "little") % _L
    lhs = _scalar_mult(s, _B)
    rhs = _point_add(r_pt, _scalar_mult(k, a_pt))
    return _encode_point(lhs) == _encode_point(rhs)


def ed25519ph_sign(seed: bytes, msg: bytes) -> bytes:
    """RFC 8032 §5.1 Ed25519ph signing with empty context (`dom2(1, "")` + `SHA-512(msg)`)."""
    a, prefix = _expand_seed(seed)
    pub = _encode_point(_scalar_mult(a, _B))
    ph = hashlib.sha512(msg).digest()
    r = int.from_bytes(
        hashlib.sha512(DOM2_ED25519PH_EMPTY + prefix + ph).digest(), "little"
    ) % _L
    r_enc = _encode_point(_scalar_mult(r, _B))
    k = int.from_bytes(
        hashlib.sha512(DOM2_ED25519PH_EMPTY + r_enc + pub + ph).digest(), "little"
    ) % _L
    s = (r + k * a) % _L
    return r_enc + s.to_bytes(32, "little")


def ed25519ph_verify(sig: bytes, msg: bytes, pubkey: bytes) -> bool:
    """RFC 8032 §5.1 Ed25519ph verification with empty context."""
    if len(sig) != 64 or len(pubkey) != 32:
        return False
    r_enc = sig[:32]
    s = int.from_bytes(sig[32:], "little")
    if s >= _L:
        return False
    if ed25519_is_small_order(pubkey) or ed25519_is_small_order(r_enc):
        return False
    try:
        a_pt = _decode_point(pubkey)
        r_pt = _decode_point(r_enc)
    except ValueError:
        return False
    ph = hashlib.sha512(msg).digest()
    k = int.from_bytes(
        hashlib.sha512(DOM2_ED25519PH_EMPTY + r_enc + pubkey + ph).digest(), "little"
    ) % _L
    lhs = _scalar_mult(s, _B)
    rhs = _point_add(r_pt, _scalar_mult(k, a_pt))
    return _encode_point(lhs) == _encode_point(rhs)


def self_test_rfc8032() -> None:
    """Verify pure-Python Ed25519 (§7.1 #2, #3) AND Ed25519ph (§7.3 'abc') against official RFC 8032."""
    pure_vectors = [
        (
            "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
            "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
            "72",
            "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
            "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
        ),
        (
            "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
            "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
            "af82",
            "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
            "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
        ),
    ]
    for idx, (seed_h, pk_h, msg_h, sig_h) in enumerate(pure_vectors, 2):
        seed = bytes.fromhex(seed_h)
        exp_pk = bytes.fromhex(pk_h)
        msg = bytes.fromhex(msg_h)
        exp_sig = bytes.fromhex(sig_h)
        got_pk = ed25519_derive_pubkey(seed)
        assert got_pk == exp_pk, f"RFC 8032 §7.1 Vector #{idx} pubkey mismatch"
        got_sig = ed25519_sign(seed, msg)
        assert got_sig == exp_sig, f"RFC 8032 §7.1 Vector #{idx} signature mismatch"
        assert ed25519_verify(got_sig, msg, got_pk), f"RFC 8032 §7.1 Vector #{idx} verify failed"

    # Official RFC 8032 §7.3 Ed25519ph test vector (msg = b"abc")
    ph_seed = bytes.fromhex("833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42")
    ph_exp_pk = bytes.fromhex("ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf")
    ph_msg = b"abc"
    ph_exp_sig = bytes.fromhex(
        "98a70222f0b8121aa9d30f813d683f809e462b469c7ff87639499bb94e6dae41"
        "31f85042463c2a355a2003d062adf5aaa10b8c61e636062aaad11c2a26083406"
    )
    ph_got_pk = ed25519_derive_pubkey(ph_seed)
    assert ph_got_pk == ph_exp_pk, "RFC 8032 §7.3 Ed25519ph pubkey mismatch"
    ph_got_sig = ed25519ph_sign(ph_seed, ph_msg)
    assert ph_got_sig == ph_exp_sig, "RFC 8032 §7.3 Ed25519ph signature mismatch"
    assert ed25519ph_verify(ph_got_sig, ph_msg, ph_got_pk), "RFC 8032 §7.3 Ed25519ph verify failed"
    assert not ed25519_verify(ph_got_sig, ph_msg, ph_got_pk), (
        "Ed25519ph signature must NOT verify as PureEdDSA!"
    )
    bad_ph_sig = bytearray(ph_got_sig)
    bad_ph_sig[0] ^= 0x01
    assert not ed25519ph_verify(bytes(bad_ph_sig), ph_msg, ph_got_pk), (
        "RFC 8032 §7.3 Ed25519ph accepted bit-flipped sig"
    )


# =========================================================================
# 2. Vendor `SignatureInFlash` (`768 B` / `0x300`) Constants & Serializer
# =========================================================================

SIGBLOCK_LEN = 768
UNSIGNED_LEN = 132  # 0x84: _jal_instruction (4) + signature (64) + aad_len (4) + aad (60)
SEALED_LEN = 220    # 0xDC: SealedFields
PADDING_LEN = 416   # 0x1A0: 768 - 352

BAOCHIP_SIG_VERSION = 0x00000100
MAGIC_YUMY = int.from_bytes(b"yumy", "big")  # 0x79756D79
MAGIC_BAO3 = int.from_bytes(b"Bao3", "big")  # 0x42616F33

JAL_X0_PLUS_0X300 = 0x3000006F  # jal x0, +0x300 (jumps over 768 B header to .text.entry)
JAL_X0_PLUS_0X100 = 0x1000006F  # jal x0, +0x100 (.text.entry trampoline -> _start at +0x400)

FUNCTION_CODES = {
    "boot0": 1,
    "boot1": 2,
    "updated-boot1": 3,
    "loader": 4,
    "updated-loader": 5,
    "baremetal": 6,
    "updated-baremetal": 7,
    "kernel": 0x100,
    "updated-kernel": 0x101,
    "swap": 0x8000,
    "updated-swap": 0x8001,
    "app": 0x100000,
    "updated-app": 0x100001,
}

STAGE_A_LOADER_FUNCTION_CODES = {4, 5}
STAGE_B_APP_FUNCTION_CODES = {0x100000, 0x100001}

FORBIDDEN_RFC8032_TEST1_PUBKEY = bytes.fromhex(
    "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
)

# Official upstream xous-core `libs/bao1x-api/src/pubkeys/developer.rs` Slot 3 ("dev ") pubkey:
# Allowed ONLY for signing Stage-A (`Loader = 4` / `UpdatedLoader = 5`) outer `boot1` signature;
# FORBIDDEN from EVER being embedded into `Stage-A.pubkeys[0..3]` or signing Stage-B!
XOUS_BOOT1_DEV_SLOT3_PUBKEY = bytes.fromhex(
    "1c9beae32aeac87507c18094387eff1c74614282affd8152d871352edf3f58bb"
)


def parse_function_code(val: str | int | None) -> int | None:
    if val is None:
        return None
    if isinstance(val, int):
        return val
    s = val.strip().lower()
    if s in FUNCTION_CODES:
        return FUNCTION_CODES[s]
    return int(s, 0)


def load_external_seed(
    signing_key_file: Path | None = None,
    key_file: Path | None = None,
    seed_file: Path | None = None,
    seed_hex: str | None = None,
) -> bytes:
    """Load 32-byte Ed25519 private seed strictly from an explicit external key source."""
    src_path = (
        signing_key_file
        if signing_key_file is not None
        else (key_file if key_file is not None else seed_file)
    )
    if src_path is None and seed_hex is None:
        env_kf = os.environ.get("BAO_HSM_KEY_FILE", "").strip()
        if env_kf:
            src_path = Path(env_kf)

    if src_path is not None:
        if not src_path.is_file():
            raise FileNotFoundError(f"External Ed25519 key file not found: {src_path}")
        raw_b = src_path.read_bytes()
        if len(raw_b) == 32:
            seed = raw_b
        else:
            txt = raw_b.decode("utf-8").strip()
            if txt.startswith("{"):
                doc = json.loads(txt)
                seed_h = doc.get("seed_hex") or doc.get("private_seed_hex")
                if not seed_h:
                    raise ValueError(f"JSON key file {src_path} missing 'seed_hex'")
                seed = bytes.fromhex(seed_h.strip())
                if doc.get("pubkey_hex"):
                    exp_pk = bytes.fromhex(doc["pubkey_hex"].strip())
                    if ed25519_derive_pubkey(seed) != exp_pk:
                        raise ValueError(f"JSON key file {src_path} seed_hex != pubkey_hex!")
            else:
                seed = bytes.fromhex(txt)
    elif seed_hex is not None:
        seed = bytes.fromhex(seed_hex.strip())
    else:
        raise ValueError(
            "Refusing to sign without an explicit external key! "
            "Pass --signing-key-file <path> (R1-C03 / R1-L23r: zero default seed)."
        )

    if len(seed) != 32:
        raise ValueError(f"Ed25519 seed must be 32 bytes, got {len(seed)}")

    pubkey = ed25519_derive_pubkey(seed)
    if pubkey == FORBIDDEN_RFC8032_TEST1_PUBKEY or ed25519_is_small_order(pubkey):
        raise ValueError(
            "FORBIDDEN_DEV_KEY (R1-C03 / NEW-12): RFC 8032 Test-1 or small-order identity pubkey banned!"
        )
    return seed


def load_external_pubkey(embed_pubkey_file: Path) -> bytes:
    """Load 32-byte Ed25519 verifying public key (from pubkey JSON, keypair JSON, 32B raw, or hex)."""
    if not embed_pubkey_file.is_file():
        raise FileNotFoundError(f"Embedded Ed25519 pubkey file not found: {embed_pubkey_file}")
    raw_b = embed_pubkey_file.read_bytes()
    if len(raw_b) == 32:
        pk = raw_b
    else:
        txt = raw_b.decode("utf-8").strip()
        if txt.startswith("{"):
            doc = json.loads(txt)
            pk_h = doc.get("pubkey_hex") or doc.get("public_key_hex")
            seed_h = doc.get("seed_hex") or doc.get("private_seed_hex")
            if pk_h:
                pk = bytes.fromhex(pk_h.strip())
                if seed_h:
                    derived = ed25519_derive_pubkey(bytes.fromhex(seed_h.strip()))
                    if derived != pk:
                        raise ValueError(f"Key file {embed_pubkey_file} seed_hex != pubkey_hex!")
            elif seed_h:
                pk = ed25519_derive_pubkey(bytes.fromhex(seed_h.strip()))
            else:
                raise ValueError(f"JSON pubkey file {embed_pubkey_file} missing 'pubkey_hex'")
        else:
            pk = bytes.fromhex(txt)

    if len(pk) != 32:
        raise ValueError(f"Embedded Ed25519 pubkey must be 32 bytes, got {len(pk)}")
    if pk == FORBIDDEN_RFC8032_TEST1_PUBKEY or ed25519_is_small_order(pk):
        raise ValueError("FORBIDDEN_DEV_KEY: RFC 8032 Test-1 or small-order embedded pubkey banned!")
    if pk == XOUS_BOOT1_DEV_SLOT3_PUBKEY:
        raise ValueError(
            "FORBIDDEN_EMBED_DEV_KEY (R1-H13 / R2K-H1b): upstream boot1 developer::PUB "
            "(1c9beae3...58bb) must NEVER be embedded into Stage-A/B pubkeys[0..3]!"
        )
    return pk


def sign_bao_binary(
    bin_path: Path,
    seed: bytes,
    out_bin_path: Path | None = None,
    signed_bin_path: Path | None = None,
    sig_section_out: Path | None = None,
    elf_path: Path | None = None,
    objcopy_bin: str | None = None,
    function_code_override: int | None = None,
    anti_rollback_override: int | None = None,
    embed_pubkey: bytes | None = None,
    key_tag: bytes = b"x4p1",
) -> dict:
    self_test_rfc8032()

    if seed is None or len(seed) != 32:
        raise ValueError("Explicit 32-byte external Ed25519 signing seed is required!")
    if len(key_tag) != 4 or key_tag in (b"dev ", b"bao1", b"\x00\x00\x00\x00"):
        raise ValueError(
            f"Invalid 4-byte project key_tag {key_tag!r} (must be 4 ASCII chars, NEVER 'dev ' or vendor 'bao1')"
        )

    signing_pubkey = ed25519_derive_pubkey(seed)
    if signing_pubkey == FORBIDDEN_RFC8032_TEST1_PUBKEY or ed25519_is_small_order(signing_pubkey):
        raise ValueError("FORBIDDEN_DEV_KEY: RFC 8032 Test-1 or small-order signing pubkey rejected!")

    resolved_embed_pk = embed_pubkey if embed_pubkey is not None else signing_pubkey
    if len(resolved_embed_pk) != 32:
        raise ValueError("Embedded Ed25519 pubkey must be 32 bytes")
    if (
        resolved_embed_pk == FORBIDDEN_RFC8032_TEST1_PUBKEY
        or ed25519_is_small_order(resolved_embed_pk)
    ):
        raise ValueError("FORBIDDEN_DEV_KEY: RFC 8032 Test-1 or small-order embedded pubkey rejected!")
    if resolved_embed_pk == XOUS_BOOT1_DEV_SLOT3_PUBKEY:
        raise ValueError(
            "FORBIDDEN_EMBED_DEV_KEY (R1-H13 / R2K-H1b): upstream boot1 developer::PUB "
            "(1c9beae3...58bb) must NEVER be embedded into Stage-A/B pubkeys[0..3]!"
        )

    raw = bytearray(bin_path.read_bytes())
    if len(raw) <= SIGBLOCK_LEN:
        raise ValueError(
            f"Input binary {bin_path} is too small ({len(raw)} B <= {SIGBLOCK_LEN} B)"
        )

    old_hdr = bytes(raw[:SIGBLOCK_LEN])
    payload_after_sigblock = bytes(raw[SIGBLOCK_LEN:])
    entry_trampoline_word = struct.unpack_from("<I", payload_after_sigblock, 0)[0]
    if (entry_trampoline_word & 0x7F) != 0x6F:
        raise ValueError(
            f".text.entry at +0x300 in {bin_path} is 0x{entry_trampoline_word:08X} (expected RISC-V JAL 0x1000006F)!"
        )

    (
        old_ver,
        old_m0,
        old_m1,
        _old_signed_len,
        old_func,
        old_arb,
        old_min_semver,
        old_semver,
        _old_pubkeys_raw,
        old_toolchain,
    ) = struct.unpack_from("<6I16s16s144s20s", old_hdr, UNSIGNED_LEN)

    padding = old_hdr[UNSIGNED_LEN + SEALED_LEN : SIGBLOCK_LEN]
    assert len(padding) == PADDING_LEN
    if any(b != 0 for b in padding):
        raise ValueError(
            "SignatureInFlash violation: 416-byte padding region (+0x160..+0x2FF) must be all zero!"
        )

    if old_m0 not in (0, MAGIC_YUMY) or old_m1 not in (0, MAGIC_BAO3):
        raise ValueError(
            f"Unexpected SignatureInFlash magic (0x{old_m0:08X}, 0x{old_m1:08X}) in {bin_path}"
        )

    version = BAOCHIP_SIG_VERSION if old_ver in (0, BAOCHIP_SIG_VERSION) else old_ver
    function_code = (
        function_code_override
        if function_code_override is not None
        else (old_func if old_func != 0 else FUNCTION_CODES["app"])
    )

    # Enforce strict two-tier key domain separation:
    # `developer::PUB` (1c9beae3...58bb) may ONLY sign Stage-A (`Loader = 4` / `UpdatedLoader = 5`),
    # NEVER Stage-B (`App = 0x100000` / `UpdatedApp = 0x100001`) or any other stage!
    if signing_pubkey == XOUS_BOOT1_DEV_SLOT3_PUBKEY and function_code not in STAGE_A_LOADER_FUNCTION_CODES:
        raise ValueError(
            f"FORBIDDEN_STAGE_B_DEV_KEY (R1-H13 / R2K-H1b): upstream boot1 developer::PUB "
            f"(1c9beae3...58bb) is forbidden for function_code=0x{function_code:08X}!"
        )

    anti_rollback = (
        anti_rollback_override
        if anti_rollback_override is not None
        else (old_arb if old_arb >= 1 else 1)
    )
    min_semver = old_min_semver if any(old_min_semver) else (b"\x00\x01\x00" + b"\x00" * 13)
    semver = old_semver if any(old_semver) else (b"\x00\x01\x00" + b"\x00" * 13)
    toolchain = old_toolchain

    signed_len = len(raw) - UNSIGNED_LEN
    pubkeys_blob = (resolved_embed_pk + key_tag) + (b"\x00" * (3 * 36))
    assert len(pubkeys_blob) == 144

    sealed_bytes = struct.pack(
        "<6I16s16s144s20s",
        version,
        MAGIC_YUMY,
        MAGIC_BAO3,
        signed_len,
        function_code,
        anti_rollback,
        min_semver,
        semver,
        pubkeys_blob,
        toolchain,
    )
    assert len(sealed_bytes) == SEALED_LEN

    zero_padding = b"\x00" * PADDING_LEN
    protected = sealed_bytes + zero_padding + payload_after_sigblock
    assert len(protected) == signed_len

    # RFC 8032 §5.1 Ed25519ph signature over image[132 : 132 + signed_len]
    ed_sig = ed25519ph_sign(seed, protected)
    assert len(ed_sig) == 64
    if not ed25519ph_verify(ed_sig, protected, signing_pubkey):
        raise RuntimeError("Self-verification of RFC 8032 §5.1 Ed25519ph signature failed!")

    unsigned_prefix = struct.pack(
        "<I64sI60s",
        JAL_X0_PLUS_0X300,
        ed_sig,
        0,  # aad_len = 0 -> pure Ed25519ph
        b"\x00" * 60,
    )
    assert len(unsigned_prefix) == UNSIGNED_LEN

    signed_hdr = unsigned_prefix + sealed_bytes + zero_padding
    assert len(signed_hdr) == SIGBLOCK_LEN

    raw[:SIGBLOCK_LEN] = signed_hdr
    signed_bytes = bytes(raw)
    assert signed_bytes[UNSIGNED_LEN : UNSIGNED_LEN + signed_len] == protected

    dst_bin = out_bin_path if out_bin_path is not None else bin_path
    dst_bin.parent.mkdir(parents=True, exist_ok=True)
    dst_bin.write_bytes(signed_bytes)
    if signed_bin_path is not None and signed_bin_path.resolve() != dst_bin.resolve():
        signed_bin_path.parent.mkdir(parents=True, exist_ok=True)
        signed_bin_path.write_bytes(signed_bytes)

    if sig_section_out is not None:
        sig_section_out.parent.mkdir(parents=True, exist_ok=True)
        sig_section_out.write_bytes(signed_hdr)

    elf_updated = False
    elf_bin_exact_match = False
    if elf_path is not None:
        if not objcopy_bin:
            raise ValueError("--objcopy is required when --elf is provided")
        with tempfile.TemporaryDirectory() as td:
            sig_blob = sig_section_out if sig_section_out is not None else Path(td) / "boot_sig.bin"
            if sig_section_out is None:
                sig_blob.write_bytes(signed_hdr)
            res = subprocess.run(
                [objcopy_bin, "--update-section", f".boot_sig={sig_blob}", str(elf_path)],
                capture_output=True,
                text=True,
            )
            if res.returncode != 0:
                raise RuntimeError(
                    f"llvm-objcopy --update-section failed:\n{res.stdout}\n{res.stderr}"
                )
            elf_updated = True

            re_bin = Path(td) / "reextracted.bin"
            res2 = subprocess.run(
                [objcopy_bin, "-O", "binary", str(elf_path), str(re_bin)],
                capture_output=True,
                text=True,
            )
            if res2.returncode != 0:
                raise RuntimeError(f"llvm-objcopy -O binary verify failed:\n{res2.stderr}")
            if re_bin.read_bytes() != signed_bytes:
                raise RuntimeError(
                    f"Patched ELF binary mismatch: elf->bin ({re_bin.stat().st_size} B) "
                    f"!= signed bin ({len(signed_bytes)} B)"
                )
            elf_bin_exact_match = True

    return {
        "format": "SignatureInFlash (betrusted-io/xous-core libs/bao1x-api/src/signatures.rs)",
        "sigblock_len": SIGBLOCK_LEN,
        "unsigned_len": UNSIGNED_LEN,
        "jal_instruction": f"0x{JAL_X0_PLUS_0X300:08X}",
        "entry_trampoline_at_0x300": f"0x{entry_trampoline_word:08X}",
        "version": f"0x{version:08X}",
        "magic": [f"0x{MAGIC_YUMY:08X}", f"0x{MAGIC_BAO3:08X}"],
        "function_code": f"0x{function_code:08X}",
        "function_code_int": function_code,
        "anti_rollback": anti_rollback,
        "aad_len": 0,
        "signed_len": signed_len,
        "payload_after_sigblock_bytes": len(payload_after_sigblock),
        "total_bin_size": len(signed_bytes),
        "padding_416b_zero_verified": True,
        "signed_domain": "RFC 8032 §5.1 Ed25519ph(dom2(1, '') + SHA-512(image[132 : 132 + signed_len]))",
        "signing_pubkey_hex": signing_pubkey.hex(),
        "signing_key_role": (
            "xous_boot1_developer_slot3_dev"
            if signing_pubkey == XOUS_BOOT1_DEV_SLOT3_PUBKEY
            else "project_hsm_or_oem_key"
        ),
        "embedded_pubkey0_hex": resolved_embed_pk.hex(),
        "embedded_pubkey0_tag": key_tag.decode("ascii"),
        "keyslot0_tag": key_tag.decode("ascii"),
        "pubkeys_slots_1_to_3_zeroed": True,
        "xous_dev_key_forbidden_in_embedded_pubkeys": True,
        "rfc8032_test1_key_rejected": True,
        "ed25519_pubkey_hex": signing_pubkey.hex(),
        "ed25519ph_sig_hex": ed_sig.hex(),
        "image_sha512_hex": hashlib.sha512(protected).hexdigest(),
        "signed_bin_sha256": hashlib.sha256(signed_bytes).hexdigest(),
        "rfc8032_ed25519_and_ed25519ph_self_test_pass": True,
        "elf_boot_sig_patched": elf_updated,
        "elf_reextract_byte_identical": elf_bin_exact_match,
    }


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Sign Baochip-1x SignatureInFlash (768 B) with two-tier RFC 8032 §5.1 Ed25519ph keys"
    )
    ap.add_argument("--bin", type=Path, default=None, help="Input/output flat binary (in-place unless --out-bin is given)")
    ap.add_argument("--in-bin", type=Path, default=None, help="Unsigned input flat binary path")
    ap.add_argument("--out-bin", type=Path, default=None, help="Signed output flat binary path")
    ap.add_argument("--signed-bin", type=Path, default=None, help="Additional signed binary output path")
    ap.add_argument("--sig-out", type=Path, default=None, help="Output path for 768-byte .boot_sig blob")
    ap.add_argument("--elf", type=Path, default=None, help="Optional ELF to patch via --update-section .boot_sig")
    ap.add_argument("--objcopy", type=str, default=None, help="Path to llvm-objcopy")
    ap.add_argument(
        "--function-code",
        type=str,
        default=None,
        help="Vendor FunctionCode ('loader'=4, 'app'=0x100000, 'updated-app'=0x100001, or int)",
    )
    ap.add_argument(
        "--anti-rollback",
        type=lambda s: int(s, 0),
        default=None,
        help="Explicit monotonic anti_rollback counter value (default: header value or 1)",
    )
    ap.add_argument(
        "--signing-key-file",
        type=Path,
        default=None,
        help="External Ed25519 key file used to compute signature[64] at +0x004",
    )
    ap.add_argument(
        "--key-file",
        type=Path,
        default=None,
        help="Alias for --signing-key-file",
    )
    ap.add_argument("--seed-file", type=Path, default=None, help="Alias for --signing-key-file")
    ap.add_argument("--seed-hex", type=str, default=None, help="Explicit 32-byte hex Ed25519 private seed")
    ap.add_argument(
        "--embed-pubkey-file",
        type=Path,
        default=None,
        help="External Ed25519 pubkey/key JSON to embed in sealed_data.pubkeys[0] at +0x0BC (default: --signing-key-file)",
    )
    ap.add_argument(
        "--embed-pubkey-tag",
        type=str,
        default="x4p1",
        help="4-char ASCII tag for sealed_data.pubkeys[0] (default: 'x4p1'; 'dev ' and 'bao1' forbidden)",
    )
    ap.add_argument("--json", action="store_true", help="Print JSON summary to stdout")
    args = ap.parse_args()

    in_bin = args.in_bin if args.in_bin is not None else args.bin
    if in_bin is None:
        print("[SIGN ERROR] Must provide --in-bin (or --bin)", file=sys.stderr)
        return 1
    out_bin = args.out_bin if args.out_bin is not None else args.bin
    if out_bin is None:
        print("[SIGN ERROR] Must provide --out-bin (or --bin)", file=sys.stderr)
        return 1

    try:
        tag_bytes = args.embed_pubkey_tag.encode("ascii")
        seed = load_external_seed(
            signing_key_file=args.signing_key_file,
            key_file=args.key_file,
            seed_file=args.seed_file,
            seed_hex=args.seed_hex,
        )
        embed_pk = (
            load_external_pubkey(args.embed_pubkey_file)
            if args.embed_pubkey_file is not None
            else None
        )
        meta = sign_bao_binary(
            bin_path=in_bin,
            out_bin_path=out_bin,
            seed=seed,
            signed_bin_path=args.signed_bin,
            sig_section_out=args.sig_out,
            elf_path=args.elf,
            objcopy_bin=args.objcopy,
            function_code_override=parse_function_code(args.function_code),
            anti_rollback_override=args.anti_rollback,
            embed_pubkey=embed_pk,
            key_tag=tag_bytes,
        )
    except Exception as exc:
        print(f"[SIGN ERROR] {exc}", file=sys.stderr)
        raise SystemExit(1) from exc

    if args.json:
        print(json.dumps(meta, indent=2))
    else:
        print(
            f"[SIGN OK] jal={meta['jal_instruction']} ver={meta['version']} "
            f"func={meta['function_code']} arb={meta['anti_rollback']} "
            f"signed_len={meta['signed_len']} B total={meta['total_bin_size']} B "
            f"sign_pk={meta['signing_pubkey_hex'][:16]}... "
            f"embed_pk0={meta['embedded_pubkey0_hex'][:16]}...({meta['embedded_pubkey0_tag']})"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
