#!/usr/bin/env python3
"""Verify canonical `guestWmWasmBytes` length (`225273`) and pinned SHA-256 digest."""

from __future__ import annotations

import argparse
import hashlib
import re
import sys
from pathlib import Path

EXPECTED_SIZE = 225273
EXPECTED_SHA256 = "3ce5089d2e23e1472e02c2b366486a6508492f1ebdbd95651dcc51e388b83b34"
WASM_HEADER = bytes([0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00])


def _parse_hex_list(text: str, name: str) -> list[int]:
    m = re.search(rf"def\s+{re.escape(name)}\s*:[^=]+:=\s*\[([^\]]*)\]", text, re.S)
    if not m:
        raise ValueError(f"missing definition {name}")
    return [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", m.group(1))]


def _unpack_words(n_bytes: int, words: list[int]) -> bytes:
    raw = b"".join(w.to_bytes(8, "little") for w in words)
    if len(raw) < n_bytes:
        raise ValueError(f"short word array: {len(raw)} < {n_bytes}")
    return raw[:n_bytes]


def _frame_sec(sec_id: int, len_bytes: list[int], payload: bytes) -> bytes:
    return bytes([sec_id, *len_bytes]) + payload


def reconstruct_guest_wasm_bytes(root: Path) -> bytes:
    build_dir = root / "LeanQbe" / "T" / "Examples" / "Arisca" / "Build"
    main_text = (build_dir / "GuestWmWasm.lean").read_text(encoding="utf-8")
    if "guestWmWasmBytes.size = 225273" not in main_text:
        raise ValueError("GuestWmWasm.lean missing `guestWmWasmBytes.size = 225273`")
    gen = root / "LeanQbe" / "T" / "Examples" / "Arisca" / "WasmGuestFull" / "build_wasm.py"
    if not gen.is_file():
        raise ValueError(f"missing Wasm guest generator script: {gen.relative_to(root)}")

    shards = [
        (build_dir / f"GuestWmWasmS0{i}.lean").read_text(encoding="utf-8") for i in range(9)
    ]
    entry_re = re.compile(
        r"@\[expose\]\s+def\s+(e_\d+)\s*:\s*CodeEntry\s*:=\s*"
        r"⟨(\d+),\s*\[([^\]]+)\],\s*unpackWords\s+(\d+)\s+(w_\d+)⟩",
        re.S,
    )
    code_payload = bytearray(_parse_hex_list(main_text, "guestWmCodeCountBytes"))
    for st in shards:
        for _, blen_s, lbytes_s, blen2_s, wname in entry_re.findall(st):
            blen = int(blen_s)
            if blen != int(blen2_s):
                raise ValueError(f"length mismatch for {wname}: {blen} != {blen2_s}")
            lbytes = [int(x.strip(), 16) for x in lbytes_s.split(",")]
            code_payload.extend(lbytes)
            code_payload.extend(_unpack_words(blen, _parse_hex_list(st, wname)))

    sec7_payload = _unpack_words(4443, _parse_hex_list(main_text, "guestWmSec7Words"))
    sections = [
        (1, "guestWmSec1Len", bytes(_parse_hex_list(main_text, "guestWmSec1Payload"))),
        (3, "guestWmSec3Len", bytes(_parse_hex_list(main_text, "guestWmSec3Payload"))),
        (5, "guestWmSec5Len", bytes(_parse_hex_list(main_text, "guestWmSec5Payload"))),
        (7, "guestWmSec7Len", sec7_payload),
        (10, "guestWmSec10Len", bytes(code_payload)),
    ]
    return WASM_HEADER + b"".join(
        _frame_sec(sid, _parse_hex_list(main_text, lname), payload)
        for sid, lname, payload in sections
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--wasm", type=Path, default=None, help="Optional .wasm file to compare")
    args = ap.parse_args(argv)
    bs = reconstruct_guest_wasm_bytes(args.root.resolve())
    digest = hashlib.sha256(bs).hexdigest()
    if len(bs) != EXPECTED_SIZE or digest != EXPECTED_SHA256:
        print(f"FAIL: len={len(bs)} (exp {EXPECTED_SIZE}) sha256={digest}", file=sys.stderr)
        return 1
    if args.wasm is not None:
        ext = args.wasm.read_bytes()
        ext_digest = hashlib.sha256(ext).hexdigest()
        if len(ext) != EXPECTED_SIZE or ext_digest != EXPECTED_SHA256:
            print(f"FAIL {args.wasm}: len={len(ext)} sha256={ext_digest}", file=sys.stderr)
            return 1
    print(f"check_wasm_bytes_sha256: OK (len={len(bs)}, sha256={digest})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
