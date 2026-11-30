#!/usr/bin/env python3
"""Unit tests for check_obj_text_parity.py."""

from __future__ import annotations

import struct
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_obj_text_parity as cotp


def make_minimal_ar(members: list[tuple[str, bytes]]) -> bytes:
    out = bytearray(b"!<arch>\n")
    for name, data in members:
        hdr = (
            f"{name + '/':<16}{'0':<12}{'0':<6}{'0':<6}{'644':<8}{len(data):<10}`\n"
        ).encode("ascii")
        out.extend(hdr)
        out.extend(data)
        if len(data) % 2 == 1:
            out.append(0x0A)
    return bytes(out)


def make_minimal_elf64_text(text_bytes: bytes, sh_addr: int = 0x1000) -> bytes:
    shstr = b"\x00.text\x00.shstrtab\x00"
    text_off = 64
    shstr_off = text_off + len(text_bytes)
    shoff = (shstr_off + len(shstr) + 7) & ~7
    ehdr = bytearray(64)
    ehdr[0:4] = b"\x7fELF"
    ehdr[4] = 2  # ELFCLASS64
    ehdr[5] = 1  # ELFDATA2LSB
    struct.pack_into("<Q", ehdr, 40, shoff)
    struct.pack_into("<HHH", ehdr, 58, 64, 3, 2)

    sh_null = bytes(64)
    sh_text = struct.pack(
        "<IIQQQQIIQQ", 1, 1, 6, sh_addr, text_off, len(text_bytes), 0, 0, 16, 0
    )
    sh_shstr = struct.pack(
        "<IIQQQQIIQQ", 7, 3, 0, 0, shstr_off, len(shstr), 0, 0, 1, 0
    )
    pad = bytes(shoff - (shstr_off + len(shstr)))
    return bytes(ehdr) + text_bytes + shstr + pad + sh_null + sh_text + sh_shstr


class CheckObjTextParityTest(unittest.TestCase):
    def test_extract_ar_member_even_and_odd(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ar_path = Path(td) / "libtest.a"
            ar_path.write_bytes(make_minimal_ar([("odd.o", b"ABC"), ("even.o", b"WXYZ")]))
            self.assertEqual(cotp.extract_ar_member(ar_path, "odd.o"), b"ABC")
            self.assertEqual(cotp.extract_ar_member(ar_path, "even.o"), b"WXYZ")
            with self.assertRaisesRegex(ValueError, "not found"):
                cotp.extract_ar_member(ar_path, "missing.o")

    def test_extract_ar_member_rejects_bad_magic(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "bad.a"
            bad.write_bytes(b"NOT_AN_ARCHIVE")
            with self.assertRaisesRegex(ValueError, "missing POSIX ar magic"):
                cotp.extract_ar_member(bad, "a.o")

    def test_read_elf_section_bytes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            elf_path = Path(td) / "t.o"
            payload = b"\x48\x31\xc0\xc3"
            elf_path.write_bytes(make_minimal_elf64_text(payload, sh_addr=0x2000))
            addr, off, data = cotp.read_elf_section_bytes(elf_path, ".text")
            self.assertEqual(addr, 0x2000)
            self.assertEqual(off, 64)
            self.assertEqual(data, payload)
            with self.assertRaisesRegex(ValueError, "not found"):
                cotp.read_elf_section_bytes(elf_path, ".rodata")


if __name__ == "__main__":
    unittest.main()
