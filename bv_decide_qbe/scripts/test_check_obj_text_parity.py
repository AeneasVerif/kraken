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

    def test_reloc_regex_parses_x64_and_arm64(self) -> None:
        m_x64 = cotp.REL_ENT_RE.match(
            "0000000000005c31  0000007300000004 R_X86_64_PLT32         0000000000000000 arisca_wasm_solve_aig - 4"
        )
        self.assertIsNotNone(m_x64)
        assert m_x64 is not None
        self.assertEqual(int(m_x64.group(1), 16), 0x5C31)
        self.assertEqual(m_x64.group(3), "R_X86_64_PLT32")
        self.assertEqual(m_x64.group(5), "arisca_wasm_solve_aig")

        m_arm = cotp.REL_ENT_RE.match(
            "0000000000004120  000000730000011b R_AARCH64_CALL26       0000000000000000 arisca_wasm_solve_aig + 0"
        )
        self.assertIsNotNone(m_arm)
        assert m_arm is not None
        self.assertEqual(int(m_arm.group(1), 16), 0x4120)
        self.assertEqual(m_arm.group(3), "R_AARCH64_CALL26")
        self.assertEqual(m_arm.group(5), "arisca_wasm_solve_aig")
        self.assertEqual(m_arm.group(6), "+")
        self.assertEqual(m_arm.group(7), "0")

    def test_resolve_ref_obj_text_patches_local_globl_calls(self) -> None:
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            # x64: `fn_a` at +0 (c3 = ret), `fn_b` at +1 calls `fn_a` at +2 (e8 00 00 00 00)
            x64_obj = Path(td) / "x64.o"
            x64_obj.write_bytes(make_minimal_elf64_text(b"\xc3\xe8\x00\x00\x00\x00"))
            with (
                mock.patch.object(
                    cotp,
                    "parse_syms",
                    return_value=[
                        (0, 1, "FUNC", "GLOBAL", "DEFAULT", "1", "fn_a"),
                        (1, 5, "FUNC", "GLOBAL", "DEFAULT", "1", "fn_b"),
                    ],
                ),
                mock.patch.object(
                    cotp,
                    "parse_relocs_with_addend",
                    return_value=[
                        (".rela.text", 2, "R_X86_64_PLT32", "fn_a", -4),
                        (".rela.text", 6, "R_X86_64_PLT32", "ext_fn", -4),
                    ],
                ),
            ):
                resolved, n_loc = cotp.resolve_ref_obj_text(
                    x64_obj, "x64", [(6, "R_X86_64_PLT32", "ext_fn")]
                )
                self.assertEqual(n_loc, 1)
                # target=0, r_off=2, addend=-4 => disp = 0 + (-4) - 2 = -6
                self.assertEqual(resolved, b"\xc3\xe8" + struct.pack("<i", -6))

            # arm64: `fn_a` at +0, `fn_b` at +4 has `bl fn_a` (`0x94000000`)
            arm_obj = Path(td) / "arm64.o"
            arm_obj.write_bytes(make_minimal_elf64_text(struct.pack("<II", 0xD65F03C0, 0x94000000)))
            with (
                mock.patch.object(
                    cotp,
                    "parse_syms",
                    return_value=[
                        (0, 4, "FUNC", "GLOBAL", "DEFAULT", "1", "fn_a"),
                        (4, 4, "FUNC", "GLOBAL", "DEFAULT", "1", "fn_b"),
                    ],
                ),
                mock.patch.object(
                    cotp,
                    "parse_relocs_with_addend",
                    return_value=[(".rela.text", 4, "R_AARCH64_CALL26", "fn_a", 0)],
                ),
            ):
                resolved_a, n_loc_a = cotp.resolve_ref_obj_text(arm_obj, "arm64", [])
                self.assertEqual(n_loc_a, 1)
                # delta = 0 - 4 = -4 => imm26 = (-1) & 0x03FFFFFF = 0x03FFFFFF
                self.assertEqual(
                    resolved_a, struct.pack("<II", 0xD65F03C0, 0x94000000 | 0x03FFFFFF)
                )


if __name__ == "__main__":
    unittest.main()
