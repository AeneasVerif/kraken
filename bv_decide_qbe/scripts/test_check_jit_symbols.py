#!/usr/bin/env python3
"""Unit tests for check_jit_symbols.py (Plan R8 GMP/MPZ symbol audit)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_jit_symbols as cjs


class CheckJitSymbolsTest(unittest.TestCase):
    def test_parse_nm_defined_and_undefined(self) -> None:
        nm_def = (
            "000000000a025cc0 T lean_alloc_mpz\n"
            "000000000a025d30 T lean_extract_mpz_value\n"
            "0000000000000000 T __gmpz_limbs_read\n"
            "                 U memcpy@GLIBC_2.14\n"
        )
        defined = cjs.parse_nm_defined(nm_def)
        self.assertIn("lean_alloc_mpz", defined)
        self.assertIn("lean_extract_mpz_value", defined)
        self.assertIn("__gmpz_limbs_read", defined)
        self.assertNotIn("memcpy", defined)

        nm_undef = (
            "                 U lean_alloc_mpz\n"
            "                 U __gmpz_init@GLIBC_2.2.5\n"
        )
        undef = cjs.parse_nm_undefined(nm_undef)
        self.assertEqual(undef, {"lean_alloc_mpz", "__gmpz_init"})

    def test_parse_readelf_needed(self) -> None:
        dyn = (
            " 0x0000000000000001 (NEEDED)             Shared library: [libleanshared.so]\n"
            " 0x0000000000000001 (NEEDED)             Shared library: [libc.so.6]\n"
        )
        self.assertEqual(cjs.parse_readelf_needed(dyn), ["libleanshared.so", "libc.so.6"])

    def test_audit_passes_for_bundled_gmp_split(self) -> None:
        leanshared = {
            "lean_extract_mpz_value",
            "lean_alloc_mpz",
            "__gmpz_init",
            "__gmpz_clear",
        }
        libgmp_a = set(cjs.REQUIRED_GMP_SYMS)
        jit_def = {
            "__gmpz_size",
            "__gmpz_limbs_read",
            "__gmpz_limbs_write",
            "__gmpz_limbs_finish",
        }
        jit_undef = {"lean_extract_mpz_value", "lean_alloc_mpz", "__gmpz_init", "__gmpz_clear"}
        errs = cjs.audit_symbol_sets(
            leanshared, libgmp_a, jit_def, jit_undef, ["libleanshared.so", "libc.so.6"]
        )
        self.assertEqual(errs, [])

    def test_audit_rejects_external_libgmp_and_missing_symbols(self) -> None:
        leanshared = {"lean_extract_mpz_value"}  # missing lean_alloc_mpz
        libgmp_a = {"__gmpz_init", "__gmpz_clear"}  # missing limbs_* and size
        errs = cjs.audit_symbol_sets(
            leanshared,
            libgmp_a,
            jit_so_defined=set(),
            jit_so_undefined={"__gmpz_size", "lean_alloc_mpz"},
            jit_so_needed=["libgmp.so.10", "libc.so.6"],
        )
        joined = "\n".join(errs)
        self.assertIn("lean_alloc_mpz", joined)
        self.assertIn("__gmpz_size", joined)
        self.assertIn("libgmp.so.10", joined)


if __name__ == "__main__":
    unittest.main()
