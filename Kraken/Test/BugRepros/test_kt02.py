#!/usr/bin/env python3
'''Reproducer for KT-02 (kraken_bugs_ledger.md):
1. `Kraken/X64/Test/asm_tests.py` (`get_undefined_flags`) only checks line 0 of `.S` files,
   silently ignoring `# Undefined flags: ...` on line 2 of `test_condition_codes.S`!
2. `Kraken/X64/Test/asm_tests.py` lacks a SHA-NI (`HAS_SHA` / `# Requires: sha`) CPU feature
   guard for `test_sha256*.S`, causing `SIGILL: 4` on non-SHA x86-64 hosts.
'''
import importlib.util
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
ASM_TESTS_PY = ROOT / "Kraken/X64/Test/asm_tests.py"
COND_CODES_S = ROOT / "Kraken/X64/Test/asm/test_condition_codes.S"


def main() -> int:
    spec = importlib.util.spec_from_file_location("kraken_x64_asm_tests", str(ASM_TESTS_PY))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    # 1. `test_condition_codes.S` declares `# Undefined flags: af, cf, sf, zf, pf, of` on line 2.
    flags = mod.get_undefined_flags(COND_CODES_S)
    expected = ["af", "cf", "sf", "zf", "pf", "of"]
    assert flags == expected, (
        f"KT-02: get_undefined_flags({COND_CODES_S.name}) missed line-2 directive: got {flags!r}, expected {expected!r}"
    )

    # 2. `asm_tests.py` should guard SHA-NI tests with a SHA capability check.
    src = ASM_TESTS_PY.read_text()
    assert "sha_ni" in src or "HAS_SHA" in src or "requires_sha" in src, (
        "KT-02: asm_tests.py has no SHA-NI CPU feature guard for test_sha256*.S"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
