#!/usr/bin/env python3
"""Unit tests for `scripts/check_boringssl_fidelity.py`."""

from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_boringssl_fidelity as cbf  # noqa: E402

_PINNED_SHA = "22d599422c6e4274dd252b4cfebfbe98b529cef2"

_DEFAULT_LEDGER = f"""\
# BoringSSL Deviation Ledger

Pinned upstream BoringSSL revision: `{_PINNED_SHA}`.

## Section 1: Intentional Deviations
- **`BSSL-DEV-001`**: Synthetic active deviation for tests.

## Section 2: Frontend-Blocked Items
- **`C0PP-GAP-001`**: Synthetic frontend gap referenced by BoGo config.

## Section 5: Retired Deviations
- **`BSSL-DEV-002`**: Retired historical deviation.
"""


def _make_synthetic_repo(
    root: Path,
    *,
    ledger_text: str | None = _DEFAULT_LEDGER,
    mem_src: str | None = None,
    bogo_cfg: dict | None = None,
) -> Path:
    bssl_dir = root / "LeanQbe" / "T" / "Examples" / "BoringSsl"
    for rel in cbf.BORINGSSL_ALL_CODE_FILES:
        p = bssl_dir / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text("-- clean stub\n", encoding="utf-8")

    default_mem = "\n".join(
        [
            'cpp0_decl! test_mem "',
            "// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc:OPENSSL_cleanse (L10-L20)",
            "// -- intentional deviation [BSSL-DEV-001]: synthetic test",
            "static void demo_cleanse(u8 *p, size_t n) {",
            "  (void)p; (void)n;",
            "}",
            "// UPSTREAM: third_party/openssl/boringssl/src/crypto/mem.cc",
            "// :CRYPTO_memcmp (L30-L45)",
            'extern \\"C\\" int demo_memcmp(const u8 *a, const u8 *b) {',
            "  return a == b ? 0 : 1;",
            "}",
            "// UPSTREAM: NONE (C++0 helper)",
            "static inline u32 demo_helper(u32 x) {",
            "  return x;",
            "}",
            '"',
        ]
    )
    (bssl_dir / "Src/Crypto/Mem.lean").write_text(
        default_mem if mem_src is None else mem_src, encoding="utf-8"
    )

    if ledger_text is not None:
        ledger_p = root / "docs" / "boringssl_deviation_ledger.md"
        ledger_p.parent.mkdir(parents=True, exist_ok=True)
        ledger_p.write_text(ledger_text, encoding="utf-8")

    cfg_obj = (
        {"DisabledTests": {"Test-Gap": "tracked under C0PP-GAP-001"}}
        if bogo_cfg is None
        else bogo_cfg
    )
    bogo_p = root / "test" / "boringssl" / "bogo_config.json"
    bogo_p.parent.mkdir(parents=True, exist_ok=True)
    bogo_p.write_text(json.dumps(cfg_obj), encoding="utf-8")
    return bssl_dir


def _run_main(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    orig_argv = sys.argv
    try:
        sys.argv = ["check_boringssl_fidelity.py", *argv]
        with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
            rc = cbf.main()
    finally:
        sys.argv = orig_argv
    return rc, out_buf.getvalue(), err_buf.getvalue()


class CheckBoringSslFidelityTest(unittest.TestCase):
    """Covers live repo fidelity, synthetic pass, and fail-closed violation paths."""

    def test_live_repo_passes(self) -> None:
        total_fns, errors = cbf.check_repo(REPO_ROOT, verify_upstream=False)
        self.assertGreater(total_fns, 100)
        self.assertEqual(errors, [])

        rc, out, err = _run_main(["--root", str(REPO_ROOT)])
        self.assertEqual(rc, 0, out + err)
        self.assertIn("check_boringssl_fidelity: OK", out)
        self.assertIn("100% UPSTREAM provenance", out)

    def test_synthetic_clean_repo_passes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_synthetic_repo(root)
            total_fns, errors = cbf.check_repo(root, verify_upstream=False)
            self.assertEqual(total_fns, 3)
            self.assertEqual(errors, [])

            rc, out, err = _run_main(["--root", str(root)])
            self.assertEqual(rc, 0, out + err)
            self.assertIn("3 C++0 fns", out)

    def test_missing_ledger_and_missing_sha_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_synthetic_repo(root, ledger_text=None)
            _, errors = cbf.check_repo(root, verify_upstream=False)
            self.assertTrue(any("missing deviation ledger" in e for e in errors), errors)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bad_ledger = _DEFAULT_LEDGER.replace(_PINNED_SHA, "0" * 40)
            _make_synthetic_repo(root, ledger_text=bad_ledger)
            _, errors = cbf.check_repo(root, verify_upstream=False)
            self.assertTrue(any("missing pinned revision SHA" in e for e in errors), errors)

    def test_missing_upstream_comment_and_overlong_line_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bad_mem = "\n".join(
                [
                    "-- -- intentional deviation [BSSL-DEV-001]: cited",
                    "static void orphan_fn(u32 x) {",
                    "  (void)x;",
                    "}",
                    "-- " + ("a" * 100),
                ]
            )
            _make_synthetic_repo(root, mem_src=bad_mem)
            total_fns, errors = cbf.check_repo(root, verify_upstream=False)
            self.assertEqual(total_fns, 1)
            self.assertTrue(
                any("orphan_fn" in e and "missing immediately preceding" in e for e in errors),
                errors,
            )
            self.assertTrue(any("> 100 cols" in e for e in errors), errors)

            rc, _, err = _run_main(["--root", str(root)])
            self.assertEqual(rc, 1)
            self.assertIn("FAIL:", err)

    def test_retired_unknown_and_unreferenced_ledger_tags_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bad_mem = "\n".join(
                [
                    "// UPSTREAM: NONE (test)",
                    "// -- intentional deviation [BSSL-DEV-002]: retired tag",
                    "// -- frontend-blocked [C0PP-GAP-999]: unknown tag",
                    "static void tagged_fn(void) {",
                    "}",
                ]
            )
            _make_synthetic_repo(root, mem_src=bad_mem)
            _, errors = cbf.check_repo(root, verify_upstream=False)
            self.assertTrue(any("BSSL-DEV-002" in e and "retired" in e for e in errors), errors)
            self.assertTrue(
                any("C0PP-GAP-999" in e and "missing from active ledger" in e for e in errors),
                errors,
            )
            self.assertTrue(
                any("BSSL-DEV-001" in e and "0 inline/BoGo references" in e for e in errors),
                errors,
            )

    def test_bogo_config_validation_failures(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bad_bogo = {
                "DisabledTests": {
                    "Test-NoId": "missing any tag",
                    "Test-Retired": "blocked by BSSL-DEV-002",
                    "Test-Unknown": "blocked by BSSL-DEV-777",
                }
            }
            _make_synthetic_repo(root, bogo_cfg=bad_bogo)
            _, errors = cbf.check_repo(root, verify_upstream=False)
            self.assertTrue(
                any("Test-NoId" in e and "missing ledger ID" in e for e in errors), errors
            )
            self.assertTrue(
                any("Test-Retired" in e and "unknown/retired `BSSL-DEV-002`" in e for e in errors),
                errors,
            )
            self.assertTrue(
                any("Test-Unknown" in e and "unknown/retired `BSSL-DEV-777`" in e for e in errors),
                errors,
            )
            self.assertTrue(
                any("C0PP-GAP-001" in e and "0 inline/BoGo references" in e for e in errors),
                errors,
            )

    def test_parsing_helpers(self) -> None:
        self.assertEqual(
            cbf.strip_lean_c0_line('  "// UPSTREAM: NONE (x)\\n" ++  '), "// UPSTREAM: NONE (x)"
        )
        lines = [
            "static void forward_decl(u32 x);",
            "static inline u64 multi_line(",
            "    u64 a, u64 b) {",
            "  return a + b;",
            "}",
            'extern \\"C\\" int c_entry(void) {',
            "  return 0;",
            "}",
        ]
        self.assertEqual(cbf.find_c0_functions(lines), [(2, "multi_line"), (6, "c_entry")])
        active, retired = cbf.extract_ledger_ids(_DEFAULT_LEDGER)
        self.assertEqual(active, {"BSSL-DEV-001", "C0PP-GAP-001"})
        self.assertEqual(retired, {"BSSL-DEV-002"})


if __name__ == "__main__":
    unittest.main()
