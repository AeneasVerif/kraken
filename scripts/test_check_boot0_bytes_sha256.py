#!/usr/bin/env python3
"""Unit tests for `scripts/check_boot0_bytes_sha256.py`."""

from __future__ import annotations

import contextlib
import hashlib
import io
import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_boot0_bytes_sha256 as cbb  # noqa: E402

_BOOT0_REL = Path("LeanQbe/T/Examples/Quartz/Bao1x/Verify/Boot0")
_BOOT0_FILES = (
    "Boot0ImageData.lean",
    "Boot0ImageDataLo.lean",
    "Boot0ImageDataHi.lean",
)


def _copy_boot0_tree(dst_root: Path) -> Path:
    dst_dir = dst_root / _BOOT0_REL
    dst_dir.mkdir(parents=True, exist_ok=True)
    src_dir = REPO_ROOT / _BOOT0_REL
    for fname in _BOOT0_FILES:
        shutil.copy2(src_dir / fname, dst_dir / fname)
    return dst_dir


def _run_main(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = cbb.main(argv)
    return rc, out_buf.getvalue(), err_buf.getvalue()


def _flip_first_hex_word(text: str) -> str:
    """Flip the lowest hex nibble of the first `0x...` word inside `boot0MkChunk1024`."""
    m = re.search(r"0x([0-9a-fA-F]{16,})", text)
    if m is None:
        raise AssertionError("expected long hex literal in Boot0 shard")
    hex_digits = m.group(1)
    flipped_last = "1" if hex_digits[-1].lower() == "0" else "0"
    new_tok = "0x" + hex_digits[:-1] + flipped_last
    return text[: m.start()] + new_tok + text[m.end() :]


class CheckBoot0BytesSha256Test(unittest.TestCase):
    """Covers positive canonical verification and fail-closed tamper detection."""

    def test_canonical_repo_passes_default_and_shards_and_digests(self) -> None:
        rc, out, err = _run_main(["--root", str(REPO_ROOT)])
        self.assertEqual(rc, 0, out + err)
        self.assertIn("check_boot0_bytes_sha256 (Boot0ImageData): OK", out)
        self.assertIn("check_boot0_bytes_sha256 (Boot0ImageData{Lo,Hi}): OK", out)
        self.assertIn(cbb.EXPECTED_SHA256, out)

        bs_default = cbb.reconstruct_boot0_bytes(REPO_ROOT, force_shards=False)
        bs_shards = cbb.reconstruct_boot0_bytes(REPO_ROOT, force_shards=True)
        self.assertEqual(bs_default, bs_shards)
        self.assertEqual(len(bs_default), cbb.EXPECTED_SIZE)
        self.assertEqual(hashlib.sha256(bs_default).hexdigest(), cbb.EXPECTED_SHA256)
        self.assertEqual(hashlib.md5(bs_default).hexdigest(), cbb.EXPECTED_MD5)

        with tempfile.TemporaryDirectory() as td:
            img_ok = Path(td) / "ok.img"
            img_ok.write_bytes(bs_default)
            rc_ok, out_ok, err_ok = _run_main(
                ["--root", str(REPO_ROOT), "--shards", "--img", str(img_ok)]
            )
            self.assertEqual(rc_ok, 0, out_ok + err_ok)

            tampered = bytearray(bs_default)
            tampered[0] ^= 0x01
            img_bad = Path(td) / "bad.img"
            img_bad.write_bytes(bytes(tampered))
            rc_bad, _, err_bad = _run_main(
                ["--root", str(REPO_ROOT), "--shards", "--img", str(img_bad)]
            )
            self.assertEqual(rc_bad, 1)
            self.assertIn("byte mismatch vs --img", err_bad)

    def test_tampered_lo_shard_bytes_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bdir = _copy_boot0_tree(root)
            lo_path = bdir / "Boot0ImageDataLo.lean"
            lo_path.write_text(_flip_first_hex_word(lo_path.read_text(encoding="utf-8")), encoding="utf-8")

            rc, _, err = _run_main(["--root", str(root)])
            self.assertEqual(rc, 1)
            self.assertIn("FAIL (Boot0ImageData):", err)
            self.assertIn("sha256=", err)

            rc_sh, _, err_sh = _run_main(["--root", str(root), "--shards"])
            self.assertEqual(rc_sh, 1)
            self.assertIn("FAIL (Boot0ImageData{Lo,Hi}):", err_sh)

    def test_tampered_hi_shard_bytes_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bdir = _copy_boot0_tree(root)
            hi_path = bdir / "Boot0ImageDataHi.lean"
            hi_path.write_text(_flip_first_hex_word(hi_path.read_text(encoding="utf-8")), encoding="utf-8")

            rc, _, err = _run_main(["--root", str(root)])
            self.assertEqual(rc, 1)
            self.assertIn("FAIL (Boot0ImageData):", err)

    def test_tampered_pinned_digest_or_size_metadata_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bdir = _copy_boot0_tree(root)
            main_path = bdir / "Boot0ImageData.lean"
            orig = main_path.read_text(encoding="utf-8")

            # 1. Tampered pinned SHA-256 string literal.
            bad_sha = "0" * 64
            main_path.write_text(orig.replace(cbb.EXPECTED_SHA256, bad_sha), encoding="utf-8")
            rc1, _, err1 = _run_main(["--root", str(root)])
            self.assertEqual(rc1, 1)
            self.assertIn("missing pinned SHA-256 constant", err1)

            # 2. Tampered `bao1xBoot0Size`.
            main_path.write_text(
                orig.replace(f"bao1xBoot0Size : Nat := {cbb.EXPECTED_SIZE}", "bao1xBoot0Size : Nat := 1"),
                encoding="utf-8",
            )
            rc2, _, err2 = _run_main(["--root", str(root)])
            self.assertEqual(rc2, 1)
            self.assertIn("missing `bao1xBoot0Size", err2)

            # 3. Missing `bao1xBoot0Bytes.size = 93296`.
            main_path.write_text(
                orig.replace(
                    f"bao1xBoot0Bytes.size = {cbb.EXPECTED_SIZE}", "bao1xBoot0Bytes.size = 0"
                ),
                encoding="utf-8",
            )
            rc3, _, err3 = _run_main(["--root", str(root)])
            self.assertEqual(rc3, 1)
            self.assertIn("missing `bao1xBoot0Bytes.size", err3)

    def test_structural_bank_errors_and_missing_shard_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bdir = _copy_boot0_tree(root)
            main_path = bdir / "Boot0ImageData.lean"
            orig_main = main_path.read_text(encoding="utf-8")

            # 1. Duplicate bank reference in `boot0ChunkTree`.
            main_path.write_text(
                orig_main.replace(
                    "(.node4 boot0Bank00 boot0Bank01 boot0Bank02 boot0Bank03)",
                    "(.node4 boot0Bank00 boot0Bank00 boot0Bank02 boot0Bank03)",
                ),
                encoding="utf-8",
            )
            rc_dup, _, err_dup = _run_main(["--root", str(root)])
            self.assertEqual(rc_dup, 1)
            self.assertIn("duplicate bank reference", err_dup)

            # 2. Missing bank reference (replaced with `.zero`).
            main_path.write_text(
                orig_main.replace(
                    "(.node4 boot0Bank00 boot0Bank01 boot0Bank02 boot0Bank03)",
                    "(.node4 .zero boot0Bank01 boot0Bank02 boot0Bank03)",
                ),
                encoding="utf-8",
            )
            rc_miss, _, err_miss = _run_main(["--root", str(root)])
            self.assertEqual(rc_miss, 1)
            self.assertIn("missing bank reference", err_miss)

            # 3. Unexpected `boot0ChunkTree` inside a shard file.
            main_path.write_text(orig_main, encoding="utf-8")
            lo_path = bdir / "Boot0ImageDataLo.lean"
            orig_lo = lo_path.read_text(encoding="utf-8")
            lo_path.write_text(
                orig_lo + "\ndef boot0ChunkTree : ChunkTree4 := .zero\n", encoding="utf-8"
            )
            rc_root, _, err_root = _run_main(["--root", str(root)])
            self.assertEqual(rc_root, 1)
            self.assertIn("unexpected `boot0ChunkTree`", err_root)

            # 4. Missing shard file.
            lo_path.unlink()
            rc_no_sh, _, err_no_sh = _run_main(["--root", str(root)])
            self.assertEqual(rc_no_sh, 1)
            self.assertIn("missing Boot0ImageDataLo.lean", err_no_sh)

    def test_comment_stripping_and_chunk_packing(self) -> None:
        src = 'def a := "keep -- and /-" -- drop comment\n/- outer /- nested -/ still comment -/ 42\n'
        stripped = cbb._strip_lean_comments(src)
        self.assertIn('"keep -- and /-"', stripped)
        self.assertNotIn("drop comment", stripped)
        self.assertNotIn("nested", stripped)
        self.assertTrue(stripped.strip().endswith("42"))

        with self.assertRaises(ValueError):
            cbb._strip_lean_comments("/- unterminated")

        tokens = cbb._TOKEN_RE.findall(
            "(.leaf (boot0MkChunk1024 0x0 0x0 0x0 0x04030201))"
        )
        node, end_pos = cbb._parse_expr(tokens, 0, {})
        self.assertEqual(end_pos, len(tokens))
        val = cbb._tree_get(0, node, 0)
        self.assertEqual(val, 0x04030201)


if __name__ == "__main__":
    unittest.main()
