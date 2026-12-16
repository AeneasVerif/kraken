#!/usr/bin/env python3
"""Unit tests for `scripts/check_wasm_bytes_sha256.py`."""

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

import check_wasm_bytes_sha256 as cwb  # noqa: E402

_BUILD_REL = Path("LeanQbe/T/Examples/Arisca/Build")
_GEN_REL = Path("LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py")
_BUILD_FILES = ("GuestWmWasm.lean",) + tuple(f"GuestWmWasmS0{i}.lean" for i in range(9))


def _copy_wasm_tree(dst_root: Path) -> tuple[Path, Path]:
    dst_build = dst_root / _BUILD_REL
    dst_build.mkdir(parents=True, exist_ok=True)
    src_build = REPO_ROOT / _BUILD_REL
    for fname in _BUILD_FILES:
        shutil.copy2(src_build / fname, dst_build / fname)
    dst_gen = dst_root / _GEN_REL
    dst_gen.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(REPO_ROOT / _GEN_REL, dst_gen)
    return dst_build, dst_gen


def _run_main(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = cwb.main(argv)
    return rc, out_buf.getvalue(), err_buf.getvalue()


def _flip_first_hex_word(text: str) -> str:
    """Flip the lowest nibble of the first `0x...` word inside a shard word array."""
    m = re.search(r"0x([0-9a-fA-F]{8,})", text)
    if m is None:
        raise AssertionError("expected hex word literal in GuestWmWasm shard")
    hex_digits = m.group(1)
    flipped_last = "1" if hex_digits[-1].lower() == "0" else "0"
    return text[: m.start()] + "0x" + hex_digits[:-1] + flipped_last + text[m.end() :]


class CheckWasmBytesSha256Test(unittest.TestCase):
    """Covers canonical `guestWmWasmBytes` pass and fail-closed tamper/length checks."""

    def test_canonical_repo_passes_and_wasm_flag_compares(self) -> None:
        rc, out, err = _run_main(["--root", str(REPO_ROOT)])
        self.assertEqual(rc, 0, out + err)
        self.assertIn("check_wasm_bytes_sha256: OK", out)
        self.assertIn(f"len={cwb.EXPECTED_SIZE}", out)
        self.assertIn(cwb.EXPECTED_SHA256, out)

        bs = cwb.reconstruct_guest_wasm_bytes(REPO_ROOT)
        self.assertEqual(len(bs), cwb.EXPECTED_SIZE)
        self.assertEqual(hashlib.sha256(bs).hexdigest(), cwb.EXPECTED_SHA256)
        self.assertTrue(bs.startswith(cwb.WASM_HEADER))

        with tempfile.TemporaryDirectory() as td:
            wasm_ok = Path(td) / "ok.wasm"
            wasm_ok.write_bytes(bs)
            rc_ok, out_ok, err_ok = _run_main(
                ["--root", str(REPO_ROOT), "--wasm", str(wasm_ok)]
            )
            self.assertEqual(rc_ok, 0, out_ok + err_ok)

            # Tampered 1-byte flip in external `.wasm`
            tampered = bytearray(bs)
            tampered[16] ^= 0x01
            wasm_bad = Path(td) / "bad.wasm"
            wasm_bad.write_bytes(bytes(tampered))
            rc_bad, _, err_bad = _run_main(
                ["--root", str(REPO_ROOT), "--wasm", str(wasm_bad)]
            )
            self.assertEqual(rc_bad, 1)
            self.assertIn("FAIL", err_bad)

            # Wrong length external `.wasm`
            wasm_short = Path(td) / "short.wasm"
            wasm_short.write_bytes(bs[:-1])
            rc_short, _, err_short = _run_main(
                ["--root", str(REPO_ROOT), "--wasm", str(wasm_short)]
            )
            self.assertEqual(rc_short, 1)
            self.assertIn(f"len={cwb.EXPECTED_SIZE - 1}", err_short)

    def test_tampered_shard_byte_fails_digest(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bdir, _ = _copy_wasm_tree(root)
            s0 = bdir / "GuestWmWasmS00.lean"
            s0.write_text(_flip_first_hex_word(s0.read_text(encoding="utf-8")), encoding="utf-8")

            rc, _, err = _run_main(["--root", str(root)])
            self.assertEqual(rc, 1)
            self.assertIn("FAIL:", err)
            self.assertIn(f"len={cwb.EXPECTED_SIZE}", err)
            self.assertIn("sha256=", err)

    def test_tampered_main_section_and_wrong_length_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bdir, _ = _copy_wasm_tree(root)
            main_p = bdir / "GuestWmWasm.lean"
            orig_main = main_p.read_text(encoding="utf-8")

            # 1. Tamper a byte in `guestWmSec1Payload` (same length, wrong digest).
            m = re.search(
                r"(def\s+guestWmSec1Payload\s*:[^=]+:=\s*\[[^\]]*?)(0x[0-9a-fA-F]+)",
                orig_main,
                re.S,
            )
            self.assertIsNotNone(m)
            val = int(m.group(2), 16) ^ 0x01
            bad_main = (
                orig_main[: m.start(2)] + f"0x{val:02x}" + orig_main[m.end(2) :]
            )
            main_p.write_text(bad_main, encoding="utf-8")
            rc1, _, err1 = _run_main(["--root", str(root)])
            self.assertEqual(rc1, 1)
            self.assertIn("FAIL:", err1)

            # 2. Wrong reconstructed length (append an extra byte to `guestWmSec1Payload`).
            longer_main = (
                orig_main[: m.end(2)] + ", 0x00" + orig_main[m.end(2) :]
            )
            main_p.write_text(longer_main, encoding="utf-8")
            rc2, _, err2 = _run_main(["--root", str(root)])
            self.assertEqual(rc2, 1)
            self.assertIn(f"len={cwb.EXPECTED_SIZE + 1} (exp {cwb.EXPECTED_SIZE})", err2)

    def test_metadata_and_structural_errors_raise(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bdir, gen_p = _copy_wasm_tree(root)
            main_p = bdir / "GuestWmWasm.lean"
            orig_main = main_p.read_text(encoding="utf-8")

            # 1. Missing size theorem anchor in `GuestWmWasm.lean`.
            main_p.write_text(
                orig_main.replace("guestWmWasmBytes.size = 225273", "guestWmWasmBytes.size = 0"),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "guestWmWasmBytes.size = 225273"):
                cwb.reconstruct_guest_wasm_bytes(root)
            main_p.write_text(orig_main, encoding="utf-8")

            # 2. CodeEntry length mismatch in a shard.
            s0 = bdir / "GuestWmWasmS00.lean"
            orig_s0 = s0.read_text(encoding="utf-8")
            m = re.search(
                r"(⟨)(\d+)(,\s*\[[^\]]+\],\s*unpackWords\s+)(\d+)(\s+w_\d+⟩)",
                orig_s0,
                re.S,
            )
            self.assertIsNotNone(m)
            bad_len = str(int(m.group(2)) + 1)
            s0.write_text(
                orig_s0[: m.start(2)] + bad_len + orig_s0[m.end(2) :], encoding="utf-8"
            )
            with self.assertRaisesRegex(ValueError, "length mismatch"):
                cwb.reconstruct_guest_wasm_bytes(root)
            s0.write_text(orig_s0, encoding="utf-8")

            # 3. Missing Wasm guest generator script.
            gen_p.unlink()
            with self.assertRaisesRegex(ValueError, "missing Wasm guest generator script"):
                cwb.reconstruct_guest_wasm_bytes(root)

    def test_low_level_helpers(self) -> None:
        with self.assertRaisesRegex(ValueError, "missing definition"):
            cwb._parse_hex_list("def other : List UInt8 := [0x01]", "missingName")
        with self.assertRaisesRegex(ValueError, "short word array"):
            cwb._unpack_words(16, [0x0102030405060708])
        self.assertEqual(cwb._unpack_words(4, [0x04030201]), b"\x01\x02\x03\x04")
        self.assertEqual(cwb._frame_sec(1, [0x02], b"\xaa\xbb"), b"\x01\x02\xaa\xbb")


if __name__ == "__main__":
    unittest.main()
