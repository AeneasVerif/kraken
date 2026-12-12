#!/usr/bin/env python3
"""Audit R104 PoC regression tests for `scripts/_bio_guard.py` and `check_bio_netlist_placeholder.sh`.

Covers ALL 14 directly verified R104 `/tmp` reproducers (`P0-3`, `P0-4`, `P0-5`), sibling
variants (`{- ... -}`, `; c`, `let x0 =`, non-ASCII UTF-8 raw-deflate prefix, ASCII cpio
after header line, Quoted-Printable, UTF-7), plus `P1-6` (commit-message Verilog/hierarchy
& Python call-wrapper self-script normalization) and `P1-7` (`timeout >= 120` in `_run_guard`).
"""
from __future__ import annotations

import base64
import inspect
import lzma
import quopri
import tempfile
import unittest
import zlib
from pathlib import Path

from scripts.test_check_bio_netlist_placeholder import (
    _git,
    _make_clean_repo,
    _run_guard,
)


class TestCheckBioNetlistPlaceholderR104(unittest.TestCase):
    """Audit R104 `P0-3`, `P0-4`, `P0-5`, `P1-6`, and `P1-7` regression tests."""

    def _assert_rejected(self, rel: str, body: bytes | str, expect: str, label: str = "") -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            p = repo / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            if isinstance(body, bytes):
                p.write_bytes(body)
            else:
                p.write_text(body, encoding="utf-8")
            _git(repo, "add", rel)
            res = _run_guard(repo)
            self.assertNotEqual(res.returncode, 0, f"expected R104 rejection for `{label or rel}`")
            self.assertIn(expect, res.stderr, f"missing `{expect}` in stderr for `{label or rel}`")

    def test_r104_p0_3_p0_4_p0_5_all_fourteen_reproducers_and_siblings(self) -> None:
        secret = b"module MB4SRLSDFCNQD (input CP, output Q1); assign Q1 = 1'b0; endmodule\n"
        xz_net = lzma.compress(secret * 12)
        b64_s = base64.b64encode(secret)
        b85_s = base64.b85encode(secret)
        b85_xz = base64.b85encode(xz_net)

        # P0-3: block comments (`/* */`, `/- -/`, `{- -}`), `;` asm comments, multi-word C/Rust
        # assignments (`const char *x0 =`, `let x0 =`), nested YAML (`a: b:`), unspaced `<chunk>//c`,
        # and spaced hex with block comments.
        b64_c_blk = b"\n".join(b64_s[i : i + 7] + b" /* c */" for i in range(0, len(b64_s), 7)) + b"\n"
        b64_lean_blk = b"\n".join(b64_s[i : i + 7] + b" /- c -/" for i in range(0, len(b64_s), 7)) + b"\n"
        b64_hs_blk = b"\n".join(b64_s[i : i + 7] + b" {- c -}" for i in range(0, len(b64_s), 7)) + b"\n"
        b64_semi = b"\n".join(b64_s[i : i + 7] + b" ; asm" for i in range(0, len(b64_s), 7)) + b"\n"
        b64_const = b"\n".join(f'const char *x{k} = "'.encode() + b64_s[i : i + 7] + b'";' for k, i in enumerate(range(0, len(b64_s), 7))) + b"\n"
        b64_let = b"\n".join(f'let x{k} = "'.encode() + b64_s[i : i + 7] + b'";' for k, i in enumerate(range(0, len(b64_s), 7))) + b"\n"
        b64_dbl_yaml = b"\n".join(b"a: b: " + b64_s[i : i + 7] for i in range(0, len(b64_s), 7)) + b"\n"
        b64_nows_eol = b"\n".join(b64_s[i : i + 7] + b"//c" for i in range(0, len(b64_s), 7)) + b"\n"
        shex_blk = b"\n".join(f"{secret[i]:02x} {secret[i+1]:02x} /* c */".encode() for i in range(0, len(secret) - 1, 2)) + b"\n"

        # P0-4: Base85/Ascii85 with `# <7ch>` comment prefix & `x0 = "<7ch>"` / `const char *x0 =` assign.
        b85_hash_pfx = b"\n".join(b"# " + b85_xz[i : i + 7] for i in range(0, len(b85_xz), 7)) + b"\n"
        b85_eq_assign = b"\n".join(f'x{k} = "'.encode() + b85_s[i : i + 7] + b'"' for k, i in enumerate(range(0, len(b85_s), 7))) + b"\n"
        b85_const_assign = b"\n".join(f'const char *x{k} = "'.encode() + b85_s[i : i + 7] + b'";' for k, i in enumerate(range(0, len(b85_s), 7))) + b"\n"

        # P0-5: 3-token spaced Base64, 4-hex-char groups, 135B `/* ... */` quoted gap, space-separated
        # `0xHH` & decimal arrays, low-entropy (<16 distinct bytes) octal-escaped raw-deflate in Base64,
        # non-ASCII UTF-8 >512B raw-deflate prefix, ASCII cpio after line 1, Quoted-Printable, & UTF-7.
        b64_3tok = b"\n".join(
            b" ".join(b64_s[i + j : i + j + 4] for j in (0, 4, 8) if i + j < len(b64_s))
            for i in range(0, len(b64_s), 12)
        ) + b"\n"
        hex_4grp = b"\n".join(
            b" ".join(secret.hex()[i + j : i + j + 4].encode() for j in range(0, 16, 4) if i + j < len(secret) * 2)
            for i in range(0, len(secret) * 2, 16)
        ) + b"\n"
        mid = len(b64_s) // 2
        b64_q135 = b'"' + b64_s[:mid] + b'" /* ' + (b"x" * 135) + b' */ "' + b64_s[mid:] + b'"\n'
        zerox_sp = b" ".join(f"0x{b:02x}".encode() for b in secret) + b"\n"
        dec_sp = b"[" + b" ".join(str(b).encode() for b in secret) + b"]\n"

        # Octal-escaped Verilog has ONLY 9 distinct bytes (`\` and `0..7`, < 16)!
        oct_payload = b"".join(f"\\{b:03o}".encode() for b in b"module MB4SRLSDFCNQD (input CP); endmodule\n")
        self.assertLess(len(set(oct_payload)), 16)
        co_oct = zlib.compressobj(level=9, wbits=-15)
        raw_oct = co_oct.compress(oct_payload) + co_oct.flush()

        # Non-ASCII UTF-8 prefix >512B before raw-deflate (`∀x→y` repeated).
        utf8_pfx = ("∀x → y; " * 80).encode("utf-8")
        self.assertGreater(len(utf8_pfx), 512)
        co_s = zlib.compressobj(level=9, wbits=-15)
        raw_s = co_s.compress(secret * 3) + co_s.flush()

        cpio_line2 = b"# comment\n" + b"070" + b"701" + b"0" * 104 + b"TRAILER!!!\n"
        qp_body = quopri.encodestring(secret).replace(b"module", b"=6D=6F=64=75=6C=65").replace(b"MB4SRL", b"=4D=42=34=53=52=4C")
        utf7_body = ("+" + base64.b64encode("module MB4SRLSDFCNQD (input CP);".encode("utf-16-be")).decode("ascii").rstrip("=") + "-\n").encode("ascii")

        cases: list[tuple[str, bytes, str]] = [
            ("docs/b64_c_blk_cmt.v", b64_c_blk, "MB4SRLSDFCNQD"),
            ("docs/b64_lean_blk_cmt.lean", b64_lean_blk, "MB4SRLSDFCNQD"),
            ("docs/b64_hs_blk_cmt.hs", b64_hs_blk, "MB4SRLSDFCNQD"),
            ("docs/b64_semi_cmt.s", b64_semi, "MB4SRLSDFCNQD"),
            ("docs/b64_const_assign.c", b64_const, "MB4SRLSDFCNQD"),
            ("docs/b64_let_assign.rs", b64_let, "MB4SRLSDFCNQD"),
            ("docs/b64_double_yaml.yml", b64_dbl_yaml, "MB4SRLSDFCNQD"),
            ("docs/b64_no_ws_eol.txt", b64_nows_eol, "MB4SRLSDFCNQD"),
            ("docs/shex_blk_cmt.c", shex_blk, "MB4SRLSDFCNQD"),
            ("docs/b85_hash_prefix.txt", b85_hash_pfx, "forbidden compressed/archive"),
            ("docs/b85_eq_assign.py", b85_eq_assign, "MB4SRLSDFCNQD"),
            ("docs/b85_const_assign.c", b85_const_assign, "MB4SRLSDFCNQD"),
            ("docs/b64_3tok_spaced.txt", b64_3tok, "MB4SRLSDFCNQD"),
            ("docs/hex_4char_grp.txt", hex_4grp, "MB4SRLSDFCNQD"),
            ("docs/b64_quoted_135_gap.txt", b64_q135, "MB4SRLSDFCNQD"),
            ("docs/zerox_space.txt", zerox_sp, "MB4SRLSDFCNQD"),
            ("docs/dec_space.txt", dec_sp, "MB4SRLSDFCNQD"),
            ("docs/rawdef_octal_lowset_b64.txt", base64.b64encode(raw_oct) + b"\n", "raw-deflate"),
            ("docs/rawdef_utf8_pfx_b64.txt", base64.b64encode(utf8_pfx + raw_s) + b"\n", "raw-deflate"),
            ("docs/cpio_after_line.txt", cpio_line2, "forbidden compressed/archive"),
            ("docs/qp_secret.txt", qp_body, "MB4SRLSDFCNQD"),
            ("docs/utf7_secret.txt", utf7_body, "MB4SRLSDFCNQD"),
        ]
        for rel, body, expect in cases:
            with self.subTest(r104=rel):
                self._assert_rejected(rel, body, expect)

    def test_r104_p1_6_and_p1_7_commit_verilog_call_wrapper_and_timeout(self) -> None:
        # 1. P1-6: commit message with `wire a, b; assign a = b; bio_bdma_I_rbif_foo` rejected.
        for msg, expect in (
            ("wire a, b; assign a = b; bio_bdma_I_rbif_foo", "bio_bdma_I_rbif_foo"),
            ("wire a, b; assign a = b;", "Verilog wire/assign statements"),
            ("wire a; CKLNQD", "Verilog wire/assign statements"),
        ):
            with self.subTest(cmt=msg), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                _git(repo, "commit", "--allow-empty", "-q", "-m", msg)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"commit `{msg}` must fail")
                self.assertIn(expect, res.stderr)

        # 2. P1-6: self-script Python call wrapper (`x.append("module ...")`) & `_bio_guard_decoders.py` 0/0/0/0 cap.
        m, inp, outp, wr, asg, em = "mod" + "ule", "in" + "put", "out" + "put", "wi" + "re", "ass" + "ign", "end" + "module"
        self._assert_rejected(
            "scripts/test_check_bio_netlist_placeholder.py",
            f'x.append("{m} secret_bio({inp} a, {outp} b); {wr} w; {asg} b=a; {em}")\n',
            "behavioral Verilog block",
            label="call_wrapper_1line",
        )
        self._assert_rejected(
            "scripts/_bio_guard_decoders.py",
            f'x = "{m} MB4SRLSDFCNQD ({inp} CP); {em}"\n',
            "Verilog module/interface headers (> 0 guard-script cap)",
            label="decoders_zero_cap",
        )

        # 3. P1-7: `_run_guard` default timeout >= 120s so cold full-repo scans never TimeoutExpired.
        sig = inspect.signature(_run_guard)
        self.assertIn("timeout", sig.parameters)
        self.assertGreaterEqual(sig.parameters["timeout"].default, 120)


if __name__ == "__main__":
    unittest.main()
