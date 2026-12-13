#!/usr/bin/env python3
"""Audit R104–R114 PoC regression tests for `scripts/_bio_guard.py`.

Covers ALL R104 (`P0-3..5`, `P1-6..7`), R106 (`P0-1`), R107 (`P0-2`), R108 (`P1`),
R109 (`P1-1`), R110 (`P1-1`), R111 (`P1-2..5`, `P2-4`), R112 (`P1-2`), R113 (`P1-2`, `P2-1`),
AND R114 (`P2`).
"""
from __future__ import annotations

import base64
import inspect
import lzma
import quopri
import sys
import tempfile
import unittest
import zlib
from pathlib import Path

_REPO_ROOT = str(Path(__file__).resolve().parent.parent)
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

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

    def test_r106_p0_1_semicolon_unspaced_comments_and_block_interiors(self) -> None:
        secret = b"module MB4SRLSDFCNQD (input CP, output Q1); assign Q1 = 1'b0; endmodule\n"
        xz_net = lzma.compress(secret * 12)
        b64_xz = base64.b64encode(xz_net)
        b32_xz = base64.b32encode(xz_net)
        hex_xz = xz_net.hex().encode("ascii")
        b85_xz = base64.b85encode(xz_net)
        b64_s = base64.b64encode(secret)
        b32_s = base64.b32encode(secret)
        hex_s = secret.hex().encode("ascii")
        b85_s = base64.b85encode(secret)
        self.assertTrue(b64_xz.startswith(b"/"))  # xz Base64 starts with `/`; `//` must not eat it!

        def _wrap(pfx: bytes, data: bytes, w: int = 24, sfx: bytes = b"") -> bytes:
            return b"\n".join(pfx + data[i : i + w] + sfx for i in range(0, len(data), w)) + b"\n"

        mid = len(b64_s) // 2
        cases: list[tuple[str, bytes, str]] = [
            # All 8 exact Audit R106 `P0-1` `/tmp` reproducers (24-char wrapped xz-compressed secret):
            ("docs/semi_b64.s", _wrap(b"; ", b64_xz), "forbidden compressed/archive"),
            ("docs/semi_b32.s", _wrap(b"; ", b32_xz), "forbidden compressed/archive"),
            ("docs/semi_hex.s", _wrap(b"; ", hex_xz), "forbidden compressed/archive"),
            ("docs/semi_b85.s", _wrap(b"; ", b85_xz), "forbidden compressed/archive"),
            ("docs/hash_nospace_b85.py", _wrap(b"#", b85_xz), "forbidden compressed/archive"),
            ("docs/slash_nospace_b85.c", _wrap(b"//", b85_xz), "forbidden compressed/archive"),
            ("docs/dash_nospace_b85.lean", _wrap(b"--", b85_xz), "forbidden compressed/archive"),
            ("docs/semi_nospace_b85.s", _wrap(b";", b85_xz), "forbidden compressed/archive"),
            # Sibling comment-prefix, EOL-comment, assignment, YAML-list, and block-comment-interior vectors:
            ("docs/semi_nospace_b64.s", _wrap(b";", b64_xz), "forbidden compressed/archive"),
            ("docs/dbl_semi_b64_eol.s", _wrap(b";; ", b64_xz, 24, b" ; asm"), "forbidden compressed/archive"),
            ("docs/slash_nospace_b64_xz.c", _wrap(b"//", b64_xz), "forbidden compressed/archive"),
            ("docs/rust_doc_b64.rs", _wrap(b"/// ", b64_xz), "forbidden compressed/archive"),
            ("docs/pct_b64.tex", _wrap(b"% ", b64_xz), "forbidden compressed/archive"),
            ("docs/pct_nospace_b85.erl", _wrap(b"%", b85_xz), "forbidden compressed/archive"),
            ("docs/gt_nospace_b85.md", _wrap(b">", b85_xz), "forbidden compressed/archive"),
            ("docs/yaml_list_b64.yml", _wrap(b"- ", b64_xz), "forbidden compressed/archive"),
            ("docs/yaml_list_b85.yml", _wrap(b"- ", b85_xz), "forbidden compressed/archive"),
            ("docs/unspaced_eq_b64.env", b"\n".join(f"x{k}=".encode() + b64_s[i : i + 12] for k, i in enumerate(range(0, len(b64_s), 12))) + b"\n", "MB4SRLSDFCNQD"),
            ("docs/unspaced_eq_hex.env", b"\n".join(f"x{k}=".encode() + hex_s[i : i + 12] for k, i in enumerate(range(0, len(hex_s), 12))) + b"\n", "MB4SRLSDFCNQD"),
            ("docs/hex_nows_eol.c", _wrap(b"", hex_s, 16, b"//c more"), "MB4SRLSDFCNQD"),
            ("docs/b32_nows_eol.c", _wrap(b"", b32_s, 16, b"--c more"), "MB4SRLSDFCNQD"),
            ("docs/b85_nows_eol.c", _wrap(b"", b85_s, 16, b"//c more"), "MB4SRLSDFCNQD"),
            ("docs/quoted_semi_gap.s", b'"' + b64_s[:mid] + b'" ; asm\n"' + b64_s[mid:] + b'"\n', "MB4SRLSDFCNQD"),
            ("docs/inside_c_blk_star.c", b"/*\n" + _wrap(b" * ", b64_xz) + b" */\n", "forbidden compressed/archive"),
            ("docs/inside_lean_blk_b85.lean", b"/-\n" + _wrap(b"", b85_xz) + b"-/\n", "forbidden compressed/archive"),
            ("docs/inside_html_blk_b64.md", b"<!--\n" + _wrap(b"", b64_xz) + b"-->\n", "forbidden compressed/archive"),
            ("docs/perline_c_blk_b64.c", _wrap(b"/* ", b64_s, 7, b" */"), "MB4SRLSDFCNQD"),
            ("docs/b85_bare_special_lead.txt", b"\n".join(b85_xz[i : i + 5] for i in range(0, len(b85_xz), 5)) + b"\n", "forbidden compressed/archive"),
        ]
        for rel, body, expect in cases:
            with self.subTest(r106=rel):
                self._assert_rejected(rel, body, expect)

    def test_r107_p0_2_all_sixteen_reproducers_and_siblings(self) -> None:
        secret = b"module MB4SRLSDFCNQD (input CP, output Q1); assign Q1 = 1'b0; endmodule\n"
        xz_net = lzma.compress(secret * 12)
        b64_xz = base64.b64encode(xz_net)
        b32_xz = base64.b32encode(xz_net)
        hex_xz = xz_net.hex().encode("ascii")
        b85_xz = base64.b85encode(xz_net)
        a85_xz = base64.a85encode(xz_net)
        a85_z_xz = base64.a85encode(b"\x00\x00\x00\x00" + xz_net)
        self.assertTrue(a85_z_xz.startswith(b"z"))
        co = zlib.compressobj(level=9, wbits=-15)
        raw_def = co.compress(secret * 4) + co.flush()

        def _wrap(pfx: bytes, data: bytes, w: int = 24, sfx: bytes = b"") -> bytes:
            return b"\n".join(pfx + data[i : i + w] + sfx for i in range(0, len(data), w)) + b"\n"

        def _spaced20(data: bytes) -> bytes:
            toks = [data[i : i + 20] for i in range(0, len(data), 20)]
            return b"\n".join(b" ".join(toks[i : i + 2]) for i in range(0, len(toks), 2)) + b"\n"

        # Pad `xz_net` to multiple of 4 for uint32_t / 8 for uint64_t tables.
        xz4 = xz_net + b"\x00" * ((-len(xz_net)) % 4)
        u32_be = [int.from_bytes(xz4[i : i + 4], "big") for i in range(0, len(xz4), 4)]
        u32_le = [int.from_bytes(xz4[i : i + 4], "little") for i in range(0, len(xz4), 4)]
        u32_be_c = b"const uint32_t tbl[] = {\n" + b",\n".join(
            b", ".join(f"0x{w:08x}".encode() for w in u32_be[i : i + 4]) for i in range(0, len(u32_be), 4)
        ) + b"\n};\n"
        u32_le_cmt_c = b"\n".join(
            b", ".join(f"0x{w:08x}U".encode() for w in u32_le[i : i + 4]) + b", // row"
            for i in range(0, len(u32_le), 4)
        ) + b"\n"

        cases: list[tuple[str, bytes, str]] = [
            # 1. `b85_unspaced_eq`: `x0=<b85_20ch>`
            ("docs/b85_unspaced_eq.env", b"\n".join(f"x{k}=".encode() + b85_xz[i : i + 20] for k, i in enumerate(range(0, len(b85_xz), 20))) + b"\n", "forbidden compressed/archive"),
            # 2. `lean_assign_coloneq`: `let c0 := "<b64_24ch>"` (+ typed `def c0 : String :=`)
            ("docs/lean_assign_coloneq.lean", b"\n".join(f'let c{k} := "'.encode() + b64_xz[i : i + 24] + b'"' for k, i in enumerate(range(0, len(b64_xz), 24))) + b"\n", "forbidden compressed/archive"),
            ("docs/lean_typed_def.lean", b"\n".join(f'def c{k} : String := "'.encode() + b64_xz[i : i + 24] + b'"' for k, i in enumerate(range(0, len(b64_xz), 24))) + b"\n", "forbidden compressed/archive"),
            # 3. `py_plus_eq`: `s += "<b64_24ch>"` (+ `s .=` & `s <<`)
            ("docs/py_plus_eq.py", b"\n".join(b's += "' + b64_xz[i : i + 24] + b'"' for i in range(0, len(b64_xz), 24)) + b"\n", "forbidden compressed/archive"),
            ("docs/cpp_stream_shift.cc", b"\n".join(b's << "' + b64_xz[i : i + 24] + b'"' for i in range(0, len(b64_xz), 24)) + b"\n", "forbidden compressed/archive"),
            # 4. `eol_comment_after_code`: `x = 1 # <b64_24ch>` (+ `x = 1; // <b85_24ch>` & `nop; <b64>`)
            ("docs/eol_comment_after_code.py", b"\n".join(f"x{k} = {k} # ".encode() + b64_xz[i : i + 24] for k, i in enumerate(range(0, len(b64_xz), 24))) + b"\n", "forbidden compressed/archive"),
            ("docs/eol_comment_c_b85.c", b"\n".join(f"int x{k} = {k}; // ".encode() + b85_xz[i : i + 24] for k, i in enumerate(range(0, len(b85_xz), 24))) + b"\n", "forbidden compressed/archive"),
            # 5. `c_backslash_cont`: `<b64_24ch>\` (+ `<b85_24ch>\`)
            ("docs/c_backslash_cont.c", _wrap(b"", b64_xz, 24, b"\\"), "forbidden compressed/archive"),
            ("docs/c_backslash_b85.c", _wrap(b"", b85_xz, 24, b"\\"), "forbidden compressed/archive"),
            # 6. `nested_blk_lean`: `/-\n<b64_24ch> /- x -/\n-/` (+ nested Haskell `{- ... {- x -} ... -}`)
            ("docs/nested_blk_lean.lean", b"/-\n" + _wrap(b"", b64_xz, 24, b" /- x -/") + b"-/\n", "forbidden compressed/archive"),
            ("docs/nested_blk_hs.hs", b"{-\n" + _wrap(b"", b64_xz, 24, b" {- x -}") + b"-}\n", "forbidden compressed/archive"),
            # 7. `hex_0x_underscore`: `0x<hex_20ch>_` (+ Verilog `64'h<hex>`)
            ("docs/hex_0x_underscore.rs", _wrap(b"0x", hex_xz, 20, b"_"), "forbidden compressed/archive"),
            ("docs/verilog_hex_lines.txt", _wrap(b"64'h", hex_xz, 16, b""), "forbidden compressed/archive"),
            # 8. `bytes_lit_list`: `[b"<b64_24ch>", ...]` (+ `s += b"<b64_24ch>"`)
            ("docs/bytes_lit_list.py", b"[\n" + _wrap(b'  b"', b64_xz, 24, b'",') + b"]\n", "forbidden compressed/archive"),
            ("docs/bytes_lit_plus_eq.py", _wrap(b's += b"', b64_xz, 24, b'"'), "forbidden compressed/archive"),
            # 9. `dot_concat`: `"<b64_24ch>".\n"<b64_24ch>"` (+ Haskell `<>`)
            ("docs/dot_concat.php", b".\n".join(b'"' + b64_xz[i : i + 24] + b'"' for i in range(0, len(b64_xz), 24)) + b"\n", "forbidden compressed/archive"),
            ("docs/diamond_concat.hs", b" <>\n".join(b'"' + b64_xz[i : i + 24] + b'"' for i in range(0, len(b64_xz), 24)) + b"\n", "forbidden compressed/archive"),
            # 10 & 11. `spaced_b64_20`, `spaced_b32_20`: `<20ch> <20ch>` per line
            ("docs/spaced_b64_20.txt", _spaced20(b64_xz), "forbidden compressed/archive"),
            ("docs/spaced_b32_20.txt", _spaced20(b32_xz), "forbidden compressed/archive"),
            # 12. `b85_unspaced_dashdash_6ch`: `<b85_6ch>--c` per line
            ("docs/b85_unspaced_dashdash_6ch.lean", _wrap(b"", b85_xz, 6, b"--c"), "forbidden compressed/archive"),
            # 13. `a85_unspaced_slashslash`: `<a85_24ch>//c` per line
            ("docs/a85_unspaced_slashslash.c", _wrap(b"", a85_xz, 24, b"//c"), "forbidden compressed/archive"),
            # 14. `a85_z_bare`: bare wrapped `a85encode(b"\0"*4 + xz)` (width 24 & width 7)
            ("docs/a85_z_bare_24.txt", _wrap(b"", a85_z_xz, 24), "forbidden compressed/archive"),
            ("docs/a85_z_bare_7.txt", _wrap(b"", a85_z_xz, 7), "forbidden compressed/archive"),
            # 15. `rawdef_512_ff`: `b64(A*512 + \xff + B*100 + raw_deflate)` (+ >4 KiB prefix!)
            ("docs/rawdef_512_ff.txt", base64.b64encode(b"A" * 512 + b"\xff" + b"B" * 100 + raw_def) + b"\n", "raw-deflate"),
            ("docs/rawdef_5000_ff.txt", base64.b64encode(b"A" * 5000 + b"\xff" + b"B" * 100 + raw_def) + b"\n", "raw-deflate"),
            # 16. `u32_0x_array`: `0xfd377a58, 0x...` C uint32 table (BE & commented LE)
            ("docs/u32_0x_array_be.c", u32_be_c, "forbidden compressed/archive"),
            ("docs/u32_0x_array_le_cmt.c", u32_le_cmt_c, "forbidden compressed/archive"),
        ]
        for rel, body, expect in cases:
            with self.subTest(r107=rel):
                self._assert_rejected(rel, body, expect)

    def test_r108_p1_string_literal_wrappers_and_raw_strings(self) -> None:
        secret = b"module bio_bdma_wrap (input CP, output Q); CKLNQDD1 u0 (.CP(CP), .Q(Q)); endmodule\n"
        xz_net = lzma.compress(secret * 10)
        b64_xz = base64.b64encode(xz_net)
        b85_s = base64.b85encode(secret)
        b85_xz = base64.b85encode(xz_net)
        a85_s = base64.a85encode(secret)

        def _wrap(pfx: bytes, data: bytes, w: int = 20, sfx: bytes = b"") -> bytes:
            return b"\n".join(pfx + data[i : i + w] + sfx for i in range(0, len(data), w)) + b"\n"

        def _concat_assign(data: bytes, op: bytes, q: bytes = b'"', w: int = 20) -> bytes:
            chunks = [data[i : i + w] for i in range(0, len(data), w)]
            lines = [b"s = " + q + chunks[0] + q + b" " + op]
            for c in chunks[1:-1]:
                lines.append(q + c + q + b" " + op)
            lines.append(q + chunks[-1] + q)
            return b"\n".join(lines) + b"\n"

        # Same-line multi-chunk Base85 concat (`"<12ch>" + "<12ch>"`)
        b85_same_line_pairs = b"\n".join(
            b" + ".join(b'"' + b85_xz[i + j : i + j + 12] + b'"' for j in (0, 12) if i + j < len(b85_xz))
            for i in range(0, len(b85_xz), 24)
        ) + b"\n"

        cases: list[tuple[str, bytes, str]] = [
            # All 5 exact Audit R108 `P1` reproduced vectors (20-char chunks):
            ("docs/r108_b85_parens.py", _wrap(b'("', b85_s, 20, b'")'), "CKLNQDD1"),
            ("docs/r108_b85_plus_concat.py", _concat_assign(b85_s, b"+"), "CKLNQDD1"),
            ("docs/r108_b85_diamond_concat.lean", _concat_assign(b85_s, b"<>"), "CKLNQDD1"),
            ("docs/r108_b85_rust_raw.rs", _wrap(b'r#"', b85_s, 20, b'"#'), "CKLNQDD1"),
            ("docs/r108_a85_plus_concat.py", _concat_assign(a85_s, b"+"), "CKLNQDD1"),
            # Sibling string-literal & expression-wrapper variants (Base85, Ascii85, Base64):
            ("docs/r108_b85_rust_raw2.rs", _wrap(b'r##"', b85_xz, 20, b'"##,'), "forbidden compressed/archive"),
            ("docs/r108_b85_rust_braw.rs", _wrap(b'br#"', b85_xz, 20, b'"# +'), "forbidden compressed/archive"),
            ("docs/r108_b64_rust_raw_ml.rs", _wrap(b'r#"', b64_xz, 24, b'"#,'), "forbidden compressed/archive"),
            ("docs/r108_b64_rust_raw_1l.rs", b"[" + b", ".join(b'r#"' + b64_xz[i : i + 24] + b'"#' for i in range(0, len(b64_xz), 24)) + b"]\n", "forbidden compressed/archive"),
            ("docs/r108_b85_cpp_raw.cc", _wrap(b'R"tag(', b85_xz, 20, b')tag"'), "forbidden compressed/archive"),
            ("docs/r108_b85_triple_q.py", _wrap(b'"""', b85_xz, 20, b'""" +'), "forbidden compressed/archive"),
            ("docs/r108_b85_backtick.js", _wrap(b"`", b85_xz, 20, b"` +"), "forbidden compressed/archive"),
            ("docs/r108_b85_leading_plus.py", b's = ("' + b85_xz[:20] + b'"\n' + _wrap(b'  + "', b85_xz[20:], 20, b'"') + b")\n", "forbidden compressed/archive"),
            ("docs/r108_a85_rust_raw.rs", _wrap(b'r#"', a85_s, 20, b'"#'), "CKLNQDD1"),
            ("docs/r108_b85_same_line_pairs.py", b85_same_line_pairs, "forbidden compressed/archive"),
        ]
        for rel, body, expect in cases:
            with self.subTest(r108=rel):
                self._assert_rejected(rel, body, expect)

    def test_r109_p1_1_nospace_concat_raw_concat_and_call_wrappers(self) -> None:
        secret = b"module bio_bdma_wrap (input CP, output Q); CKLNQDD1 u0 (.CP(CP), .Q(Q)); endmodule\n"
        xz_net = lzma.compress(secret * 10)
        b64_xz = base64.b64encode(xz_net)
        b85_s = base64.b85encode(secret)
        b85_xz = base64.b85encode(xz_net)
        a85_s = base64.a85encode(secret)

        def _pairs(data: bytes, pfx: bytes, sep: bytes, sfx: bytes, w: int = 12) -> bytes:
            return b"\n".join(
                sep.join(pfx + data[i + j : i + j + w] + sfx for j in (0, w) if i + j < len(data))
                for i in range(0, len(data), 2 * w)
            ) + b"\n"

        def _wrap(pfx: bytes, data: bytes, w: int = 20, sfx: bytes = b"") -> bytes:
            return b"\n".join(pfx + data[i : i + w] + sfx for i in range(0, len(data), w)) + b"\n"

        cases: list[tuple[str, bytes, str]] = [
            # All 6 exact Audit R109 `P1-1` reproduced vectors:
            ("docs/r109_b85_nospace_plus.py", _pairs(b85_s, b'"', b"+", b'"'), "CKLNQDD1"),
            ("docs/r109_b85_adjacent_dq.c", _pairs(b85_s, b'"', b"", b'"'), "CKLNQDD1"),
            ("docs/r109_b85_backtick_concat.js", _pairs(b85_s, b"`", b" + ", b"`"), "CKLNQDD1"),
            ("docs/r109_b85_rust_raw_concat.rs", _pairs(b85_s, b'r#"', b" + ", b'"#'), "CKLNQDD1"),
            ("docs/r109_b85_return_stmt.c", _wrap(b'return "', b85_s, 20, b'";'), "CKLNQDD1"),
            ("docs/r109_b85_emit_call.c", _wrap(b'emit("', b85_s, 20, b'");'), "CKLNQDD1"),
            # Sibling Ascii85, Base64, C++11 raw concat, triple-quote concat, method/multi-arg call wrappers:
            ("docs/r109_a85_nospace_plus.py", _pairs(a85_s, b'"', b"+", b'"'), "CKLNQDD1"),
            ("docs/r109_a85_emit_call.c", _wrap(b'emit("', a85_s, 20, b'");'), "CKLNQDD1"),
            ("docs/r109_b85_rust_raw2_nospace.rs", _pairs(b85_xz, b'r##"', b"+", b'"##'), "forbidden compressed/archive"),
            ("docs/r109_b85_cpp_raw_concat.cc", _pairs(b85_xz, b'R"(', b" + ", b')"'), "forbidden compressed/archive"),
            ("docs/r109_b85_triple_q_concat.py", _pairs(b85_xz, b'"""', b"+", b'"""'), "forbidden compressed/archive"),
            ("docs/r109_b85_method_call.rs", _wrap(b'buf.push_str("', b85_xz, 20, b'");'), "forbidden compressed/archive"),
            ("docs/r109_b85_fprintf_2arg.c", _wrap(b'fprintf(fp, "', b85_xz, 20, b'");'), "forbidden compressed/archive"),
            ("docs/r109_b64_return_stmt.c", _wrap(b'return "', b64_xz, 24, b'";'), "forbidden compressed/archive"),
            ("docs/r109_b64_emit_call.c", _wrap(b'emit("', b64_xz, 24, b'");'), "forbidden compressed/archive"),
        ]
        for rel, body, expect in cases:
            with self.subTest(r109=rel):
                self._assert_rejected(rel, body, expect)

    def test_r110_p1_1_unified_line_string_literal_extraction(self) -> None:
        secret = b"module bio_bdma_wrap (input CP, output Q); CKLNQDD1 u0 (.CP(CP), .Q(Q)); endmodule\n"
        xz_net = lzma.compress(secret * 10)
        b64_xz = base64.b64encode(xz_net)
        b85_s = base64.b85encode(secret)
        b85_xz = base64.b85encode(xz_net)
        a85_s = base64.a85encode(secret)

        def _wrap(pfx: bytes, data: bytes, w: int = 20, sfx: bytes = b"") -> bytes:
            return b"\n".join(pfx + data[i : i + w] + sfx for i in range(0, len(data), w)) + b"\n"

        def _pairs(data: bytes, fmt_pair: tuple[bytes, bytes, bytes], w: int = 12) -> bytes:
            pre, mid, post = fmt_pair
            lines = []
            for i in range(0, len(data), 2 * w):
                c1 = data[i : i + w]
                c2 = data[i + w : i + 2 * w]
                if c2:
                    lines.append(pre + c1 + mid + c2 + post)
                else:
                    lines.append(pre + c1 + post)
            return b"\n".join(lines) + b"\n"

        cases: list[tuple[str, bytes, str]] = [
            # All Audit R110 `P1-1` reproduced vectors (items 1, 2, 3):
            ("docs/r110_emit_b85_unspaced_slash.c", _wrap(b'emit("', b85_s, 20, b'");//c'), "CKLNQDD1"),
            ("docs/r110_return_b85_unspaced_dash.lean", _wrap(b'return "', b85_s, 20, b'";--c'), "CKLNQDD1"),
            ("docs/r110_emit_b85_quoted_cmt.c", _wrap(b'emit("', b85_s, 20, b'");--"note"'), "CKLNQDD1"),
            ("docs/r110_rust_macro_emit.rs", _wrap(b'emit!("', b85_s, 20, b'");'), "CKLNQDD1"),
            ("docs/r110_rust_macro_concat.rs", _pairs(b85_s, (b'emit!(concat!("', b'", "', b'"));')), "CKLNQDD1"),
            ("docs/r110_write_trailing_arg_b85.c", _wrap(b'write(fd, "', b85_s, 20, b'", 20);'), "CKLNQDD1"),
            ("docs/r110_write_trailing_arg_b64.c", _wrap(b'write(fd, "', b64_xz, 24, b'", 24);'), "forbidden compressed/archive"),
            ("docs/r110_printf_fmt_b85.c", _wrap(b'printf("%s", "', b85_s, 20, b'");'), "CKLNQDD1"),
            ("docs/r110_println_braces_b85.rs", _wrap(b'println!("{}", "', b85_xz, 20, b'");'), "forbidden compressed/archive"),
            ("docs/r110_multi_call_b85.c", _pairs(b85_s, (b'emit("', b'"); emit("', b'");')), "CKLNQDD1"),
            ("docs/r110_multi_call_b64.c", _pairs(b64_xz, (b'emit("', b'"); emit("', b'");')), "forbidden compressed/archive"),
            ("docs/r110_method_into_b85.rs", _wrap(b'"', b85_s, 20, b'".into(),'), "CKLNQDD1"),
            ("docs/r110_csharp_verbatim_b85.cs", _wrap(b'@"', b85_s, 20, b'" +'), "CKLNQDD1"),
            # Structural sibling vectors (keyword arg w/ `=`, JSON dict, if-block, Ascii85):
            ("docs/r110_py_kwarg_eq_b85.py", _wrap(b'write(fd, "', b85_xz, 20, b'", n = 20 + 1)'), "forbidden compressed/archive"),
            ("docs/r110_json_kv_b85.json", b"\n".join(f'{{"k{k}": "'.encode() + b85_xz[i : i + 20] + b'"},' for k, i in enumerate(range(0, len(b85_xz), 20))) + b"\n", "forbidden compressed/archive"),
            ("docs/r110_if_block_emit_a85.c", _wrap(b'if (ok) { emit("', a85_s, 20, b'"); }'), "CKLNQDD1"),
        ]
        for rel, body, expect in cases:
            with self.subTest(r110=rel):
                self._assert_rejected(rel, body, expect)

    def test_r111_p1_2_to_p1_5_and_p2_4_all_eighteen_reproducers(self) -> None:
        secret = b"module bio_bdma_wrap (input CP, output Q); CKLNQDD1 u0 (.CP(CP), .Q(Q)); endmodule\n"
        xz_net = lzma.compress(secret * 10)
        co = zlib.compressobj(level=9, wbits=-15)
        raw_def = co.compress(secret * 4) + co.flush()
        b64_xz = base64.b64encode(xz_net)
        b85_xz = base64.b85encode(xz_net)
        b85_rd = base64.b85encode(raw_def)
        a85_rd = base64.a85encode(raw_def)

        def _wrap(pfx: bytes, data: bytes, w: int = 20, sfx: bytes = b"") -> bytes:
            return b"\n".join(pfx + data[i : i + w] + sfx for i in range(0, len(data), w)) + b"\n"

        # C-escaped Ascii85 (`\` -> `\\`, `"` -> `\"`)
        a85_c_esc = b"\n".join(
            b'emit("' + a85_rd[i : i + 20].replace(b"\\", b"\\\\").replace(b'"', b'\\"') + b'");'
            for i in range(0, len(a85_rd), 20)
        ) + b"\n"

        # Rust 0-hash raw string ending in `\` paired with second emit
        rust_r0_bs = b"\n".join(
            b'emit(r"' + b85_xz[i : i + 19] + b'\\"); emit("' + b85_xz[i + 19 : i + 39] + b'");'
            for i in range(0, len(b85_xz), 39)
        ) + b"\n"

        # JS template interpolation `${""}` splitting 20-char chunks
        js_tmpl_empty = b"\n".join(
            b"emit(`" + b85_xz[i : i + 10] + b'${""}' + b85_xz[i + 10 : i + 20] + b"`);"
            for i in range(0, len(b85_xz), 20)
        ) + b"\n"

        cases: list[tuple[str, bytes, str]] = [
            # R111-P1-2 (4 multi-line string literals):
            ("docs/r111_ml_triple_b85.py", b's = """' + _wrap(b"", b85_xz, 20) + b'"""\n', "forbidden compressed/archive"),
            ("docs/r111_ml_rust_raw_b64.rs", b'let s = r#"' + _wrap(b"", b64_xz, 22) + b'"#;\n', "forbidden compressed/archive"),
            ("docs/r111_ml_backtick_b85.js", b"const s = `" + _wrap(b"", b85_xz, 20) + b"`;\n", "forbidden compressed/archive"),
            ("docs/r111_ml_cpp_raw_b64.cc", b'const char* s = R"(' + _wrap(b"", b64_xz, 22) + b')";\n', "forbidden compressed/archive"),
            # R111-P1-3 (2 in-string comment-char truncations):
            ("docs/r111_instring_pct.c", _wrap(b'printf("val = %s", "', b85_xz, 20, b'");'), "forbidden compressed/archive"),
            ("docs/r111_instring_hash.c", _wrap(b'emit("tag #1", "', b85_xz, 20, b'");'), "forbidden compressed/archive"),
            # R111-P1-4 (6 multi-literal / unspaced `#` / quoted-note comment / floor-div):
            ("docs/r111_trailing_kwarg_b85.py", _wrap(b'write("', b85_xz, 20, b'", mode="w")'), "forbidden compressed/archive"),
            ("docs/r111_json_key_b85.json", _wrap(b'{"', b85_xz, 20, b'": "v"},'), "forbidden compressed/archive"),
            ("docs/r111_prefix_tag_b64.c", _wrap(b'emit("k", "', b64_xz, 24, b'");'), "forbidden compressed/archive"),
            ("docs/r111_unspaced_hash_qcmt.py", _wrap(b'emit("', b85_xz, 20, b'")#"note"'), "forbidden compressed/archive"),
            ("docs/r111_quoted_note_bare_b64.py", _wrap(b'# "note" ', b64_xz, 24, b""), "forbidden compressed/archive"),
            ("docs/r111_floor_div_b85.py", _wrap(b'emit(4//2, 6//2, "', b85_xz, 20, b'")'), "forbidden compressed/archive"),
            # R111-P1-5 (4 Lean prime / C-escaped Ascii85 / Rust 0-hash `r"\"` / JS `${""}`):
            ("docs/r111_lean_primed_vars.lean", _wrap(b'foo(c\', "', b85_xz, 20, b'", d\')'), "forbidden compressed/archive"),
            ("docs/r111_c_escaped_a85.c", a85_c_esc, "raw-deflate"),
            ("docs/r111_rust_r0_backslash.rs", rust_r0_bs, "forbidden compressed/archive"),
            ("docs/r111_js_tmpl_empty.js", js_tmpl_empty, "forbidden compressed/archive"),
            # R111-P2-4 (2 bare `---c` / `///c` Track 4 EOL comments):
            ("docs/r111_b85_triple_dash_eol.lean", _wrap(b"", b85_rd, 20, b"---c"), "raw-deflate"),
            ("docs/r111_a85_triple_slash_eol.c", _wrap(b"", a85_rd, 20, b"///c"), "raw-deflate"),
        ]
        for rel, body, expect in cases:
            with self.subTest(r111=rel):
                self._assert_rejected(rel, body, expect)

    def test_r112_p1_2_fenced_ml_backslash_csharp_and_middle_columns(self) -> None:
        secret = b"module bio_bdma_wrap (input CP, output Q); CKLNQDD1 u0 (.CP(CP), .Q(Q)); endmodule\n"
        xz_net = lzma.compress(secret * 10)
        b64_xz = base64.b64encode(xz_net)
        b85_xz = base64.b85encode(xz_net)
        a85_xz = base64.a85encode(xz_net)

        def _wrap(pfx: bytes, data: bytes, w: int = 20, sfx: bytes = b"") -> bytes:
            return b"\n".join(pfx + data[i : i + w] + sfx for i in range(0, len(data), w)) + b"\n"

        # C/Python `\`-continued multi-line `"..."` and `'...'` (incl. C-escaped Ascii85)
        c_bs_b85 = b'const char *s = "' + b"\\\n".join(b85_xz[i : i + 20] for i in range(0, len(b85_xz), 20)) + b'";\n'
        py_bs_sq = b"s = '" + b"\\\n".join(b85_xz[i : i + 20] for i in range(0, len(b85_xz), 20)) + b"'\n"
        c_bs_a85_esc = (
            b'const char *s = "'
            + b"\\\n".join(
                a85_xz[i : i + 20].replace(b"\\", b"\\\\").replace(b'"', b'\\"') for i in range(0, len(a85_xz), 20)
            )
            + b'";\n'
        )
        # C# multi-line verbatim `@"..."` (incl. `""`-escaped Ascii85)
        cs_ml_b85 = b'string s = @"' + _wrap(b"", b85_xz, 20) + b'";\n'
        cs_ml_a85 = b'string s = @"' + _wrap(b"", a85_xz.replace(b'"', b'""'), 20) + b'";\n'

        cases: list[tuple[str, bytes, str]] = [
            # 1. Markdown fenced code blocks hiding multi-line literals (3- & 4-backtick fences):
            ("docs/r112_fenced_py_triple_b85.md", b'```python\ns = """' + _wrap(b"", b85_xz, 20) + b'"""\n```\n', "forbidden compressed/archive"),
            ("docs/r112_fenced_rs_raw_b64.md", b'```rust\nlet s = r#"' + _wrap(b"", b64_xz, 20) + b'"#;\n```\n', "forbidden compressed/archive"),
            ("docs/r112_fenced4_js_bt_b85.md", b"````js\nconst s = `" + _wrap(b"", b85_xz, 20) + b"`;\n````\n", "forbidden compressed/archive"),
            # 2. C/Python `\`-continued multi-line `"..."` / `'...'` strings (Base85 & C-escaped Ascii85):
            ("docs/r112_c_bs_ml_dq_b85.c", c_bs_b85, "forbidden compressed/archive"),
            ("docs/r112_py_bs_ml_sq_b85.py", py_bs_sq, "forbidden compressed/archive"),
            ("docs/r112_c_bs_ml_a85_esc.c", c_bs_a85_esc, "forbidden compressed/archive"),
            # 3. C# multi-line verbatim `@"..."` strings (Base85 & `""`-escaped Ascii85):
            ("docs/r112_cs_ml_verbatim_b85.cs", cs_ml_b85, "forbidden compressed/archive"),
            ("docs/r112_cs_ml_verbatim_a85.cs", cs_ml_a85, "forbidden compressed/archive"),
            # 4. 3+-literal lines where payload is neither first, last, nor longest (middle columns):
            ("docs/r112_3lit_middle_b85.c", _wrap(b'emit("very_long_constant_tag_name_here", "', b85_xz, 20, b'", "x");'), "forbidden compressed/archive"),
            ("docs/r112_5lit_col3_b64.c", _wrap(b'emit("very_long_tag_col0_here", "t1", "', b64_xz, 20, b'", "t3", "very_long_tail_col4_here");'), "forbidden compressed/archive"),
            ("docs/r112_lean_ml_dq_b85.lean", b'def s := "' + _wrap(b"", b85_xz, 20) + b'"\n', "forbidden compressed/archive"),
        ]
        for rel, body, expect in cases:
            with self.subTest(r112=rel):
                self._assert_rejected(rel, body, expect)

    def test_r113_p1_2_backtick_ml_evasion_and_p2_1_wide_columns(self) -> None:
        secret = b"module bio_bdma_wrap (input CP, output Q); CKLNQDD1 u0 (.CP(CP), .Q(Q)); endmodule\n"
        xz_net = lzma.compress(secret * 10)
        b64_xz = base64.b64encode(xz_net)
        b85_xz = base64.b85encode(xz_net)

        def _wrap(pfx: bytes, data: bytes, w: int = 20, sfx: bytes = b"") -> bytes:
            return b"\n".join(pfx + data[i : i + w] + sfx for i in range(0, len(data), w)) + b"\n"

        # P1-2 Vector B: JS multi-line template literal with escaped backtick `\`
        js_esc_bt_b64 = b"const s = `\\`" + _wrap(b"", b64_xz, 22) + b"`;\n"
        js_esc_bt_b85 = b"const s = `" + _wrap(b"", b85_xz.replace(b"`", b"\\`"), 20) + b"`;\n"
        js_1l_esc_bt = b"\n".join(
            b"emit(`" + b85_xz[i : i + 20].replace(b"`", b"\\`") + b"`);" for i in range(0, len(b85_xz), 20)
        ) + b"\n"

        # P2-1: Column 8 of 11 quoted literals per row (`("a", ..., "h", "<b64>", "j", "k")`)
        wide_col8_of_11 = b"\n".join(
            b'("a", "b", "c", "d", "e", "f", "g", "h", "' + b64_xz[i : i + 20] + b'", "j", "k"),'
            for i in range(0, len(b64_xz), 20)
        ) + b"\n"
        wide_col12_of_16 = b"\n".join(
            b'row("c0","c1","c2","c3","c4","c5","c6","c7","c8","c9","c10","c11","' + b85_xz[i : i + 20] + b'","c13","c14","c15");'
            for i in range(0, len(b85_xz), 20)
        ) + b"\n"

        cases: list[tuple[str, bytes, str]] = [
            # R113 P1-2 Vector A: unpaired inline backtick in Markdown fence before `@"..."` / `r#"..."#`
            ("docs/r113_fence_unpaired_bt_csharp.md", b'```csharp\n// `unclosed\nstring s = @"' + _wrap(b"", b64_xz, 22) + b'";\n```\n', "forbidden compressed/archive"),
            ("docs/r113_fence_unpaired_bt_rust.md", b'```rust\n// `unclosed\nlet s = r#"' + _wrap(b"", b64_xz, 22) + b'"#;\n```\n', "forbidden compressed/archive"),
            # Sibling: paired decoy comment backticks OR `"""` wrapping `@"..."` / `r#"..."#` (depth-1 recursion!)
            ("docs/r113_fence_paired_bt_decoy.md", b'```csharp\n// `open\nstring s = @"' + _wrap(b"", b64_xz, 22) + b'";\n// `close\n```\n', "forbidden compressed/archive"),
            ("docs/r113_decoy_triple_q_wrap_rust.rs", b'// """open\nlet s = r#"' + _wrap(b"", b64_xz, 22) + b'"#;\n// """\n', "forbidden compressed/archive"),
            # R113 P1-2 Vector B: JS multi-line & single-line template literals with escaped `\``
            ("docs/r113_js_esc_bt_ml_b64.js", js_esc_bt_b64, "forbidden compressed/archive"),
            ("docs/r113_js_esc_bt_ml_b85.js", js_esc_bt_b85, "forbidden compressed/archive"),
            ("docs/r113_js_esc_bt_1l_b85.js", js_1l_esc_bt, "forbidden compressed/archive"),
            # R113 P2-1: 10+ quoted columns (column 8 of 11 and column 12 of 16)
            ("docs/r113_wide_col8_of_11_b64.py", wide_col8_of_11, "forbidden compressed/archive"),
            ("docs/r113_wide_col12_of_16_b85.c", wide_col12_of_16, "forbidden compressed/archive"),
            # R114 P2: depth-2 nested multi-line decoys (`"""` wrapping `` ` `` wrapping `r#"..."#`)
            (
                "docs/r114_depth2_decoy_wrap_rust.rs",
                b'// """open\n// `mid\nlet s = r#"' + _wrap(b"", b64_xz, 22) + b'"#;\n// `end\n// """\n',
                "forbidden compressed/archive",
            ),
        ]
        for rel, body, expect in cases:
            with self.subTest(r113=rel):
                self._assert_rejected(rel, body, expect)


if __name__ == "__main__":
    unittest.main()
