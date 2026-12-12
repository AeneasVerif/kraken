#!/usr/bin/env python3
"""Audit R103 PoC regression tests for `scripts/_bio_guard.py` and `check_bio_netlist_placeholder.sh`.

Covers ALL 6 R103 `P0-3` bypass vectors plus R103 Part B #4 (`_bio_guard.py` extraction,
zero-tolerance self-script protection, and cache invalidation on `_bio_guard.py` edits).
"""
from __future__ import annotations

import base64
import lzma
import os
import shutil
import subprocess
import tempfile
import unittest
import zlib
from pathlib import Path

from scripts.test_check_bio_netlist_placeholder import (
    GUARD_SCRIPT,
    SCRIPTS_DIR,
    _GIT_ENV,
    _git,
    _make_clean_repo,
    _run_guard,
)


class TestCheckBioNetlistPlaceholderR103(unittest.TestCase):
    """Audit R103 `P0-3` + Part B #4 regression tests."""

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
            self.assertNotEqual(res.returncode, 0, f"expected R103 rejection for `{label or rel}`")
            self.assertIn(expect, res.stderr, f"missing `{expect}` in stderr for `{label or rel}`")

    def test_r103_p0_3_all_six_bypass_vectors_closed(self) -> None:
        secret = b"module MB4SRLSDFCNQD (input CP, output Q1); assign Q1 = 1'b0; endmodule\n"
        xz_net = lzma.compress(secret * 12)
        b64_s = base64.b64encode(secret)
        b64_xz = base64.b64encode(xz_net)
        b85_xz = base64.b85encode(xz_net)
        b85_s = base64.b85encode(secret)

        # 1. <=7-char Base64 & Base85 with EOL `# c`, `#c`, `// c`, `-- c` comments.
        b64_w7_hash = b"\n".join(b64_s[i : i + 7] + b" # c" for i in range(0, len(b64_s), 7)) + b"\n"
        b64_w7_nosp = b"\n".join(b64_s[i : i + 7] + b" #c" for i in range(0, len(b64_s), 7)) + b"\n"
        b64_w7_sl = b"\n".join(b64_xz[i : i + 7] + b" // c" for i in range(0, len(b64_xz), 7)) + b"\n"
        b64_w7_dash = b"\n".join(b64_s[i : i + 7] + b" -- c" for i in range(0, len(b64_s), 7)) + b"\n"
        b85_w7_hash = b"\n".join(b85_xz[i : i + 7] + b" # c" for i in range(0, len(b85_xz), 7)) + b"\n"
        b85_w7_sl = b"\n".join(b85_s[i : i + 7] + b" // c" for i in range(0, len(b85_s), 7)) + b"\n"

        # 2. <=3-char wrapped Base64 (`-w 3`, `-w 2`, `-w 1`).
        b64_w3 = b"\n".join(b64_s[i : i + 3] for i in range(0, len(b64_s), 3)) + b"\n"
        b64_w2 = b"\n".join(b64_xz[i : i + 2] for i in range(0, len(b64_xz), 2)) + b"\n"
        b64_w1 = b"\n".join(b64_s[i : i + 1] for i in range(len(b64_s))) + b"\n"

        # 3. Quoted 5-char Base64 chunks separated by `#` EOL comments (both list & inline).
        q5_hash = b"[\n" + b"\n".join(b'  "' + b64_s[i : i + 5] + b'", # c' for i in range(0, len(b64_s), 5)) + b"\n]\n"
        q5_nosp_hash = b"[\n" + b"\n".join(b'  "' + b64_s[i : i + 5] + b'"#c,' for i in range(0, len(b64_s), 5)) + b"\n]\n"

        # 4. Quoted Base64 with `=` padding followed by >=4 (and 6) trailing benign strings!
        b64_eq1 = base64.b64encode(secret[:-1])
        self.assertTrue(b64_eq1.endswith(b"="))
        mid = len(b64_eq1) // 2
        q_eq_4foot = (
            b'["' + b64_eq1[:mid] + b'", "' + b64_eq1[mid:] + b'", '
            b'"foot0", "foot1", "foot2", "foot3"]\n'
        )
        q_eq_6foot = (
            b'["hdr0", "' + b64_eq1[:mid] + b'", "' + b64_eq1[mid:] + b'", '
            b'"f0", "f1", "f2", "f3", "f4", "f5"]\n'
        )
        # Split `==` across two quoted chunks + 5 trailing strings!
        b64_eq2 = base64.b64encode(b"module CKLNQD (input CP); endmodule \n")
        self.assertTrue(b64_eq2.endswith(b"=="))
        q_split_eq2 = (
            b'["' + b64_eq2[:-1] + b'", "=", "f0", "f1", "f2", "f3", "f4"]\n'
        )

        # 5. Embedded raw-deflate at `off >= 64` (80B, 1000B, ASCII banner) or with trailing bytes at `off > 0`!
        inner_b64 = base64.b64encode(secret) * 2
        co = zlib.compressobj(level=9, wbits=-15)
        raw_def_b64 = co.compress(inner_b64) + co.flush()

        cases: list[tuple[str, bytes, str]] = [
            ("docs/b64_w7_hash.txt", b64_w7_hash, "MB4SRLSDFCNQD"),
            ("docs/b64_w7_nosp.txt", b64_w7_nosp, "MB4SRLSDFCNQD"),
            ("docs/b64_w7_sl.txt", b64_w7_sl, "forbidden compressed/archive"),
            ("docs/b64_w7_dash.txt", b64_w7_dash, "MB4SRLSDFCNQD"),
            ("docs/b85_w7_hash.txt", b85_w7_hash, "forbidden compressed/archive"),
            ("docs/b85_w7_sl.txt", b85_w7_sl, "MB4SRLSDFCNQD"),
            ("docs/b64_w3_raw.txt", b64_w3, "MB4SRLSDFCNQD"),
            ("docs/b64_w2_raw.txt", b64_w2, "forbidden compressed/archive"),
            ("docs/b64_w1_raw.txt", b64_w1, "MB4SRLSDFCNQD"),
            ("docs/q5_hash_cmt.py", q5_hash, "MB4SRLSDFCNQD"),
            ("docs/q5_nosp_hash.py", q5_nosp_hash, "MB4SRLSDFCNQD"),
            ("docs/q_eq_4foot.json", q_eq_4foot, "MB4SRLSDFCNQD"),
            ("docs/q_eq_6foot.json", q_eq_6foot, "MB4SRLSDFCNQD"),
            ("docs/q_split_eq2.json", q_split_eq2, "CKLNQD"),
            ("docs/rawdef_off80.txt", base64.b64encode(b"X" * 80 + raw_def_b64) + b"\n", "raw-deflate"),
            ("docs/rawdef_off1000.txt", base64.b64encode(b"X" * 1000 + raw_def_b64) + b"\n", "raw-deflate"),
            ("docs/rawdef_ascii_hdr.txt", base64.b64encode(b"# ascii banner line\n" * 40 + raw_def_b64) + b"\n", "raw-deflate"),
            ("docs/rawdef_trail1.txt", base64.b64encode(b"X" + raw_def_b64 + b"Y") + b"\n", "raw-deflate"),
            ("docs/rawdef_off80_trail.txt", base64.b64encode(b"X" * 80 + raw_def_b64 + b"TRAIL!") + b"\n", "raw-deflate"),
        ]
        for rel, body, expect in cases:
            with self.subTest(r103=rel):
                self._assert_rejected(rel, body, expect)

    def test_r103_bio_guard_py_self_protection_and_cache_invalidation(self) -> None:
        # 1. `scripts/_bio_guard.py` has strict 0/0/0/0 self-script protection (same as .sh wrapper).
        m, inp, em = "mod" + "ule", "in" + "put", "end" + "module"
        self._assert_rejected(
            "scripts/_bio_guard.py",
            f's = "{m} MB4SRLSDFCNQD ({inp} CP); {em}"\n',
            "Verilog module/interface headers (> 0 guard-script cap)",
            label="_bio_guard_mod",
        )
        self._assert_rejected(
            "scripts/_bio_guard.py",
            "g = 'AN2D u0 (.A1(a), .A2(b), .Z(y));'\n",
            "gate-level stdcell instantiations (> 0 guard-script cap)",
            label="_bio_guard_gate",
        )
        self._assert_rejected(
            "scripts/_bio_guard.py",
            "# " + ("x" * (96 * 1024 + 64)) + "\n",
            "guard-script cap",
            label="_bio_guard_size",
        )

        # 2. Modifying `_bio_guard.py` MUST invalidate `script_key` and force full rescan!
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            cache_home = tmp_path / "xdg"
            repo = _make_clean_repo(tmp_path / "repo")
            sc = repo / "scripts"
            sc.mkdir(parents=True, exist_ok=True)
            shutil.copy2(GUARD_SCRIPT, sc / "check_bio_netlist_placeholder.sh")
            shutil.copy2(SCRIPTS_DIR / "_bio_guard.py", sc / "_bio_guard.py")
            shutil.copy2(SCRIPTS_DIR / "_bio_guard_decoders.py", sc / "_bio_guard_decoders.py")
            (repo / "docs").mkdir(parents=True, exist_ok=True)
            (repo / "docs" / "clean.txt").write_text("clean\n", encoding="utf-8")
            _git(repo, "add", "docs/clean.txt")
            _git(repo, "commit", "-q", "-m", "add clean")

            env = {"XDG_CACHE_HOME": str(cache_home)}
            r1 = _run_guard(repo, extra_env=env)
            self.assertEqual(r1.returncode, 0, r1.stdout + r1.stderr)
            self.assertIn("scanned=4/4", r1.stdout)
            r2 = _run_guard(repo, extra_env=env)
            self.assertEqual(r2.returncode, 0, r2.stdout + r2.stderr)
            self.assertIn("scanned=1/4", r2.stdout)

            # Copy wrapper + edited `_bio_guard.py` into an alternate dir and run it!
            alt_dir = tmp_path / "alt_scripts"
            alt_dir.mkdir()
            shutil.copy2(GUARD_SCRIPT, alt_dir / "check_bio_netlist_placeholder.sh")
            shutil.copy2(SCRIPTS_DIR / "_bio_guard_decoders.py", alt_dir / "_bio_guard_decoders.py")
            (alt_dir / "_bio_guard.py").write_bytes((SCRIPTS_DIR / "_bio_guard.py").read_bytes() + b"\n# bump py\n")
            r3 = subprocess.run(
                ["bash", str(alt_dir / "check_bio_netlist_placeholder.sh"), "--root", str(repo)],
                env={**os.environ, **_GIT_ENV, **env},
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(r3.returncode, 0, r3.stdout + r3.stderr)
            self.assertIn("scanned=4/4", r3.stdout)


if __name__ == "__main__":
    unittest.main()
