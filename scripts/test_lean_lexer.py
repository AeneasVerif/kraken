#!/usr/bin/env python3
"""Unit and cross-guard regression tests for `scripts/_lean_lexer.py` and `native/check.sh`."""

from __future__ import annotations

import contextlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from _common import git_ok  # noqa: E402
import _lean_lexer as lx  # noqa: E402
import check_readme_claims as crc  # noqa: E402
import firewall as fw  # noqa: E402
from firewall import allowlists as fw_allowlists  # noqa: E402
from firewall import rules_jit_tier as rjt  # noqa: E402
import lean_imports as li  # noqa: E402

_FAST_GIT_ENV: dict[str, str] = {
    "GIT_CONFIG_GLOBAL": "/dev/null",
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_AUTHOR_NAME": "Test",
    "GIT_COMMITTER_NAME": "Test",
    "GIT_AUTHOR_EMAIL": "test@example.com",
    "GIT_COMMITTER_EMAIL": "test@example.com",
}
_OK_README: dict[str, str] = {"README.md": "ok\n"}
_TC_VERSION = "leanprover/lean4:nightly-2026-11-08\n"
_NATIVE_RT_MODS = (
    "Spec", "NatBytes", "Arena", "VerifiedImage", "Image", "Portable",
    "InterpArenaBytes", "InterpArena", "InterpVM", "Interp", "InterpCodecBytes", "InterpCodec",
)
_GOOD_NATIVE_SRC = (
    "module\n"
    "import Init\n"
    '@[extern c inline "lean_io_result_mk_ok(lean_box(0))"]\n'
    "private opaque okPrim : IO Unit\n"
)


def _patch_fast_git_env(cls: type[unittest.TestCase]) -> None:
    p = mock.patch.dict(os.environ, _FAST_GIT_ENV)
    p.start()
    cls.addClassCleanup(p.stop)


def _attest_hook(extra_pub: str = "", extra_meta: str = "") -> str:
    return (
        "module\npublic import LeanQbe.T.Native.Portable\n"
        f"{extra_pub}public meta import Lean\npublic meta import LeanQbeNative\n{extra_meta}"
        "/-- Mentions of `unsafe`, `evalExpr` and `@[extern]` in comments are fine. -/\n"
        "meta def runAttestedWith : Nat := 0\nmeta def mint : Nat := addDecl (.axiomDecl 0)\n"
    )


def _write_files(root: Path, files: dict[str, str]) -> Path:
    for rel, body in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(body, encoding="utf-8")
    return root


class _LexerGuardWorkRepo:
    """Reusable temp git repo for preflight/hygiene/TCB lexer guard verification."""

    def __init__(self, *, with_native: bool = False) -> None:
        self._td = tempfile.TemporaryDirectory()
        self.root = Path(self._td.name)
        scripts = self.root / "scripts"
        scripts.mkdir()
        for name in (
            "preflight.sh",
            "_common.py",
            "_lean_lexer.py",
            "lean_imports.py",
            "c0_layout.py",
            "check_claims_parity.py",
        ):
            shutil.copy2(SCRIPTS_DIR / name, scripts / name)
        for dname in ("c0_scopes.d", "c0_legacy_baseline.d"):
            shutil.copytree(SCRIPTS_DIR / dname, scripts / dname)
        (scripts / "check_firewall.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
        (scripts / "sync_hubs.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
        if with_native:
            (self.root / "native").mkdir()
            shutil.copy2(REPO_ROOT / "native" / "check.sh", self.root / "native" / "check.sh")
        git_ok(self.root, "init", "-q")
        git_ok(self.root, "add", "-A")
        git_ok(self.root, "commit", "-m", "scripts-base")
        self._scripts_sha = git_ok(self.root, "rev-parse", "HEAD").stdout.strip()

        (self.root / "README.md").write_text("ok\n", encoding="utf-8")
        git_ok(self.root, "add", "README.md")
        git_ok(self.root, "commit", "-m", "base")
        self._readme_sha = git_ok(self.root, "rev-parse", "HEAD").stdout.strip()

    def close(self) -> None:
        self._td.cleanup()

    def run(
        self,
        base_files: dict[str, str],
        head_files: dict[str, str],
        *,
        untracked_files: dict[str, str] | None = None,
        mode: str = "both",
        env: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        if base_files == _OK_README:
            git_ok(self.root, "reset", "-q", "--hard", self._readme_sha)
            git_ok(self.root, "clean", "-qfd")
            base_sha = self._readme_sha
        else:
            git_ok(self.root, "reset", "-q", "--hard", self._scripts_sha)
            git_ok(self.root, "clean", "-qfd")
            _write_files(self.root, base_files)
            if base_files:
                git_ok(self.root, "add", "-A")
                git_ok(self.root, "commit", "-m", "base")
            base_sha = git_ok(self.root, "rev-parse", "HEAD").stdout.strip()

        if head_files:
            _write_files(self.root, head_files)
            git_ok(self.root, "add", "-A")
            git_ok(self.root, "commit", "-m", "change")
        if untracked_files:
            _write_files(self.root, untracked_files)

        if mode == "preflight":
            return subprocess.run(
                ["timeout", "30", "bash", str(self.root / "scripts" / "preflight.sh"), base_sha],
                cwd=str(self.root),
                env=env,
                capture_output=True,
                text=True,
                timeout=35,
                check=False,
            )

        out_lines: list[str] = []
        err_lines: list[str] = []
        rc = 0
        if mode in ("both", "hygiene"):
            cnt_h, errs_h = li.run_preflight_lean_hygiene(self.root, base_sha)
            if errs_h:
                rc = 1
                err_lines.extend(f"FAIL: {e}" for e in errs_h[:40])
            else:
                out_lines.append(f"preflight .lean hygiene: OK ({cnt_h} changed file(s))")
        if mode in ("both", "tcb_c0"):
            cnt_t, errs_t = li.run_preflight_tcb_c0_guards(self.root, base_sha)
            if errs_t:
                rc = 1
                err_lines.extend(f"FAIL: {e}" for e in errs_t[:40])
            else:
                out_lines.append(
                    f"preflight P0-1 / Kissat guards: OK ({cnt_t} changed .lean file(s))"
                )
        return subprocess.CompletedProcess(
            args=[f"inproc:{mode}", base_sha],
            returncode=rc,
            stdout="\n".join(out_lines) + ("\n" if out_lines else ""),
            stderr="\n".join(err_lines) + ("\n" if err_lines else ""),
        )


class TestLeanLexerUnit(unittest.TestCase):
    """Direct unit tests for `scripts/_lean_lexer.py` scanning, states, and R53 P1-1 fixes."""

    def test_keep_strings_and_line_start_states(self) -> None:
        src = (
            "module\n"
            "/- block line 1\n"
            "   /- nested -/ line 2 -/\n"
            '@[extern c inline "int x = 1; // keep /* this */"]\n'
            'def msg := s!"line1\n'
            "{1 +\n"
            '2} end"\n'
            "-- BEGIN TCB_RUNTIME_ENCODE\n"
        )
        no_cmt = lx.strip_comments_only(src)
        self.assertNotIn("block line 1", no_cmt)
        self.assertIn('"int x = 1; // keep /* this */"', no_cmt)
        self.assertEqual(no_cmt.count("\n"), src.count("\n"))

        states = lx.line_start_states(src)
        self.assertEqual(len(states), src.count("\n") + 1)
        self.assertEqual(states[0], (0, False))
        self.assertEqual(states[1], (0, False))
        self.assertEqual(states[2], (1, False))
        self.assertEqual(states[3], (0, False))
        self.assertEqual(states[5], (0, True))
        self.assertEqual(states[6], (0, True))
        self.assertEqual(states[7], (0, False))

    def test_r53_p1_1_postfix_term_max_and_long_trace_expose_holes(self) -> None:
        long_tag = "Meta.Tactic.Simp." + ("a" * 135)
        cases = [
            ("dot_proj", 'throwErrorAt (f x).raw "hi {let _ := "a"; sorry}"', "sorry"),
            ("idx_bang", 'throwErrorAt arr[0]! "hi {let _ := "a"; native_decide}"', "native_decide"),
            ("idx_opt", 'throwErrorAt arr[0]? "hi {let _ := "a"; sorry}"', "sorry"),
            ("idx_proof", 'throwErrorAt arr[0]\'h "hi {let _ := "a"; sorry}"', "sorry"),
            ("anon_ctor", 'throwErrorAt ⟨a, b⟩ "hi {let _ := "a"; sorryAx}"', "sorryAx"),
            ("nested_anon_proj", 'throwErrorAt ⟨a, ⟨b, c⟩⟩.1 "hi {let _ := "a"; sorry}"', "sorry"),
            ("prime_ident", 'throwErrorAt stx\' "hi {let _ := "a"; sorry}"', "sorry"),
            ("prime_proj", 'throwErrorAt stx\'.raw[0]!.getArg "hi {let _ := "a"; sorry}"', "sorry"),
            ("guill_idx", 'throwErrorAt «arr»[0]! "hi {let _ := "a"; sorry}"', "sorry"),
            ("array_lit_idx", 'throwErrorAt #[x, y][0]! "hi {let _ := "a"; sorry}"', "sorry"),
            ("nested_interp_arg", 'throwErrorAt (foo s!"{"y"}").raw "hi {let _ := "a"; sorry}"', "sorry"),
            ("two_arg_proj", 'throwNamedErrorAt (f x).raw myId "hi {let _ := "a"; sorry}"', "sorry"),
            ("two_arg_idx_bang", 'logNamedErrorAt arr[0]! `my.id "hi {let _ := "a"; native_decide}"', "native_decide"),
            ("two_arg_anon", 'logNamedWarningAt ⟨a, b⟩.1 myId "hi {let _ := "a"; sorry}"', "sorry"),
            ("two_arg_guill", 'throwNamedErrorAt (f x).«raw» «myId» "hi {let _ := "a"; sorry}"', "sorry"),
            ("long_trace", f'trace[{long_tag}] "hi {{let _ := "a"; sorry}}"', "sorry"),
            ("long_macro_trace", f'Macro.trace[{long_tag}] "hi {{let _ := "a"; native_decide}}"', "native_decide"),
            ("long_trace_goal", f'trace_goal[{long_tag}] "hi {{let _ := "a"; sorry}}"', "sorry"),
            ("long_guill_trace", f'trace[«{"g" * 140}»] "hi {{let _ := "a"; sorry}}"', "sorry"),
            ("comment_in_trace", 'trace[Meta /- "q" -/ .Elab] "hi {let _ := "a"; sorry}"', "sorry"),
        ]
        for label, expr, expected_tok in cases:
            with self.subTest(label=label):
                cleaned, err = lx.strip_lean_code_checked(f"def t := {expr}\n")
                self.assertIsNone(err, (label, cleaned))
                self.assertIn(expected_tok, cleaned, (label, cleaned))

        # Adversarial non-interpolated controls must NOT enter interp mode or swallow code.
        controls = (
            'def a := s/- comment -/! "{"\ntheorem bad_after : False := by sorry\n',
            'def b := Lean.throwErrorAt (f x).raw "{" ++ "hidden"\ntheorem bad_after : False := by sorry\n',
            'def c := throwErrorAt (f x).raw ("{" : String) ++ "hidden"\ntheorem bad_after : False := by sorry\n',
            f'def d := foo.trace[{long_tag}] "{{"\ntheorem bad_after : False := by sorry\n',
        )
        for ctrl in controls:
            cleaned, err = lx.strip_lean_code_checked(ctrl)
            self.assertIsNone(err)
            self.assertIn("sorry", cleaned)
            self.assertNotIn("hidden", cleaned)

    def test_r54_p1_1_trace_line_comment_expose_holes_and_controls(self) -> None:
        cases = [
            ("trace_paren_cmt", 'trace[ -- (\n foo] "{let _ := "x"; sorry}"', "sorry"),
            ("trace_rbrack_cmt", 'trace[foo -- ]\n ] "{let _ := "x"; sorry}"', "sorry"),
            ("macro_trace_cmt", 'Macro.trace[ -- (\n foo] "{let _ := "x"; native_decide}"', "native_decide"),
            ("trace_goal_cmt", 'trace_goal[ -- (\n foo] "{let _ := "x"; sorry}"', "sorry"),
            ("mixed_cmts_in_trace", 'trace[foo /- ( -- -/ -- ]\n /- [ -/ bar] "{let _ := "x"; sorry}"', "sorry"),
            ("guill_dash_then_cmt", 'trace[«foo--bar» -- (\n baz] "{let _ := "x"; sorry}"', "sorry"),
            ("cmt_with_rguill", 'trace[foo -- »\n bar] "{let _ := "x"; sorry}"', "sorry"),
            ("nested_in_s_interp", 's!"{trace[foo -- (\n bar] "{let _ := "x"; sorry}"}"', "sorry"),
            ("cmt_then_line_with_open", 'trace[foo -- /-\n bar -/ ] "{let _ := "x"; sorry}"', "sorry"),
        ]
        for label, expr, expected_tok in cases:
            with self.subTest(label=label):
                cleaned, err = lx.strip_lean_code_checked(f"def t := {expr}\n")
                self.assertIsNone(err, (label, cleaned))
                self.assertIn(expected_tok, cleaned, (label, cleaned))

        controls = (
            'def a := trace[ -- (\n ] "{let _ := "x"; hidden}"\ntheorem bad : False := by sorry\n',
            'def b := foo.trace[ -- (\n bar] "{let _ := "x"; hidden}"\ntheorem bad : False := by sorry\n',
            'def c := trace /- c -/[ -- (\n bar] "{let _ := "x"; hidden}"\ntheorem bad : False := by sorry\n',
            'def d := trace -- (\n[bar] "{let _ := "x"; hidden}"\ntheorem bad : False := by sorry\n',
            'def e := -- trace[\narr[0] "{let _ := "x"; hidden}"\ntheorem bad : False := by sorry\n',
            'def f := trace[ -- (\n "foo"] "{let _ := "x"; hidden}"\ntheorem bad : False := by sorry\n',
        )
        for ctrl in controls:
            cleaned, err = lx.strip_lean_code_checked(ctrl)
            self.assertIsNone(err, (ctrl, cleaned))
            self.assertIn("sorry", cleaned, (ctrl, cleaned))
            self.assertNotIn("hidden", cleaned, (ctrl, cleaned))

    def test_r86_p0_1_char_literal_and_custom_interp_desync(self) -> None:
        # Exact R86 PoC 1: `f!' '"'` and Unicode/question-mark identifier primes must NOT
        # desync into a quoted string opener or hide lines from `strip_comments_only`.
        for prefix in ("f!' '\"'", "f?' '\"'", "℘' '\"'", "x₁' '\"'", "fooα' '\"'"):
            src = (
                "module\n"
                f"def p := {prefix}\n"
                "axiom badAx : False\n"
                "theorem badSorry : False := by sorry\n"
                "@[csimp] theorem badCsimp : True := trivial\n"
                '@[extern "evil"] opaque badExt : Nat\n'
                "@[implemented_by g] def badImp : Nat := 0\n"
                "theorem badNat : 1 = 1 := by native_decide\n"
            )
            with self.subTest(char_desync=prefix):
                rep = lx.audit_lean_source("LeanQbe/T/R86Char.lean", src)
                hit_lines = {h["line"] for h in rep["banned_hits"]}
                self.assertEqual(hit_lines, {3, 4, 5, 6, 7, 8}, (prefix, rep))
                code_lines = [l for l in lx.strip_comments_only(src).splitlines() if l.strip()]
                self.assertEqual(len(code_lines), 8, (prefix, code_lines))

        # Benign controls: `!` alone is NOT an identifier start, so `!!'a'` IS a char literal.
        for ctrl in (
            "module\ndef ok := !!'a'\ndef ok2 := '\"'\n",
            "module\ndef ok := f! 'a'\ndef ok2 := \"hi\"\n",
        ):
            cleaned, err = lx.strip_lean_code_checked(ctrl)
            self.assertIsNone(err, (ctrl, cleaned))
            self.assertIn("def ok2", cleaned)

        # Exact R86 PoC 2: custom `interpolatedStr` (`x!"{"" ++ " /- "}"` & spaced `x! "..."`)
        # with nested `"..."` inside `{...}` must NOT fall back to `in_str=True` and hide code.
        for opener in (
            'x!"{"" ++ " /- "}"',
            'x! "{"" ++ " /- "}"',
            'x!"{r#" /- "#}"',
        ):
            src = (
                "module\n"
                f"def poison := {opener}\n"
                "axiom badAx : False\n"
                "theorem badSorry : False := by sorry\n"
                "@[csimp] theorem badCsimp : True := trivial\n"
                '@[extern "evil"] opaque badExt : Nat\n'
                "@[implemented_by g] def badImp : Nat := 0\n"
                "theorem badNat : 1 = 1 := by native_decide\n"
                'def endCmt := " -/ "\n'
            )
            with self.subTest(interp_desync=opener):
                rep = lx.audit_lean_source("LeanQbe/T/R86Interp.lean", src)
                hit_lines = {h["line"] for h in rep["banned_hits"]}
                self.assertEqual(hit_lines, {3, 4, 5, 6, 7, 8}, (opener, rep))
                code_lines = [l for l in lx.strip_comments_only(src).splitlines() if l.strip()]
                self.assertEqual(len(code_lines), 9, (opener, code_lines))

        # Benign controls for custom strings / brace lists / escaped quotes in `c0_file!`.
        benign = (
            "module\n"
            'def a := ["{", "ICLASS : MOV", "}"]\n'
            'def b := c0_file! "int main() { return \\"a\\"; }"\n'
            "theorem ok : True := trivial\n"
        )
        cleaned, err = lx.strip_lean_code_checked(benign)
        self.assertIsNone(err, cleaned)
        self.assertIn("theorem ok : True := trivial", cleaned)
        self.assertNotIn("ICLASS", cleaned)


class TestPreflightLexerAndPolyfillGuards(unittest.TestCase):
    """Covers lexer/interpolatedStr/`decide` bans, R53 P1-1 across all 4 static guards, and polyfill allowlists."""

    _repo: _LexerGuardWorkRepo

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        _patch_fast_git_env(cls)
        cls._repo = _LexerGuardWorkRepo(with_native=True)
        cls.addClassCleanup(cls._repo.close)

    _POLYFILL_REL = "LeanQbe/T/FastInterp/ByteArrayLE.lean"
    _GOOD_POLYFILL_SRC = (
        "module\n"
        "public import Init\n"
        "namespace ByteArray\n"
        "@[expose, extern c inline\n"
        '  "({ uint32_t _v; __builtin_memcpy(&_v, #1, 4); _v; })"]\n'
        "public def okUget32 (a : @& ByteArray) : UInt32 := 0\n"
        "@[expose, inline, extern c inline\n"
        '  "({ lean_object *_r = lean_sarray_ensure_exclusive(#1); _r; })"]\n'
        "public def okUset32 (a : ByteArray) : ByteArray := a\n"
        "end ByteArray\n"
    )

    def test_lexer_and_decide_token_variants_rejected_and_clean_controls_pass(self) -> None:
        long_tag = "Elab.Tactic." + ("x" * 135)
        bad_snippets = [
            ("raw_unsafe", 'def a := r#"""#\nunsafe def u : Nat := 1\ndef b := r#"""#\n'),
            ("interp_unsafe", 'def a := s!"{\'\"\'}"\nunsafe def u : Nat := 1\ndef b := s!"{\'\"\'}"\n'),
            ("space_interp", "def x := s! \"{'\"'}\"\nunsafe def u : Nat := 1\n"),
            ("bool_true", "decide (config := { native := Bool.true })"),
            ("guill_native", "decide +«native»"),
            ("mk_sorry", 'import Lean\nelab "s" : term => Lean.Meta.mkSorry (.const ``False []) false\n'),
            ("uni_imp_all", "import Fooα\nimport all LeanQbe.T.MainLemmas\n"),
            ("panic_brace", 'def a := panic! "{"\nunsafe def u := 1\n'),
            ("dec_anon", "decide (config := ⟨false, true, false, false⟩)"),
            ("dec_mk", "decide (config := .mk false true false false)"),
            ("dec_rev_cfg", "decide +revert (config := ⟨false, true, false, false⟩)"),
            ("dec_guill_cfg", "decide («config» := ⟨false, true, false, false⟩)"),
            ("dec_cfg_ty", "def c : DecideConfig := ⟨false, true, false, false⟩\n"),
            ("dec_guill", "«decide»"),
            ("eval_dec_core", "def f := Lean.Elab.Tactic.evalDecideCore\n"),
            ("nat_guill_brace", "decide (config := { «native» := true })"),
            ("nat_cmt_brace", "decide (config := { native /- c -/ := true })"),
            ("dec_nest", "decide (kernel := ((false))) (config := ⟨false, true, false, false⟩)"),
            ("dbg_thr", 'def a := dbg_trace "{by native_decide}"\ndef f s := throwErrorAt s "{let _ := "x"; by sorry}"\n'),
            ("thr_proj", 'def f x := throwErrorAt (f x).raw "hi {let _ := "a"; sorry}"\n'),
            ("thr_idx_bang", 'def f arr := throwErrorAt arr[0]! "hi {let _ := "a"; by native_decide}"\n'),
            ("thr_anon", 'def f a b := throwErrorAt ⟨a, b⟩ "hi {let _ := "a"; sorry}"\n'),
            ("thr_long_trace", f'def f := trace[{long_tag}] "hi {{let _ := "a"; sorry}}"\n'),
            ("thr_trace_lcmt", 'def f := trace[ -- (\n foo] "{let _ := "x"; sorry}"\n'),
            ("unclosed_str", 'def s := "unclosed\n'),
        ]
        res_bad = self._repo.run(
            _OK_README,
            {
                f"LeanQbe/T/Bad_{k}.lean": "module\n" + (
                    f"theorem bad : 1 = 1 := by {s}\n" if s.endswith((")", "»", "decide")) else s
                )
                for k, s in bad_snippets
            },
        )
        self.assertNotEqual(res_bad.returncode, 0, res_bad.stdout + res_bad.stderr)
        for label, _ in bad_snippets:
            with self.subTest(label=label):
                self.assertIn(f"FAIL: LeanQbe/T/Bad_{label}.lean:", res_bad.stderr)

        res_ok = self._repo.run(
            _OK_README,
            {
                "LeanQbe/T/CleanUni.lean": (
                    "module\nimport Fooα\nprivate @[simp] def f : Nat := 1\n"
                    'def x := (s! "{\'\"\'}") ++ "ok"\n'
                    'def y := panic! "{" ++ "ok"\n'
                    'def z := println! "{\'\"\'}" ++ "ok"\n'
                    "def w (config : Nat) : Bool := decide (config = 0)\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def _assert_caught_across_all_four_static_guards(
        self, prefix: str, payloads: dict[str, str]
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            shutil.copy2(SCRIPTS_DIR / "_lean_lexer.py", _write_files(root, {"scripts/_x": ""}) / "scripts" / "_lean_lexer.py")
            (root / "scripts" / "_x").unlink()
            shutil.copy2(REPO_ROOT / "native" / "check.sh", _write_files(root, {"native/_x": ""}) / "native" / "check.sh")
            (root / "native" / "_x").unlink()
            _write_files(
                root,
                {
                    "lean-toolchain": _TC_VERSION,
                    "native/lean-toolchain": _TC_VERSION,
                    "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
                    "attest/lean-toolchain": _TC_VERSION,
                    "attest/LeanQbeAttest.lean": _attest_hook(),
                },
            )
            for name, body in payloads.items():
                t0_rel = f"LeanQbe/T/{prefix}_{name}.lean"
                claims_rel = f"LeanQbe/Claims/Core/{prefix}_{name}.lean"
                att_rel = f"attest/Test/{prefix}_{name}.lean"
                _write_files(
                    root,
                    {
                        t0_rel: f"module\n{body}",
                        claims_rel: (
                            "module\nsection KeyDefinitions\nend KeyDefinitions\n"
                            f"{body}theorem ok : True := trivial\n#guard_msgs in #print axioms ok\n"
                        ),
                        att_rel: f"module\n{body}",
                    },
                )

            # 1. lean_imports.py (`audit_lean_source` + `scan_forbidden_tokens`)
            scan_hits = li.scan_forbidden_tokens(root)
            # 2. check_firewall.py `[J1]`
            j1_group = next(g for g in fw.run_audit(root) if g.leak_id == "J1")
            j1_files = {v.file for v in j1_group.violations}
            # 3. check_readme_claims.py (`check_claims_dir_hygiene`)
            claims_errs = crc.check_claims_dir_hygiene(root)
            # 4. native/check.sh `--static-only`
            nat_res = subprocess.run(
                ["bash", str(root / "native" / "check.sh"), "--static-only"],
                cwd=root,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(nat_res.returncode, 0, nat_res.stdout + nat_res.stderr)

            for name, body in payloads.items():
                t0_rel = f"LeanQbe/T/{prefix}_{name}.lean"
                claims_rel = f"LeanQbe/Claims/Core/{prefix}_{name}.lean"
                att_rel = f"attest/Test/{prefix}_{name}.lean"
                with self.subTest(guard="lean_imports", case=name):
                    rep = li.audit_lean_source(t0_rel, f"module\n{body}")
                    self.assertTrue(rep["banned_hits"])
                    self.assertTrue(any(t0_rel in h for h in scan_hits), scan_hits)
                with self.subTest(guard="firewall_j1", case=name):
                    self.assertIn(t0_rel, j1_files)
                    self.assertIn(att_rel, j1_files)
                with self.subTest(guard="check_readme_claims", case=name):
                    self.assertTrue(
                        any(claims_rel in e and "forbidden token" in e for e in claims_errs),
                        claims_errs,
                    )
                with self.subTest(guard="native_check_static", case=name):
                    self.assertIn(f"{att_rel}:", nat_res.stderr)

    def test_r53_p1_1_caught_across_all_four_static_guards(self) -> None:
        long_tag = "Meta.Elab." + ("t" * 135)
        r53_payloads = {
            "ProjRaw": 'def e (f : Nat → Syntax) x := throwErrorAt (f x).raw "hi {let _ := "a"; sorry}"\n',
            "IdxBang": 'def e (arr : Array Syntax) := throwErrorAt arr[0]! "hi {let _ := "a"; by native_decide}"\n',
            "AnonCtor": 'def e a b := throwErrorAt ⟨a, b⟩ "hi {let _ := "a"; sorryAx False false}"\n',
            "TwoArgProj": 'def e (f : Nat → Syntax) x := throwNamedErrorAt (f x).raw `id "hi {let _ := "a"; sorry}"\n',
            "LongTrace": f'def e := trace[{long_tag}] "hi {{let _ := "a"; by decide +native}}"\n',
        }
        self._assert_caught_across_all_four_static_guards("R53", r53_payloads)

    def test_r54_p1_1_caught_across_all_four_static_guards(self) -> None:
        r54_payloads = {
            "TraceLineCmt": 'def e := trace[ -- (\n foo] "{let _ := "x"; sorry}"\n',
            "TraceRbrackCmt": 'def e := trace[foo -- ]\n ] "{let _ := "x"; by native_decide}"\n',
            "MacroTraceLineCmt": 'def e := Macro.trace[ -- (\n foo] "{let _ := "x"; sorryAx False false}"\n',
            "TraceGoalLineCmt": 'def e := trace_goal[ -- (\n foo] "{let _ := "x"; by decide +native}"\n',
        }
        self._assert_caught_across_all_four_static_guards("R54", r54_payloads)

    def test_r86_p01_p03_p11_p12_caught_across_all_four_static_guards(self) -> None:
        # Batched <= 8 payloads so `native/check.sh` 40-error summary includes every `attest/Test/` hit.
        batch_a = {
            "CharDesync": "def p := f!' '\"'\naxiom bad : False\n",
            "CharUnicodeDesync": "def p := ℘' '\"'\naxiom bad : False\n",
            "InterpDesync": 'def p := x!"{"" ++ " /- "}"\naxiom bad : False\ndef q := " -/ "\n',
            "SpacedInterpDesync": 'def p := x! "{"" ++ " /- "}"\ntheorem bad : False := by sorry\ndef q := " -/ "\n',
            "CsimpLocalEntry": "def f := CSimp.ext.addLocalEntry\n",
            "CsimpAddEntry": "def f := CSimp.ext.addEntry\n",
            "CsimpScopedEntry": "def f := CSimp.ext.addScopedEntry\n",
            "CsimpAddCore": "def f := CSimp.ext.addCore\n",
        }
        batch_b = {
            "CsimpModState": "def f := CSimp.ext.modifyState\n",
            "ExternAddEntry": "def f := externAttr.ext.addEntry\n",
            "ImplByAddEntry": "def f := implementedByAttr.ext.addEntry\n",
            "LeanAttrAdd": "def f := Lean.Attribute.add\n",
            "ElabNatDecCore": "def f := elabNativeDecideCore\n",
            "MkLabeledSorry": "def f := mkLabeledSorry\n",
            "AddDeclNoCheck": "def f := addDeclWithoutChecking\n",
            "GuillRbrackCsimp": "@[inherit_doc «a]b», csimp] theorem bad : True := trivial\n",
        }
        batch_c = {
            "AttrGuillImp": "attribute [inherit_doc «a]b», implemented_by evil] foo\n",
            "AttrCmtPre": "attribute /- c -/ [implemented_by evil] foo\n",
            "AttrCmtRbrack": "attribute [inline, /- ] -/ implemented_by evil] foo\n",
            "AttrMlImp": "attribute [\n  implemented_by evil\n] foo\n",
            "AttrMlExt": 'attribute [\n  extern "evil"\n] foo\n',
            "AtMlCsimp": "@[\n  csimp\n] theorem bad : True := trivial\n",
            "AddDeclCorePos": "def f := env.addDeclCore 0 0 d none false\n",
        }
        self._assert_caught_across_all_four_static_guards("R86A", batch_a)
        self._assert_caught_across_all_four_static_guards("R86B", batch_b)
        self._assert_caught_across_all_four_static_guards("R86C", batch_c)

        # `@[inherit_doc «a]b», implemented_by / extern]` caught by `lean_imports`, `check_readme_claims`,
        # and `preflight` / `native/check.sh` (`J1` delegates `@[implemented_by]`/`@[extern]` to those).
        for label, body in (
            ("GuillRbrackImp", "@[inherit_doc «a]b», implemented_by evil] def bad : Nat := 0\n"),
            ("GuillRbrackExt", '@[inherit_doc «a]b», extern "evil"] opaque bad : Nat\n'),
        ):
            with self.subTest(guill_attr=label):
                rep = li.audit_lean_source(f"LeanQbe/T/{label}.lean", f"module\n{body}")
                self.assertTrue(rep["banned_hits"], rep)
                with tempfile.TemporaryDirectory() as td:
                    root = _write_files(
                        Path(td),
                        {
                            f"LeanQbe/T/{label}.lean": f"module\n{body}",
                            f"LeanQbe/Claims/Core/{label}.lean": (
                                "module\nsection KeyDefinitions\nend KeyDefinitions\n"
                                f"{body}theorem ok : True := trivial\n#guard_msgs in #print axioms ok\n"
                            ),
                        },
                    )
                    self.assertTrue(li.scan_forbidden_tokens(root), label)
                    c_errs = crc.check_claims_dir_hygiene(root)
                    self.assertTrue(any("forbidden attribute" in e for e in c_errs), c_errs)

    def test_r86_p1_3_archive_cache_isolation_malformed_import_and_readonly_skip_tc(self) -> None:
        nat, lt = "LeanQbe/T/Native/", "lean-toolchain"
        base = {
            lt: _TC_VERSION, f"native/{lt}": _TC_VERSION,
            "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC, f"attest/{lt}": _TC_VERSION,
            "attest/LeanQbeAttest.lean": _attest_hook("public import LeanQbe.T.Native.InterpCodec\n"),
            **{f"{nat}{nm}.lean": "module\ndef ok : Nat := 1\n" for nm in _NATIVE_RT_MODS},
        }
        poison = "module\nset_option debug.skipKernelTC true\n"
        with tempfile.TemporaryDirectory() as td:
            env = {**os.environ, **_FAST_GIT_ENV, "XDG_CACHE_HOME": td}
            # 1. Seed scan cache with poisoned bytes under `archive/` (must pass).
            r_arch = self._repo.run(
                base, {"archive/Poison.lean": poison}, mode="preflight", env=env
            )
            self.assertEqual(r_arch.returncode, 0, r_arch.stdout + r_arch.stderr)
            # 2. Copying the EXACT same blob SHA to a live path MUST fail (no cache poisoning!).
            r_live = self._repo.run(
                base, {"LeanQbe/T/LivePoison.lean": poison}, mode="preflight", env=env
            )
            self.assertNotEqual(r_live.returncode, 0, r_live.stdout + r_live.stderr)
            self.assertIn("forbidden token", r_live.stderr)
            # 3. Malformed import WITHOUT the word "all" in an UNCHANGED base file must trigger
            #    step 3d (`preflight.sh` cache pre-check -> `native/check.sh` header import parse error).
            r_imp = self._repo.run(
                {**base, "LeanQbe/T/BadImp.lean": "module\nimport Foo;\n"},
                {"LeanQbe/T/Ok.lean": "module\ndef u : Nat := 0\n"},
                mode="preflight",
                env=env,
            )
            self.assertNotEqual(r_imp.returncode, 0, r_imp.stdout + r_imp.stderr)
            self.assertIn("header import parse error", r_imp.stderr)
            # 4. Comment-obfuscated attribute must bypass fast pre-screen and fail in preflight.
            r_attr = self._repo.run(
                base,
                {"LeanQbe/T/BadAttrCmt.lean": "module\nattribute /- c -/ [implemented_by evil] foo\n"},
                mode="preflight",
                env=env,
            )
            self.assertNotEqual(r_attr.returncode, 0, r_attr.stdout + r_attr.stderr)
            self.assertIn("forbidden token", r_attr.stderr)

        # 5. `lean_imports.py` `SKIP_KERNEL_TC_READONLY_FILES` cache isolation:
        ro_src = "module\ndef f := Lean.debug.skipKernelTC.get opts\n"
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/Native/Std3GuardElab.lean": ro_src,
                    "LeanQbe/T/CopiedSkipTC.lean": ro_src,
                },
            )
            with mock.patch.dict(os.environ, {"XDG_CACHE_HOME": td}):
                hits1 = li.scan_forbidden_tokens(root)
                hits2 = li.scan_forbidden_tokens(root)
            for hits in (hits1, hits2):
                self.assertTrue(any("LeanQbe/T/CopiedSkipTC.lean" in h for h in hits), hits)
                self.assertFalse(any("Std3GuardElab.lean" in h for h in hits), hits)

    def test_allowlisted_extern_c_inline_passes_and_rejects_banned_constructs(self) -> None:
        rep = li.audit_lean_source(self._POLYFILL_REL, self._GOOD_POLYFILL_SRC)
        self.assertEqual(rep["banned_hits"], [])
        self.assertEqual(li.collect_hygiene_violations(self._POLYFILL_REL, rep), [])

        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), {self._POLYFILL_REL: self._GOOD_POLYFILL_SRC})
            self.assertEqual(li.scan_forbidden_tokens(root), [])

        res = self._repo.run(_OK_README, {self._POLYFILL_REL: self._GOOD_POLYFILL_SRC})
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)

        bad_audit_cases = [
            ("implemented_by", "@[implemented_by c_impl]\ndef f1 : UInt32 := 0"),
            ("bare_extern", '@[extern "foo"]\ndef f2 : UInt32 := 0'),
            ("mixed_impl", '@[expose, extern c inline "0", implemented_by c_impl]\ndef f3 : UInt32 := 0'),
            ("mixed_ext", '@[extern c inline "0", extern "bar"]\ndef f4 : UInt32 := 0'),
            ("opaque", '@[expose, extern c inline "0"]\nopaque f5 : UInt32'),
            ("axiom", "axiom bad : False"),
            ("sorry", "theorem bad2 : True := by sorry"),
        ]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for label, body in bad_audit_cases:
                src = f"module\n{body}\n"
                with self.subTest(label=label):
                    rep_b = li.audit_lean_source(self._POLYFILL_REL, src)
                    self.assertTrue(rep_b["banned_hits"])
                    self.assertTrue(li.collect_hygiene_violations(self._POLYFILL_REL, rep_b))
                    _write_files(root, {self._POLYFILL_REL: src})
                    self.assertTrue(li.scan_forbidden_tokens(root))

        other_rel = "LeanQbe/T/FastInterp/Other.lean"
        self.assertTrue(li.audit_lean_source(other_rel, self._GOOD_POLYFILL_SRC)["banned_hits"])
        self.assertNotEqual(
            self._repo.run(_OK_README, {other_rel: self._GOOD_POLYFILL_SRC}).returncode, 0
        )

    def test_scan_forbidden_tokens_covers_bv_decide_qbe_sundance_and_native(self) -> None:
        bvd = "bv_decide_qbe/BvDecideQbe"
        ok_files = {
            "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
            f"{bvd}Plugin.lean": 'module\n@[extern c inline "0"] private opaque f : IO Unit\n',
        }
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), ok_files)
            self.assertEqual(li.scan_forbidden_tokens(root), [])
            bad = [
                (f"{bvd}/Bad.lean", "theorem b : True := by sorry"),
                (f"{bvd}/BadBvd.lean", "theorem b : True := by bv_decide"),
                (f"{bvd}/BadExt.lean", '@[extern "f"] opaque b : Nat'),
                (f"{bvd}/FFI.lean", '@[extern c inline "0"] public opaque f : ByteArray'),
                (f"{bvd}/FFI.lean", "@[implemented_by f] def b := 0"),
                (f"{bvd}/CecFFI.lean", '@[extern c inline "0"] public opaque f : ByteArray'),
                (f"{bvd}/CecFFI.lean", '@[extern "f"] opaque b : Nat'),
                (f"{bvd}/FFIUtil.lean", '@[extern c inline "0"] public opaque f : ByteArray'),
                ("tier1/SundanceTactic/Bad.lean", "theorem b : 1=1 := by native_decide"),
                ("tier1/SundanceTactic/BadAx.lean", "axiom b : False"),
                ("native/Test/Bad.lean", '@[extern c inline "0"] private opaque b : IO Unit'),
            ]
            for rel, line in bad:
                with self.subTest(rel=rel):
                    p = root / rel
                    prev = p.read_text(encoding="utf-8") if p.exists() else None
                    _write_files(root, {rel: f"module\n{line}\n"})
                    hits = li.scan_forbidden_tokens(root)
                    self.assertTrue(any(rel in h for h in hits), (rel, hits))
                    p.write_text(prev, encoding="utf-8") if prev is not None else p.unlink()

    def test_r49_p1_4_preflight_step_3d_indirect_bytearrayle_and_cache_hash(self) -> None:
        nat, fi, lt = "LeanQbe/T/Native/", "LeanQbe/T/FastInterp/", "lean-toolchain"
        base = {
            lt: _TC_VERSION, f"native/{lt}": _TC_VERSION,
            "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC, f"attest/{lt}": _TC_VERSION,
            "attest/LeanQbeAttest.lean": _attest_hook("public import LeanQbe.T.Native.InterpCodec\n"),
            **{f"{nat}{nm}.lean": "module\ndef ok : Nat := 1\n" for nm in _NATIVE_RT_MODS},
            f"{nat}Interp.lean": "module\nimport LeanQbe.T.Flat\n",
            "LeanQbe/T/Flat.lean": "module\nimport LeanQbe.T.FastInterp.Helper\n",
            f"{fi}Helper.lean": "module\ndef h : Nat := 1\n",
            self._POLYFILL_REL: self._GOOD_POLYFILL_SRC,
        }
        with tempfile.TemporaryDirectory() as td:
            env = {**os.environ, **_FAST_GIT_ENV, "XDG_CACHE_HOME": td}
            p03_ok = {"LeanQbe/T/Ok.lean": "module\ndef u : Nat := 0\n"}
            ok = self._repo.run(base, p03_ok, mode="preflight", env=env)
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            cp = Path(td) / "lean-qbe" / "native_static_scan_v1.json"
            k0 = set(json.loads(cp.read_text())["blobs_by_script"])
            for rs in ("scripts/preflight.sh", "scripts/_lean_lexer.py", "scripts/lean_imports.py"):
                r = self._repo.run(
                    {**base, rs: (self._repo.root / rs).read_text() + "\n# b\n"},
                    p03_ok,
                    mode="preflight",
                    env=env,
                )
                self.assertEqual(r.returncode, 0, r.stderr)
                k1 = set(json.loads(cp.read_text())["blobs_by_script"])
                self.assertTrue(k1 - k0, rs)
                k0 = k1
            for rel, cfg in (
                ("A", "{ «native» := true }"),
                ("B", "{ native /- c -/ := true }"),
                ("C", "⟨false, true, false, false⟩"),
            ):
                src = f"module\ntheorem t : 1 = 1 := by decide (config := {cfg})\n"
                for hd, un in (
                    ({f"tier1/P03{rel}.lean": src}, None),
                    (p03_ok, {f"tier1/P03{rel}u.lean": src}),
                ):
                    r = self._repo.run(base, hd, untracked_files=un, mode="preflight", env=env)
                    self.assertNotEqual(r.returncode, 0, (rel, un is not None))
                    self.assertIn("native/ TCB & import-all guard", r.stdout)
                    self.assertIn("forbidden token", r.stderr)
            imp_le = "module\nimport\n  «LeanQbe».«T».«FastInterp».«ByteArrayLE»\ndef h := 1\n"
            bad1 = self._repo.run(
                base, p03_ok, untracked_files={f"{fi}Helper.lean": imp_le}, mode="preflight", env=env
            )
            self.assertNotEqual(bad1.returncode, 0)
            self.assertIn("LeanQbe.T.FastInterp.ByteArrayLE", bad1.stderr)
            bad2 = self._repo.run(base, {f"{fi}Helper.lean": imp_le}, mode="preflight", env=env)
            self.assertNotEqual(bad2.returncode, 0)
            self.assertIn("LeanQbe.T.FastInterp.ByteArrayLE", bad2.stderr)
            for tag, body in (
                ("SkipTC", "set_option debug.skipKernelTC true\n"),
                ("AddCore", "def f := env.addDeclCore 0 0 d none\n"),
                ("LocalCsimp", "@[local csimp] theorem t : True := trivial\n"),
                ("AttrExt", 'attribute [extern "evil"] foo\n'),
                ("CSimpAdd", "def f := Lean.Compiler.CSimp.add\n"),
                ("SetImp", "def f := Lean.Compiler.setImplementedBy\n"),
                ("ExtParam", "def f := externAttr.setParam\n"),
                ("NatEq", "def f := Lean.Meta.nativeEqTrue\n"),
                ("IrBlockCmt", "def f := Lean.IR /- c -/ .addDecl d\n"),
            ):
                r = self._repo.run(
                    base, p03_ok, untracked_files={f"tier1/R85{tag}.lean": f"module\n{body}"},
                    mode="preflight", env=env,
                )
                self.assertNotEqual(r.returncode, 0, tag)
                self.assertIn("forbidden token", r.stderr, tag)


class TestNativeStaticGuard(unittest.TestCase):
    """Positive and negative regression tests for `native/check.sh --static-only`."""

    _native_td: tempfile.TemporaryDirectory[str]
    _native_root: Path
    _native_static_code: object

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        _patch_fast_git_env(cls)
        cls._native_td = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls._native_td.cleanup)
        cls._native_root = Path(cls._native_td.name)
        subprocess.run(["git", "-C", str(cls._native_root), "init", "-q"], check=True)
        (cls._native_root / "scripts").mkdir(parents=True, exist_ok=True)
        shutil.copy2(SCRIPTS_DIR / "_lean_lexer.py", cls._native_root / "scripts" / "_lean_lexer.py")
        chk_src = (REPO_ROOT / "native" / "check.sh").read_text(encoding="utf-8")
        (cls._native_root / "native").mkdir(parents=True, exist_ok=True)
        (cls._native_root / "native" / "check.sh").write_text(chk_src, encoding="utf-8")
        m = re.search(
            r'timeout [^\n]+ python3 -B - "\$REPO_ROOT" "\$NATIVE_DIR" <<\'PY\'\n(.*?)\nPY\n',
            chk_src,
            re.S,
        )
        if m is None:
            raise RuntimeError("embedded Python block not found in native/check.sh")
        cls._native_static_code = compile(
            m.group(1), str(REPO_ROOT / "native" / "check.sh"), "exec"
        )
        cls._native_written: dict[str, str] = {}

    def _run_native_static(
        self, files: dict[str, str], *, via_bash: bool = False
    ) -> subprocess.CompletedProcess[str]:
        root = self._native_root
        desired = {"lean-toolchain": _TC_VERSION, "native/lean-toolchain": _TC_VERSION, **files}
        for stale in list(self._native_written):
            if stale not in desired:
                p = root / stale
                if p.exists():
                    p.unlink()
                parent = p.parent
                while parent not in (root, root / "native", root / "scripts") and parent.is_dir():
                    try:
                        parent.rmdir()
                    except OSError:
                        break
                    parent = parent.parent
                del self._native_written[stale]
        for rel, body in desired.items():
            if self._native_written.get(rel) != body:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")
                self._native_written[rel] = body
        chk = root / "native" / "check.sh"
        if via_bash:
            return subprocess.run(
                ["bash", str(chk), "--static-only"],
                cwd=root,
                capture_output=True,
                text=True,
                check=False,
            )
        out_buf = io.StringIO()
        err_buf = io.StringIO()
        rc = 0
        ns: dict[str, object] = {}
        with (
            contextlib.redirect_stdout(out_buf),
            contextlib.redirect_stderr(err_buf),
            mock.patch.object(
                sys, "argv", [str(chk), str(root), str(root / "native")]
            ),
        ):
            try:
                exec(self._native_static_code, ns, ns)  # type: ignore[arg-type]
            except SystemExit as exc:
                code = exc.code
                rc = int(code) if isinstance(code, int) else (1 if code else 0)
        return subprocess.CompletedProcess(
            args=[str(chk), "--static-only"],
            returncode=rc,
            stdout=out_buf.getvalue(),
            stderr=err_buf.getvalue(),
        )

    def test_native_static_guard_rejects_violations(self) -> None:
        gn = _GOOD_NATIVE_SRC
        ok = self._run_native_static({"native/LeanQbeNative.lean": gn}, via_bash=True)
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        many = "\n".join(f"  int x{i} = {i};" for i in range(42))
        cases: list[tuple[dict[str, str], str]] = [
            ({"native/LeanQbeNative.lean": "module\nimport LeanQbe.T.IL\n" + gn[7:]}, "must import Init only"),
            ({"native/LeanQbeNative.lean": "module\nprelude\nimport LeanQbe.T.IL\n" + gn[7:]}, "must import Init only"),
            ({"native/LeanQbeNative.lean": 'module\n@[extern c inline "lean_io_result_mk_ok(lean_box(0))"]\nopaque badPub : IO Unit\n'}, "must be `private`"),
            ({"native/LeanQbeNative.lean": 'module\n@[extern c inline "({ lean_dec_ref(#1); lean_io_result_mk_ok(lean_box(0)); })"]\nprivate opaque badRc (x : ByteArray) : IO Unit\n'}, "forbidden refcount op"),
            ({"native/LeanQbeNative.lean": 'module\n@[extern c inline "({ %:if 1\\n lean_io_result_mk_ok(lean_box(0)); %:endif\\n })"]\nprivate opaque badDg : IO Unit\n'}, "forbidden `%:` digraph"),
            ({"native/LeanQbeNative.lean": f'module\n@[extern c inline "({{\n{many}\n  lean_io_result_mk_ok(lean_box(0));\n}})"]\nprivate opaque badCap : IO Unit\n'}, "exceeds <= 40 limit"),
            ({"native/LeanQbeNative.lean": gn, "LeanQbeTest/T/Bypass.lean": "module\nimport all LeanQbeNative\n"}, "forbidden `import all LeanQbeNative`"),
            ({"native/LeanQbeNative.lean": gn, "native/LeanQbe/Collision.lean": "module\ndef x : Nat := 1\n"}, "collides with root LeanQbe"),
            ({"native/LeanQbeNative.lean": gn, "native/Extra.lean": "module\nimport LeanQbeNative\n"}, "must import Init only"),
            ({"native/LeanQbeNative.lean": gn, "native/Test/BadTest.lean": "module\nimport LeanQbe.T.IL\n"}, "forbidden test import"),
        ]
        for files, needle in cases:
            res = self._run_native_static(files)
            self.assertNotEqual(res.returncode, 0, needle)
            self.assertIn(needle, res.stderr)
        ok_t = self._run_native_static({
            "native/LeanQbeNative.lean": gn,
            "native/Test/VerifiedKernelTest.lean": "module\nimport Init\nimport LeanQbeNative\n",
            "native/Test/NativeTest.lean": "module\npublic import LeanQbeNative\npublic import Test.VerifiedKernelTest\n",
        })
        self.assertEqual(ok_t.returncode, 0, ok_t.stdout + ok_t.stderr)

    def test_attest_static_guard_rejects_violations(self) -> None:
        good_hook = _attest_hook()
        good_test = (
            "module\nmeta import LeanQbeAttest\n"
            "def t := runAttestedWith (.axiomDecl 1) ``sorryAx "
            "setImplementedBy CSimp.add skipKernelTC\n"
        )

        def run(overrides: dict[str, str | None]) -> subprocess.CompletedProcess[str]:
            files: dict[str, str | None] = {
                "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
                "attest/lean-toolchain": _TC_VERSION,
                "attest/LeanQbeAttest.lean": good_hook,
                "attest/Test/AttestTest.lean": good_test,
                **overrides,
            }
            return self._run_native_static({k: v for k, v in files.items() if v is not None})

        ok = run({})
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        self.assertIn("attest static guard: OK", ok.stdout)
        self.assertIn("1 `.axiomDecl` mint site", ok.stdout)

        filler = "".join(f"def x{i} : Nat := {i}\n" for i in range(150))
        ft, fe, ext = "forbidden token", "forbidden compiled evaluation", "@[extern] only allowed"
        axd = "`.axiomDecl` outside the allowlist"
        axi = "`axiomInfo` / `AxiomVal` / `addDeclWithoutChecking` outside the allowlist"
        ia = "forbidden `import all "
        att_tail = [
            (filler, "exceeds <= 150 limit"),
            ('@[extern "f"]\nopaque bad : Nat\n', f"{ext} in native/LeanQbeNative.lean"),
            ("meta def bad := evalExpr Nat\n", fe),
            ("meta def bad := evalConst Nat\n", fe),
            ("unsafe def bad : Nat := 0\n", ft),
            ("meta def m2 := (.axiomDecl 1)\n", "expected exactly 1 `.axiomDecl` mint site, found 2"),
            ("meta def b := addDeclWithoutChecking\n", axi),
            ("meta def badHook := setInterpHook none\n", "forbidden sealed `.interp` hook identifier `setInterpHook`"),
            ('def r := r#"""#\nmeta def bad := evalExpr Nat\ndef r2 := r#"""#\n', fe),
            ('def s := s!"{\'\"\'}"\nunsafe def bad := 0\ndef s2 := s!"{\'\"\'}"\n', ft),
            ('def s := s! "{\'"\'}"\nunsafe def bad := 0\n', ft),
            ('def s := s!\n"{\'"\'}"\n@[extern "c"] opaque bad : Nat\n', ext),
            ('def s := s! /- c -/ "{\'"\'}"\nmeta def bad := evalExpr Nat\n', fe),
            ('def s := f! "{\'"\'}"\nunsafe def bad := 0\n', ft),
            ('def s := println! "{\'"\'}"\nunsafe def bad := 0\n', ft),
            ('def s := panic! "{"\nunsafe def bad := 0\n', ft),
            ('def s := unreachable! "{"\n@[extern "c"] opaque bad : Nat\n', ext),
            ('def foo\'s! (x : String) := x\ndef s := foo\'s! "{"\nunsafe def bad := 0\n', ft),
            ('def s := dbg_trace "{by native_decide}"\n0\n', ft),
            ('def s := throwErrorAt stx "{let _ := "x"; evalExpr Nat}"\n', fe),
            ('def s := throwErrorAt (f x).raw "{let _ := "x"; evalExpr Nat}"\n', fe),
            ('def s := throwErrorAt arr[0]! "{let _ := "x"; by sorry}"\n', ft),
            ('def s := throwErrorAt ⟨a, b⟩ "{let _ := "x"; by native_decide}"\n', ft),
            ("meta def bad : 1 = 1 := by decide +«native»\n", ft),
        ]
        t0_bad = [
            ("Bypass.lean", "def f := runAttestedWith\n", "`runAttestedWith` may be referenced under attest/Test/ only"),
            ("examples/demo/Demo.lean", "def f := Lean.addDecl (.axiomDecl x)\n", axd),
            ("LeanQbeTest/T/WasmAriscaBVFfi.lean", "def f := addDecl (.axiomDecl x)\n", axd),
            ("bv_decide_qbe/BvDecideQbe/FFI.lean", "def f := addDecl (.axiomDecl x)\n", axd),
            ("LeanQbeTest/T/M.lean", "def f := addDecl <| Declaration.axiomDecl x\n", axd),
            ("LeanQbeTest/T/Raw.lean", "def f := env.add (.axiomInfo v)\n", axi),
            ("Raw.lean", "def v : AxiomVal := sorry\n", axi),
            ("BypassHook.lean", "def h : InterpHookFn := sorry\n", "forbidden sealed `.interp` hook identifier `InterpHookFn`"),
            ("LeanQbeTest/T/Bypass.lean", "import all LeanQbeAttest\n", f"{ia}LeanQbeAttest`"),
            ("LeanQbeTest/T/CmtAll.lean", "/- -/ import all LeanQbeNative\n", f"{ia}LeanQbeNative`"),
            ("LeanQbeTest/T/MlAll.lean", "public\n  import\n  all\n  «LeanQbeAttest»\n", f"{ia}LeanQbeAttest`"),
            ("tier1/GuardAll.lean", "import all LeanQbe.T.Native.Std3GuardElab\n", f"{ia}LeanQbe.T.Native.Std3GuardElab`"),
            ("Dec.lean", "decide +revert +native", f"{ft} `+native`"),
            ("SAx.lean", "theorem t : False := sorryAx False false\n", f"{ft} `sorryAx`"),
            ("RcAx.lean", "run_cmd elabCommand (← `(command| axiom $(mkIdent `s) : False))\n", f"{ft} `axiom`"),
            ("UnclosedStr.lean", 'def a := "unclosed\naxiom bad : False\n', "unterminated string literal at EOF"),
            ("DecBoolTrue.lean", "decide (config := { native := Bool.true })", ft),
            ("DecNotFalse.lean", "decide (config := { native := !false })", ft),
            ("DecAnon.lean", "decide (config := ⟨false, true, false, false⟩)", ft),
            ("DecMk.lean", "decide (config := .mk false true false false)", ft),
            ("DecMl.lean", "theorem t : 1 = 1 := by\n  decide\n    («config» := ⟨false, true, false, false⟩)\n", ft),
            ("DecCfgTy.lean", "def c : DecideConfig := ⟨false, true, false, false⟩\n", f"{ft} `DecideConfig`"),
            ("DecGuillK.lean", "«decide»", f"{ft} `«decide»`"),
            ("EvalDecC.lean", "def f := evalDecideCore\n", f"{ft} `evalDecideCore`"),
            ("NatGuillB.lean", "decide (config := { «native» := true })", ft),
            ("NatCmtB.lean", "decide (config := { native /- c -/ := true })", ft),
            ("DecGuill.lean", "decide +«native»", f"{ft} `+«native»`"),
            ("DecN.lean", "decide (kernel := let «)» := false; ((false))) (config := ⟨false, true, false, false⟩)", ft),
            ("Dbg.lean", 'def a := dbg_trace "{sorryAx False false}"\n0\n', ft),
            ("Thr.lean", 'def f s := throwErrorAt s "{let _ := "x"; sorryAx False false}"\n', ft),
            ("ThrProj.lean", 'def f x := throwErrorAt (f x).raw "{let _ := "x"; sorryAx False false}"\n', ft),
            ("ThrIdx.lean", 'def f arr := throwErrorAt arr[0]! "{let _ := "x"; sorryAx False false}"\n', ft),
            ("ThrAnon.lean", 'def f a b := throwErrorAt ⟨a, b⟩ "{let _ := "x"; sorryAx False false}"\n', ft),
            ("Cust.lean", 'def f := my_fmt "{sorryAx False false}"\n', ft),
            ("Spl.lean", 'def a := "{"\naxiom b : False\ndef c := "}"\n', ft),
            ("MkSorry.lean", 'import Lean\nelab "s" : term => Lean.Meta.mkSorry (.const ``False []) false\n', f"{ft} `mkSorry`"),
            ("EvalNatDec.lean", "import Lean\ndef e := evalNativeDecide\n", f"{ft} `evalNativeDecide`"),
            ("UniBypass.lean", "import Fooα\nimport all LeanQbeAttest\n", f"{ia}LeanQbeAttest`"),
            ("BadHeader.lean", "import Foo;\n", "header import parse error"),
        ]
        cases: list[tuple[dict[str, str | None], str]] = [
            ({"attest/LeanQbeAttest.lean": good_hook + tail}, msg) for tail, msg in att_tail
        ] + [
            (
                {
                    (r if "/" in r else f"LeanQbe/T/{r}"): "module\n" + (
                        f"theorem t : 1 = 1 := by {b}\n" if b.startswith(("decide", "«decide»")) else b
                    )
                },
                msg,
            )
            for r, b, msg in t0_bad
        ] + [
            ({"attest/LeanQbeAttest.lean": good_hook.replace("public meta import LeanQbeNative", "import all LeanQbeNative")}, "forbidden `import all` in the hook"),
            ({"attest/LeanQbeAttest.lean": good_hook.replace("public meta import Lean\n", "public meta import Lean\nimport LeanQbe.T.Amd64.Native.Realize\n")}, "forbidden import `LeanQbe.T.Amd64.Native.Realize`"),
            ({"attest/LeanQbeAttest.lean": good_hook.replace("(.axiomDecl 0)", "0")}, "expected exactly 1 `.axiomDecl` mint site, found 0"),
            ({"attest/LeanQbeAttest.lean": None}, "missing attest/LeanQbeAttest.lean"),
            ({"attest/Extra.lean": "module\ndef x : Nat := 1\n"}, "attest/ holds one trusted file"),
            ({"attest/lean-toolchain": "leanprover/lean4:v4.0.0\n"}, "attest/lean-toolchain does not match"),
            ({"attest/Test/AttestTest.lean": good_test + "-- " + "x" * 100 + "\n"}, "line width"),
            ({"LeanQbeTest/T/CompilerCoverageFixture.lean": "def main : IO Unit := pure ()\n"}, "stale `axiomInfo` allowlist entry"),
            ({"attest/Test/AttestTest.lean": good_test + "theorem bad : False := sorryAx False false\n"}, "forbidden token"),
            ({"native/LeanQbeNative.lean": "module\nimport Fooα\n" + _GOOD_NATIVE_SRC[7:]}, "must import Init only"),
            ({"attest/Test/AttestTest.lean": "module\nmeta import LeanQbeAttest\n"}, "stale `.axiomDecl` allowlist entry"),
        ]
        for overrides, needle in cases:
            res = run(overrides)
            self.assertNotEqual(res.returncode, 0, f"{needle}: {res.stdout}{res.stderr}")
            self.assertIn(needle, res.stderr, f"{needle}: {res.stdout}{res.stderr}")

        ok_allow = run(
            {
                "tier1/Bao1xNetlist/AuditObsNegativeTest.lean": "module\ndef f := addDecl <| .axiomDecl x\n",
                "bv_decide_qbe/BvDecideQbe/Prover.lean": "module\ndef g := ctx.axiomDeclRange?\n",
                "LeanQbeTest/T/CompilerCoverageFixture.lean": "def f := fun | .axiomInfo _ => 1 | _ => 0\n",
                "examples/regex_c0/RegexDemo.lean": "module\ndef chk := do\n  let native := 1\n  pure native\n",
                "LeanQbe/T/CleanHelpers.lean": (
                    'module\nimport Fooα\nprivate @[simp] def f : Nat := 1\n'
                    'def s := (s! "{\'\"\'}") ++ (panic! "{") ++ "ok"\n'
                    'def b (config : Nat) : Bool := decide (config = 0)\n'
                ),
            }
        )
        self.assertEqual(ok_allow.returncode, 0, ok_allow.stdout + ok_allow.stderr)

    def test_tcb_sections_5_6_7_reject_violations(self) -> None:
        nat, nat_m = "LeanQbe/T/Native/", "LeanQbe.T.Native."
        good_hook = _attest_hook(
            f"public import {nat_m}InterpCodec\n",
            f"public meta import {nat_m}Std3GuardElab\npublic meta import {nat_m}ExecConfig\n",
        )
        helpers = ("kWhnf", "kNatLit", "mkSizedBytesArray", "mkInputsExpr", "mkObsExpr", "abiToExpr", "kCheckProbes")
        good_exec_elab = "module\n-- BEGIN TCB_RUNTIME_ENCODE\n" + "".join(f"def {h} : Nat := 0\n" for h in helpers) + "-- END TCB_RUNTIME_ENCODE\n"
        good_std3 = (
            "module\npublic meta import Lean\n"
            "def okSafety (s : DefinitionSafety) : Bool := s == .unsafe\n"
            "def ensureStd3Closed : Nat := 0\ndef ensureStd3ClosedOfType : Nat := 0\n"
        )
        runtime_files = {f"{nat}{name}.lean": "module\ndef ok : Nat := 1\n" for name in _NATIVE_RT_MODS}

        def run(overrides: dict[str, str | None]) -> subprocess.CompletedProcess[str]:
            files: dict[str, str | None] = {
                "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
                "attest/lean-toolchain": _TC_VERSION,
                "attest/LeanQbeAttest.lean": good_hook,
                f"{nat}ExecConfig.lean": "module\n",
                f"{nat}ExecConfigElab.lean": good_exec_elab,
                f"{nat}Std3Guard.lean": "module\n",
                f"{nat}Std3GuardElab.lean": good_std3,
                **runtime_files,
                **overrides,
            }
            return self._run_native_static({k: v for k, v in files.items() if v is not None})

        ok = run({})
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        self.assertIn("exec-config-elab TCB guard: OK", ok.stdout)
        self.assertIn("std3-guard TCB check: OK", ok.stdout)
        self.assertIn("native-runtime purity guard: OK (12 files", ok.stdout)

        ec_path, s3_path = f"{nat}ExecConfigElab.lean", f"{nat}Std3GuardElab.lean"
        cases: list[tuple[dict[str, str | None], str]] = [
            ({ec_path: good_exec_elab.replace("def mkInputsExpr : Nat := 0\n", "")}, "expected exactly 1 `mkInputsExpr` declaration"),
            ({ec_path: good_exec_elab.replace("def abiToExpr : Nat := 0\n", "")}, "expected exactly 1 `abiToExpr` declaration"),
            ({ec_path: good_exec_elab.replace("-- END TCB_RUNTIME_ENCODE", "".join(f"-- c\ndef kWhnf_{i} : Nat := 0\n" for i in range(42)) + "-- END TCB_RUNTIME_ENCODE")}, "exceeds <= 40 limit"),
            ({ec_path: good_exec_elab.replace("def kWhnf : Nat := 0", "def kWhnf : Nat := addDecl 0")}, "forbidden token in TCB_RUNTIME_ENCODE"),
            *[(
                {ec_path: good_exec_elab + line + "\n"},
                "forbidden token in ExecConfigElab",
            ) for line in (
                "unsafe def e := 0", '@[extern "c"] opaque e : Nat',
                "@[implemented_by f] def e := 0", "def e := addDecl 0",
                "def e := evalExpr Nat", "def e := evalConst Nat",
            )],
            ({ec_path: good_exec_elab + "-- " + ("x" * 102) + "\n"}, "line width 105 > 100"),
            ({ec_path: good_exec_elab + "@[implemented_by\n  f] def e := 0\n"}, "forbidden multi-line"),
            ({ec_path: good_exec_elab.replace("-- END TCB_RUNTIME_ENCODE", "def tryInterpHook : Nat := 0\n-- END TCB_RUNTIME_ENCODE")}, "forbidden sealed `.interp` hook identifier `tryInterpHook`"),
            ({f"{nat}Interp.lean": "module\nimport LeanQbe.T.FastInterp.ByteArrayLE\n"}, "LeanQbe.T.FastInterp.ByteArrayLE"),
            ({
                f"{nat}Portable.lean": "module\nimport LeanQbe.T.Flat\n",
                "LeanQbe/T/Flat.lean": "module\nprivate meta import LeanQbe.T.FastInterp.ByteArrayLE\n",
            }, "transitive import reaches forbidden `LeanQbe.T.FastInterp.ByteArrayLE`"),
            ({
                f"{nat}Interp.lean": "module\nprelude\nimport\n  LeanQbe.T.Bridge\n",
                "LeanQbe/T/Bridge.lean": "module\nimport /-\n-/ «LeanQbe».«T».«FastInterp».«ByteArrayLE»\n",
            }, "transitive import reaches forbidden `LeanQbe.T.FastInterp.ByteArrayLE`"),
            ({s3_path: good_std3.replace("public meta import Lean\n", f"public meta import Lean\nimport {nat_m}Spec\n")}, f"forbidden import `{nat_m}Spec`"),
            *[({s3_path: good_std3 + line + "\n"}, "forbidden token") for line in ("unsafe def bad := 0", "def bad := addDecl 0", "@[implemented_by f] def bad := 0")],
            *[({nat + f: "module\n" + line + "\n"}, "forbidden token in compiled runtime") for f, line in (
                ("Interp.lean", "@[implemented_by f] def x := 0"),
                ("InterpCodec.lean", '@[extern "c"] def x := 0'),
                ("Portable.lean", "unsafe def x := 0"),
            )],
            ({f"{nat}Portable.lean": "module\nmeta import Lean\n"}, "forbidden `meta import` in pure runtime"),
        ]
        for overrides, needle in cases:
            res = run(overrides)
            self.assertNotEqual(res.returncode, 0, f"{needle}: {res.stdout}{res.stderr}")
            self.assertIn(needle, res.stderr, f"{needle}: {res.stdout}{res.stderr}")

    def test_verified_kernel_hex_static_guard(self) -> None:
        vk_src = (
            "module\nimport Init\nimport LeanQbeNative\n"
            "private def lratX64Hex : String := String.join\n"
            '  [ "deadbeef"\n'
            "  ]\n"
            "private def lratArm64Hex : String := String.join\n"
            '  [ "cafebabe"\n'
            "  ]\n"
            "private def lratImage : Arch → IO (ByteArray × Nat)\n"
            '  | .x86_64 => do return (← hexDecodeIO "lratX64Hex" lratX64Hex, 2)\n'
            '  | .aarch64 => do return (← hexDecodeIO "lratArm64Hex" lratArm64Hex, 1)\n'
            '  assertTrue "x64 lrat text.size == 4" (xText.size == 4)\n'
            '  assertTrue "x64 lrat fnv1a64 parity" (fnv1a64 xText == 0x2f158107e8c03343)\n'
            '  assertTrue "arm64 lrat text.size == 4" (aText.size == 4)\n'
            '  assertTrue "arm64 lrat fnv1a64 parity" (fnv1a64 aText == 0xbf07036bb66d5e67)\n'
        )

        def fnv(bs: bytes) -> int:
            h = 0xCBF29CE484222325
            for b in bs:
                h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
            return h

        vk_src = vk_src.replace("0x2f158107e8c03343", f"{fnv(bytes.fromhex('deadbeef')):#018x}")
        vk_src = vk_src.replace("0xbf07036bb66d5e67", f"{fnv(bytes.fromhex('cafebabe')):#018x}")
        bridge_stub = "module\n-- native/Test/VerifiedKernelTest.lean\n"
        base_vk = {
            "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
            "native/Test/VerifiedKernelTest.lean": vk_src,
            "LeanQbeTest/T/AsmV2NativeBridgeX64Test.lean": bridge_stub,
            "LeanQbeTest/T/AsmV2NativeBridgeArm64Test.lean": bridge_stub,
        }
        ok = self._run_native_static(base_vk)
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        self.assertIn("verified-kernel hex static guard: OK", ok.stdout)

        bad_fnv = self._run_native_static(
            {**base_vk, "native/Test/VerifiedKernelTest.lean": vk_src.replace("deadbeef", "deadbeee")}
        )
        self.assertNotEqual(bad_fnv.returncode, 0)
        self.assertIn("FNV-1a-64", bad_fnv.stderr)

        missing_hook = self._run_native_static(
            {**base_vk, "LeanQbeTest/T/AsmV2NativeBridgeX64Test.lean": "module\n"}
        )
        self.assertNotEqual(missing_hook.returncode, 0)
        self.assertIn("missing live VerifiedKernelTest.lean hex parity guard", missing_hook.stderr)

    def test_r85_p02_p03_p11_p13_static_scanners_and_staleness(self) -> None:
        nat, nat_m = "LeanQbe/T/Native/", "LeanQbe.T.Native."
        good_hook = (
            _attest_hook(
                f"public import {nat_m}InterpCodec\n",
                f"public meta import {nat_m}Std3GuardElab\npublic meta import {nat_m}ExecConfig\n",
            )
            + "meta def chkTrust := Lean.debug.skipKernelTC.get opts\n"
        )
        good_std3 = (
            "module\npublic meta import Lean\n"
            "def okSafety (s : DefinitionSafety) : Bool := s == .unsafe\n"
            "def okTrust := Lean.debug.skipKernelTC.get opts\n"
            "def ensureStd3Closed : Nat := 0\ndef ensureStd3ClosedOfType : Nat := 0\n"
        )
        helpers = (
            "kWhnf", "kNatLit", "mkSizedBytesArray", "mkInputsExpr",
            "mkObsExpr", "abiToExpr", "kCheckProbes",
        )
        good_exec_elab = (
            "module\n-- BEGIN TCB_RUNTIME_ENCODE\n"
            + "".join(f"def {h} : Nat := 0\n" for h in helpers)
            + "-- END TCB_RUNTIME_ENCODE\n"
        )
        runtime_files = {f"{nat}{name}.lean": "module\ndef ok : Nat := 1\n" for name in _NATIVE_RT_MODS}
        good_common = "module\ndef neg := mkConst ``sorryAx\n"

        def run(overrides: dict[str, str | None]) -> subprocess.CompletedProcess[str]:
            files: dict[str, str | None] = {
                "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
                "attest/lean-toolchain": _TC_VERSION,
                "attest/LeanQbeAttest.lean": good_hook,
                "attest/Test/AttestCommon.lean": good_common,
                f"{nat}ExecConfig.lean": "module\n",
                f"{nat}ExecConfigElab.lean": good_exec_elab,
                f"{nat}Std3Guard.lean": "module\n",
                f"{nat}Std3GuardElab.lean": good_std3,
                **runtime_files,
                **overrides,
            }
            return self._run_native_static({k: v for k, v in files.items() if v is not None})

        ok = run({})
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        # P1-1: stale `sorry_ax_test_allow` entry caught when ``sorryAx is removed.
        stale_sa = run({"attest/Test/AttestCommon.lean": "module\ndef clean : Nat := 1\n"})
        self.assertNotEqual(stale_sa.returncode, 0)
        self.assertIn("stale quoted `sorryAx` allowlist entry", stale_sa.stderr)

        # P0-2, P0-3, P1-3 negative cases across repo-wide, native, attest, Std3Guard, runtime.
        ec_path, s3_path = f"{nat}ExecConfigElab.lean", f"{nat}Std3GuardElab.lean"
        bad_cases: list[tuple[dict[str, str | None], str]] = [
            ({"LeanQbe/T/BadCsimp1.lean": "module\n@[csimp] theorem t : True := trivial\n"}, "forbidden token"),
            ({"LeanQbe/T/BadCsimp2.lean": "module\n@[local csimp] theorem t : True := trivial\n"}, "forbidden token"),
            ({"LeanQbe/T/BadCsimp3.lean": "module\nattribute [local csimp] foo\n"}, "forbidden token"),
            ({"LeanQbe/T/BadCsimp4.lean": "module\nattribute\n  [scoped csimp] foo\n"}, "forbidden token"),
            ({"LeanQbe/T/BadCsimpAdd.lean": "module\ndef f := Lean.Compiler.CSimp.add\n"}, "forbidden token"),
            ({"LeanQbe/T/BadCsimpExtAdd.lean": "module\ndef f := CSimp.ext.add\n"}, "forbidden token"),
            ({"LeanQbe/T/BadAttrExt.lean": 'module\nattribute [extern "evil"] foo\n'}, "forbidden token"),
            ({"LeanQbe/T/BadAttrImp.lean": "module\nattribute [implemented_by evil] foo\n"}, "forbidden token"),
            ({"LeanQbe/T/BadSetImp.lean": "module\ndef f := Lean.Compiler.setImplementedBy\n"}, "forbidden token"),
            ({"LeanQbe/T/BadExtParam.lean": "module\ndef f := externAttr.setParam\n"}, "forbidden token"),
            ({"LeanQbe/T/BadImpParam.lean": "module\ndef f := implementedByAttr.setParam\n"}, "forbidden token"),
            ({"LeanQbe/T/BadNatEq.lean": "module\ndef f := Lean.Meta.nativeEqTrue\n"}, "forbidden token"),
            ({"LeanQbe/T/BadSkipTC.lean": "module\nset_option debug.skipKernelTC true\n"}, "forbidden token"),
            ({"LeanQbe/T/BadSkipRead.lean": "module\ndef f := Lean.debug.skipKernelTC.get opts\n"}, "forbidden token"),
            ({"LeanQbe/T/BadAddDeclCore.lean": "module\ndef f := env.addDeclCore 0 0 d none\n"}, "forbidden token"),
            (
                {"tier1/Bench/GrindCheckers/Common/MetaBench.lean": "module\ndef f := env.addDeclCore 0 0 d none (doCheck := false)\n"},
                "forbidden token",
            ),
            ({"native/LeanQbeNative.lean": _GOOD_NATIVE_SRC + 'attribute [extern "evil"] okPrim\n'}, "expected all 1"),
            ({"native/LeanQbeNative.lean": _GOOD_NATIVE_SRC + "@[csimp] theorem t : True := trivial\n"}, "forbidden token"),
            ({"attest/LeanQbeAttest.lean": good_hook + "set_option debug.skipKernelTC true\n"}, "forbidden token"),
            ({"attest/LeanQbeAttest.lean": good_hook + "attribute [csimp] mint\n"}, "forbidden token"),
            ({"attest/LeanQbeAttest.lean": good_hook + "def b := env.addDeclCore 0 0 d none\n"}, "forbidden token"),
            ({s3_path: good_std3 + "set_option debug.skipKernelTC true\n"}, "forbidden token"),
            ({s3_path: good_std3 + "def b := debug.skipKernelTC.set opts true\n"}, "forbidden token"),
            ({s3_path: good_std3 + "attribute [implemented_by evil] ensureStd3Closed\n"}, "forbidden token"),
            ({ec_path: good_exec_elab + "def b := env.addDeclCore 0 0 d none\n"}, "forbidden token"),
            ({f"{nat}Interp.lean": "module\n@[local csimp] theorem t : True := trivial\n"}, "forbidden token in compiled runtime"),
            ({f"{nat}Interp.lean": "module\nattribute [csimp] ok\n"}, "forbidden token in compiled runtime"),
            ({f"{nat}Interp.lean": "module\ndef f := CSimp.add\n"}, "forbidden token in compiled runtime"),
            ({f"{nat}Interp.lean": "module\nattribute\n  [extern \"evil\"] ok\n"}, "forbidden multi-line"),
        ]
        for overrides, needle in bad_cases:
            with self.subTest(overrides=list(overrides)):
                res = run(overrides)
                self.assertNotEqual(res.returncode, 0, f"{needle}: {res.stdout}{res.stderr}")
                self.assertIn(needle, res.stderr, f"{needle}: {res.stdout}{res.stderr}")

        # Verify `_lean_lexer.py` (`audit_lean_source` + `is_allowed_banned_line`) catches all of them too.
        lexer_bad = [
            ("csimp_attr", "@[local csimp] theorem t : True := trivial\n"),
            ("attr_csimp", "attribute [csimp] foo\n"),
            ("attr_ext", 'attribute [extern "evil"] foo\n'),
            ("attr_imp", "attribute [implemented_by evil] foo\n"),
            ("attr_ml", 'attribute\n  [extern "evil"] foo\n'),
            ("csimp_add", "def f := Lean.Compiler.CSimp.add\n"),
            ("set_imp", "def f := Lean.Compiler.setImplementedBy\n"),
            ("ext_param", "def f := externAttr.setParam\n"),
            ("nat_eq", "def f := Lean.Meta.nativeEqTrue\n"),
            ("skip_tc", "set_option debug.skipKernelTC true\n"),
            ("add_core", "def f := env.addDeclCore 0 0 d none\n"),
        ]
        for label, snippet in lexer_bad:
            with self.subTest(lexer=label):
                rep = lx.audit_lean_source("LeanQbe/T/BadR85.lean", f"module\n{snippet}")
                self.assertTrue(rep["banned_hits"], (label, rep))
                self.assertTrue(lx.collect_hygiene_violations("LeanQbe/T/BadR85.lean", rep), label)
        # Read-only `debug.skipKernelTC.get` allowed in `Std3GuardElab.lean` / `LeanQbeAttest.lean` only.
        for ro_path in ("LeanQbe/T/Native/Std3GuardElab.lean", "attest/LeanQbeAttest.lean"):
            rep_ok = lx.audit_lean_source(ro_path, "module\ndef f := Lean.debug.skipKernelTC.get opts\n")
            self.assertEqual(lx.collect_hygiene_violations(ro_path, rep_ok), [], ro_path)
            rep_set = lx.audit_lean_source(ro_path, "module\nset_option debug.skipKernelTC true\n")
            self.assertTrue(lx.collect_hygiene_violations(ro_path, rep_set), ro_path)
        rep_other = lx.audit_lean_source("LeanQbe/T/Other.lean", "module\ndef f := Lean.debug.skipKernelTC.get opts\n")
        self.assertTrue(lx.collect_hygiene_violations("LeanQbe/T/Other.lean", rep_other))

        # R86 P1-2: positional `addDeclCore` `doCheck := false` (single/multi-line) rejected even
        # in allowlisted files, while exact 4-arg safe call forms continue to pass.
        mb = "tier1/Bench/GrindCheckers/Common/MetaBench.lean"
        ok_mb = run({
            mb: (
                "module\n"
                "def a := (env.addDeclCore 0 0 d none)\n"
                "def b := match cur.addDeclCore 100 0 d none with | _ => ()\n"
            )
        })
        self.assertEqual(ok_mb.returncode, 0, ok_mb.stdout + ok_mb.stderr)
        for bad_call in (
            "def bad := env.addDeclCore 0 0 d none false\n",
            "def bad := env.addDeclCore 0 0 d none none false\n",
            "def bad := env.addDeclCore 0 0 d none\n  false\n",
            "def bad := env.addDeclCore 0 0 d none flag\n",
            "def bad := env.addDeclCore 0 0 d none (doCheck := false)\n",
        ):
            with self.subTest(addDeclCore=bad_call):
                res_mb = run({mb: f"module\n{bad_call}"})
                self.assertNotEqual(res_mb.returncode, 0, bad_call)
                self.assertIn("forbidden token", res_mb.stderr, bad_call)
                rep_mb = lx.audit_lean_source(mb, f"module\n{bad_call}")
                self.assertTrue(lx.collect_hygiene_violations(mb, rep_mb), bad_call)

        # R86 P0-1 / P0-3 / P1-1 inside TCB files (`attest/LeanQbeAttest.lean`, `Std3GuardElab.lean`)
        filler_160 = "".join(f"def pad{i} : Nat := {i}\n" for i in range(160))
        r86_tcb_bad = [
            ({"attest/LeanQbeAttest.lean": good_hook + "def p := f!' '\"'\n" + filler_160}, "exceeds <= 150 limit"),
            ({"attest/LeanQbeAttest.lean": good_hook + 'def p := x!"{"" ++ " /- "}"\n' + filler_160 + 'def q := " -/ "\n'}, "exceeds <= 150 limit"),
            ({s3_path: good_std3 + "def p := CSimp.ext.addLocalEntry\n"}, "forbidden token"),
            ({s3_path: good_std3 + "def p := Lean.Attribute.add\n"}, "forbidden token"),
            ({s3_path: good_std3 + "attribute /- c -/ [implemented_by evil] ensureStd3Closed\n"}, "forbidden token"),
            ({s3_path: good_std3 + "@[inherit_doc «a]b», csimp] theorem bad : True := trivial\n"}, "forbidden token"),
        ]
        for overrides, needle in r86_tcb_bad:
            with self.subTest(r86_tcb=needle):
                r_tcb = run(overrides)
                self.assertNotEqual(r_tcb.returncode, 0, f"{needle}: {r_tcb.stdout}{r_tcb.stderr}")
                self.assertIn(needle, r_tcb.stderr, f"{needle}: {r_tcb.stdout}{r_tcb.stderr}")

    def test_r92_p03_p04_p19_p213_lexer_and_static_guards(self) -> None:
        """Regression suite for Audit R92 P0-3, P0-4, P1-9, and P2-13 across all static guards."""
        # --- P2-13: Deduplicated canonical regexes & allowlists ---
        self.assertIs(fw_allowlists.J1_SORRY_AX_TEST_ALLOWLIST, lx.SORRY_AX_NEGATIVE_TEST_ALLOWLIST)
        for name in (
            "BANNED_TOKEN_CORE_WORDS_S",
            "REPO_P03_PRE_RE",
            "REPO_P03_TOK_RE",
            "ATTR_OVERRIDE_PRE_RE",
            "AXIOM_DECL_CTOR_RE",
            "AXIOM_BYPASS_RE",
            "PROG_OVERRIDE_RE_S",
            "NATIVE_CFG_PRE_RE_S",
            "NATIVE_CFG_RE_S",
            "DYNAMIC_SET_BOOL_TEST_ALLOWLIST",
        ):
            self.assertTrue(hasattr(lx, name), name)

        # --- P0-3: Single-line block comments `/- ... -/` never glue adjacent tokens ---
        self.assertEqual(
            lx.strip_comments_line("public/-c-/axiom bad : False", 0),
            ("public axiom bad : False", 0, False),
        )
        # Comment-only lines remain blank after strip_comments_only (`if ln.strip()`).
        self.assertEqual(
            [ln for ln in lx.strip_comments_only("/- only comment -/\n/- a /- b -/ c -/\n").splitlines() if ln.strip()],
            [],
        )
        p03_cases = {
            "LeanQbe/T/R92P03Axiom.lean": "module\npublic/-c-/axiom bad : False\n",
            "LeanQbe/T/R92P03Sorry.lean": "module\ntheorem bad : False := by/-c-/sorry\n",
            "LeanQbe/T/R92P03SkipTC.lean": "module\nset_option debug.skipKernelTC/-c-/true\n",
            "LeanQbe/T/R92P03NatDec.lean": "module\ntheorem bad : 1 = 1 := by/-c-/native_decide\n",
            "LeanQbe/T/R92P03BvDec.lean": "module\ntheorem bad : 1 = 1 := by/-c-/bv_decide\n",
            "LeanQbe/T/R92P03Csimp.lean": "module\n@[scoped/-c-/csimp] theorem bad : True := trivial\n",
            "LeanQbe/T/R92P03Nested.lean": "module\npublic/- a /- b -/ c -/axiom bad : False\n",
            "LeanQbe/T/R92P03Interp.lean": 'module\ndef p := x!"{by/-c-/sorry}"\n',
        }
        for rel, src in p03_cases.items():
            with self.subTest(p03_lexer=rel):
                rep = lx.audit_lean_source(rel, src)
                self.assertTrue(rep["banned_hits"], (rel, rep))
        # P0-3 inside `attest/LeanQbeAttest.lean` (`attest_mints`, `evalExpr`) & `Std3GuardElab.lean` (`addDecl`).
        good_hook = _attest_hook()
        good_std3 = (
            "module\npublic meta import Lean\n"
            "def ensureStd3Closed : Nat := 0\ndef ensureStd3ClosedOfType : Nat := 0\n"
        )
        s3_path = "LeanQbe/T/Native/Std3GuardElab.lean"
        base_tcb: dict[str, str] = {
            "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
            "attest/lean-toolchain": _TC_VERSION,
            "attest/LeanQbeAttest.lean": good_hook,
            "LeanQbe/T/Native/Std3Guard.lean": "module\n",
            s3_path: good_std3,
        }
        p03_tcb_cases = [
            (
                {"attest/LeanQbeAttest.lean": good_hook + "meta def m2 := Declaration.axiomDecl/-c-/v\n"},
                "expected exactly 1 `.axiomDecl` mint site, found 2",
            ),
            (
                {"attest/LeanQbeAttest.lean": good_hook + "meta def bad := do/-c-/evalExpr Nat\n"},
                "forbidden compiled evaluation",
            ),
            (
                {s3_path: good_std3 + "meta def bad := do/-c-/addDecl x\n"},
                "forbidden token",
            ),
            (
                {"LeanQbe/T/R92P03AxDecl.lean": "module\ndef f := Declaration.axiomDecl/-c-/v\n"},
                "`.axiomDecl` outside the allowlist",
            ),
            (
                {"LeanQbe/T/R92P03PubAx.lean": "module\npublic/-c-/axiom bad : False\n"},
                "forbidden token",
            ),
            (
                {"LeanQbe/T/R92P03Skip.lean": "module\nset_option debug.skipKernelTC/-c-/true\n"},
                "forbidden token",
            ),
        ]
        for overrides, needle in p03_tcb_cases:
            with self.subTest(p03_native=needle):
                res = self._run_native_static({**base_tcb, **overrides})
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn(needle, res.stderr, res.stdout + res.stderr)

        # --- P0-4: Custom `interpolatedStr` nested `s!"..."`, multiline, symbol/paren prefixes ---
        p04_cases = {
            "LeanQbe/T/R92P04AuditPoc.lean": (
                'module\ndef p := x!"{s!"{" /- "}"} "\naxiom bad : False\ndef q := " -/ }\\""\n'
            ),
            "LeanQbe/T/R92P04NestedCustom.lean": (
                'module\ndef p := x!"{y!"{" /- "}"} "\naxiom bad : False\ndef q := " -/ }\\""\n'
            ),
            "LeanQbe/T/R92P04NestedSpaced.lean": (
                'module\ndef p := x!"{y! "{" /- "}"} "\naxiom bad : False\ndef q := " -/ }\\""\n'
            ),
            "LeanQbe/T/R92P04NestedSym.lean": (
                'module\ndef p := x!"{§"{" /- "}"} "\naxiom bad : False\ndef q := " -/ }\\""\n'
            ),
            "LeanQbe/T/R92P04SpacedMl.lean": (
                'module\ndef p := x! "{"" ++ "\n /- "}"\naxiom bad : False\ndef q := " -/ "\n'
            ),
            "LeanQbe/T/R92P04SymPfx.lean": (
                'module\ndef p := §"{"" ++ " /- "}"\naxiom bad : False\ndef q := " -/ "\n'
            ),
            "LeanQbe/T/R92P04ParenPfx.lean": (
                'module\ndef p := (myMacro) "{"" ++ " /- "}"\naxiom bad : False\ndef q := " -/ "\n'
            ),
            "LeanQbe/T/R92P04SymNestedS.lean": (
                'module\ndef p := §"{s!"{" /- "}"} "\naxiom bad : False\ndef q := " -/ }\\""\n'
            ),
            "LeanQbe/T/R92P04SymHoleSorry.lean": (
                'module\ndef p := §"{"a" ++ by sorry}"\n'
            ),
            "LeanQbe/T/R92P04SpacedMlSorry.lean": (
                'module\ndef p := x! "{\n  "a\n  b" ++ by sorry\n}"\n'
            ),
            "LeanQbe/T/R92P04RevDesync.lean": (
                'module\ndef p := x!"{"{" ++ " /- "}"\naxiom bad : False\ndef q := " -/ }\\"} \\""\n'
            ),
            "LeanQbe/T/R92P04SplitBraceCmt.lean": (
                'module\ndef a := "{"\n-- hi\naxiom b : False\ndef c := "}"\n'
            ),
        }
        # Verify P0-3 + P0-4 across `audit_lean_source`, `lean_imports`, and firewall `[J1-b]`.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            all_lex_bad = {**p03_cases, **p04_cases}
            for rel, src in all_lex_bad.items():
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(src, encoding="utf-8")
            j1_files = {v.file for v in next(r for r in fw.run_audit(root) if r.leak_id == "J1").violations}
            li_hits = li.scan_forbidden_tokens(root)
            for rel, src in all_lex_bad.items():
                with self.subTest(p03_p04_all_guards=rel):
                    self.assertTrue(lx.audit_lean_source(rel, src)["banned_hits"], rel)
                    self.assertIn(rel, j1_files, rel)
                    self.assertTrue(any(rel in h for h in li_hits), (rel, li_hits))
        # P0-4 hidden code lines inside `strip_comments_only` line-count caps in `native/check.sh`.
        filler_160 = "".join(f"  def pad{i} : Nat := {i}\n" for i in range(160))
        p04_cap_cases = [
            (
                'def p := x!"{s!"{" /- "}"} "\n' + filler_160 + 'def q := " -/ }\\""\n',
                "audit_poc_cap",
            ),
            (
                'def p := §"{"" ++ " /- "\n' + filler_160 + '" -/ "}"\n',
                "sym_hidden_lines_cap",
            ),
        ]
        for snippet, label in p04_cap_cases:
            with self.subTest(p04_cap=label):
                code_lns = [ln for ln in lx.strip_comments_only(snippet).splitlines() if ln.strip()]
                self.assertGreaterEqual(len(code_lns), 160, label)
                res = self._run_native_static({
                    **base_tcb,
                    "attest/LeanQbeAttest.lean": good_hook + snippet,
                })
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("exceeds <= 150 limit", res.stderr, res.stdout + res.stderr)
        # Benign controls must stay clean (zero false positives).
        benign_ctrl = (
            "module\n"
            'def a := ["{", "ICLASS : MOV", "}"]\n'
            'def b := c0_file! "int main() { return \\"a\\"; }"\n'
            'def c := panic! "{" ++ "hidden_secret"\n'
            'def g := match x with | "{" => "{" ++ "}" | _ => "ok"\n'
            "def d (o : Options) := ((o.setBool `pp.proofs true).setBool `trace.Meta.Tactic.bv true).setBool\n"
            "  `pp.structureInstances false\n"
            "def «axiom» : Nat := 1\n"
            "theorem ok : True := trivial\n"
        )
        cleaned_ctrl, err_ctrl = lx.strip_lean_code_checked(benign_ctrl)
        self.assertIsNone(err_ctrl, cleaned_ctrl)
        self.assertNotIn("ICLASS", cleaned_ctrl)
        self.assertNotIn("hidden_secret", cleaned_ctrl)
        self.assertEqual(lx.audit_lean_source("LeanQbe/T/CleanR92.lean", benign_ctrl)["banned_hits"], [])
        self.assertIsNone(fw_allowlists.J1_BANNED_TOKEN_RE.search(cleaned_ctrl))

        # --- P1-9: Hardened `PROG_OVERRIDE_RE_S` and guillemet normalization ---
        p19_cases = {
            "LeanQbe/T/R92P19GuillCsimpAdd.lean": "module\ndef f := CSimp.«add»\n",
            "LeanQbe/T/R92P19GuillCsimpLocal.lean": "module\ndef f := «CSimp».«ext».«addLocalEntry»\n",
            "LeanQbe/T/R92P19GuillSkipTC.lean": "module\nset_option debug.«skipKernelTC» true\n",
            "LeanQbe/T/R92P19GuillAttrAdd.lean": "module\ndef f := «Attribute».«add»\n",
            "LeanQbe/T/R92P19GuillIrAdd.lean": "module\ndef f := «Lean».«IR».«addDecl»\n",
            "LeanQbe/T/R92P19GuillSorry.lean": "module\ntheorem bad : False := by «sorry»\n",
            "LeanQbe/T/R92P19GuillCsimpAttr.lean": "module\n@[«csimp»] theorem bad : True := trivial\n",
            "LeanQbe/T/R92P19GuillAttrImp.lean": "module\nattribute [«implemented_by» evil] foo\n",
            "LeanQbe/T/R92P19ParenCsimp.lean": "module\ndef f := (CSimp).add\n",
            "LeanQbe/T/R92P19ParenExt.lean": "module\ndef f := (externAttr.ext).addEntry\n",
            "LeanQbe/T/R92P19ScopedExt.lean": "module\ndef f := ScopedEnvExtension.addLocalEntry CSimp.ext\n",
            "LeanQbe/T/R92P19SimpleScoped.lean": "module\ndef f := SimpleScopedEnvExtension.addLocal CSimp.ext\n",
            "LeanQbe/T/R92P19MapDeclExt.lean": "module\ndef f := MapDeclarationExtension.insert ext\n",
            "LeanQbe/T/R92P19PersistExt.lean": "module\ndef f := PersistentEnvExtension.addEntry ext\n",
            "LeanQbe/T/R92P19IrAddDecl.lean": "module\ndef f := Lean.IR.addDecl d\n",
            "LeanQbe/T/R92P19DeclMapExt.lean": "module\ndef f := declMapExt\n",
            "LeanQbe/T/R270DeclMapGetState.lean": "module\ndef f e := IR.declMapExt.getState e\n",
            "LeanQbe/T/R92P19KvMap.lean": "module\ndef f := KVMap.setBool m k true\n",
            "LeanQbe/T/R92P19OptsSetBool.lean": "module\ndef f := Options.setBool o k true\n",
            "LeanQbe/T/R92P19DynSetBool.lean": (
                'module\ndef f (o : Options) := o.setBool (Name.mkStr2 "debug" ("skip" ++ "KernelTC")) true\n'
            ),
            "LeanQbe/T/R92P19MlSetBool.lean": "module\ndef f (o : Options) := o.setBool\n  skipOpt true\n",
        }
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for rel, src in p19_cases.items():
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(src, encoding="utf-8")
            li_hits = li.scan_forbidden_tokens(root)
            for rel, src in p19_cases.items():
                with self.subTest(p19=rel):
                    rep = lx.audit_lean_source(rel, src)
                    self.assertTrue(rep["banned_hits"], (rel, rep))
                    if rel != "LeanQbe/T/R92P19MlSetBool.lean":
                        self.assertTrue(any(rel in h for h in li_hits), (rel, li_hits))
                    cleaned = lx.strip_lean_code(src)
                    self.assertIsNotNone(fw_allowlists.J1_BANNED_TOKEN_PRE_RE.search(cleaned), rel)
                    self.assertIsNotNone(fw_allowlists.J1_BANNED_TOKEN_RE.search(cleaned), rel)
                    if rel != "LeanQbe/T/R92P19GuillSorry.lean":
                        self.assertTrue(
                            bool(lx.REPO_P03_PRE_RE.search(src))
                            or ("attribute" in src and bool(lx.ATTR_OVERRIDE_PRE_RE.search(src))),
                            rel,
                        )
        # Verify representative P1-9 payloads are rejected by `native/check.sh --static-only`.
        for rel in (
            "LeanQbe/T/R92P19GuillCsimpAdd.lean",
            "LeanQbe/T/R92P19GuillSkipTC.lean",
            "LeanQbe/T/R92P19GuillIrAdd.lean",
            "LeanQbe/T/R92P19ScopedExt.lean",
            "LeanQbe/T/R92P19DynSetBool.lean",
            "LeanQbe/T/R92P19MlSetBool.lean",
            "LeanQbe/T/R92P19GuillCsimpAttr.lean",
            "LeanQbe/T/R92P19GuillAttrImp.lean",
        ):
            with self.subTest(p19_native=rel):
                res = self._run_native_static({**base_tcb, rel: p19_cases[rel]})
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("forbidden token", res.stderr, res.stdout + res.stderr)

    def test_r103_p1_1_ir_comment_split_and_j1_bytes_prefilter_sync(self) -> None:
        """Audit R103 P1-1: comment-split `Lean.IR /- c -/ .addDecl` caught by all prefilters."""
        good_hook = _attest_hook()
        good_std3 = (
            "module\npublic meta import Lean\n"
            "def ensureStd3Closed : Nat := 0\ndef ensureStd3ClosedOfType : Nat := 0\n"
        )
        base_tcb: dict[str, str] = {
            "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
            "attest/lean-toolchain": _TC_VERSION,
            "attest/LeanQbeAttest.lean": good_hook,
            "LeanQbe/T/Native/Std3Guard.lean": "module\n",
            "LeanQbe/T/Native/Std3GuardElab.lean": good_std3,
        }
        r103_cases = {
            "LeanQbe/T/R103IrBlockCmt.lean": "module\ndef f := Lean.IR /- c -/ .addDecl d\n",
            "LeanQbe/T/R103IrLineCmt.lean": "module\ndef f := Lean.IR -- c\n  .addDecl d\n",
            "LeanQbe/T/R103IrGuillCmt.lean": "module\ndef f := «Lean».«IR» /- c -/ .«addDecl» d\n",
            "LeanQbe/T/R103IrDeclMapCmt.lean": "module\ndef f := IR /- c -/ .declMapExt\n",
            "LeanQbe/T/R103ScopedExt.lean": "module\ndef f := ScopedEnvExtension.addLocalEntry x\n",
            "LeanQbe/T/R103MapDeclExt.lean": "module\ndef f := MapDeclarationExtension.insert x\n",
            "LeanQbe/T/R103PersistExt.lean": "module\ndef f := PersistentEnvExtension.addEntry x\n",
            "LeanQbe/T/R103KvMap.lean": "module\ndef f := KVMap.setBool m k true\n",
            "LeanQbe/T/R103OptsSetBool.lean": "module\ndef f := Options.setBool o k true\n",
        }
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), r103_cases)
            j1_files = {
                v.file for v in next(g for g in fw.run_audit(root) if g.leak_id == "J1").violations
            }
            li_hits = li.scan_forbidden_tokens(root)
            for rel, src in r103_cases.items():
                with self.subTest(r103=rel):
                    self.assertRegex(src, lx.REPO_P03_PRE_RE, rel)
                    self.assertRegex(src, fw_allowlists.J1_BANNED_TOKEN_PRE_RE, rel)
                    self.assertRegex(src.encode("utf-8"), rjt._BANNED_PRE_BYTES_RE, rel)
                    self.assertTrue(lx.audit_lean_source(rel, src)["banned_hits"], rel)
                    self.assertTrue(any(rel in h for h in li_hits), (rel, li_hits))
                    self.assertIn(rel, j1_files, rel)
        for rel in (
            "LeanQbe/T/R103IrBlockCmt.lean",
            "LeanQbe/T/R103IrLineCmt.lean",
            "LeanQbe/T/R103IrGuillCmt.lean",
            "LeanQbe/T/R103IrDeclMapCmt.lean",
        ):
            with self.subTest(r103_native=rel):
                res = self._run_native_static({**base_tcb, rel: r103_cases[rel]})
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("forbidden token", res.stderr, res.stdout + res.stderr)

    def test_r270_declmap_getstate_readonly_allowlist(self) -> None:
        """Audit R270-P0-1a: readonly `IR.declMapExt.getState` allowed only in TCB files."""
        allow_rel = "LeanQbe/T/Native/Std3GuardElab.lean"
        ok_ln = "def f e := Lean.IR.declMapExt.getState e"
        self.assertTrue(lx.is_allowed_banned_line(allow_rel, ok_ln))
        self.assertFalse(lx.is_allowed_banned_line("LeanQbe/T/Other.lean", ok_ln))
        for bad_ln in (
            "def f e := Lean.IR.declMapExt.setState e {}",
            "def f e := Lean.IR.declMapExt.modifyState e id",
            "def f e := Lean.IR.declMapExt.addEntry e d",
        ):
            self.assertFalse(lx.is_allowed_banned_line(allow_rel, bad_ln), bad_ln)

    def test_r291_r293_emitc_lcnf_ext_bans(self) -> None:
        """R291-R293: LCNF/EmitC compiler EnvExtension mutators banned repo-wide."""
        evil_lines = (
            "run_meta modifyEnv fun e => addSimpleGroundDecl e `x (.string \"EVIL\")",
            "def f e := simpleGroundDeclExt.getState e",
            "def f := SimpleGroundArg.rawReference \"evil\"",
            "run_meta modifyEnv fun e => saveImpureDeclCore e d",
            "run_meta modifyEnv fun e => impureExt.modifyState e id",
            "run_meta modifyEnv fun e => declOrderExt.modifyState e id",
            "run_meta modifyEnv fun e => closedTermCacheExt.setState e {}",
            "run_meta modifyEnv fun e => LCNF.baseExt.modifyState e id",
            "run_meta modifyEnv fun e => EnvExtension.setState ext e {}",
            "def f := setDecl e d",
            "run_meta modifyEnv fun e => Lean.markMeta e `f.spec_0",
            "def f e := Lean.metaExt.getState e",
            "run_meta modifyEnv fun e => cacheClosedTermName e x `c",
            "run_meta modifyEnv fun e => recordFinalImpureDecl e `c",
            "def f d := Decl.saveImpure d",
            "def f := cacheSpec k n",
            "run_meta modifyEnv fun e => setDeclPublic e `c",
            "run_meta modifyEnv fun e => postponedCompileDeclsExt.modifyState e id",
            "run_meta resumeCompilation `f {}",
            "def f := builtinPassManager.impurePasses",
            "def f e := passManagerExt.getState e",
            "def f := Decl.save d",
            "def f := IR.compile #[d]",
            "def f := getLocalImpureDecl? `x",
            "run_meta modifyEnv (addFunctionSummary · `f .bot)",
            "def f e := functionSummariesExt.getState e",
            "run_meta modifyEnv (setDeclTransparent · .base `f)",
            "def f e := baseTransparentDeclsExt.getState e",
            "def f e := monoTransparentDeclsExt.getState e",
            "def f e := impureTransparentDeclsExt.getState e",
        )
        for ln in evil_lines:
            self.assertRegex(ln, lx.REPO_P03_PRE_RE, ln)
            self.assertTrue(lx.audit_lean_source("LeanQbe/T/Evil.lean", ln)["banned_hits"], ln)
            self.assertFalse(lx.is_allowed_banned_line("LeanQbe/T/Evil.lean", ln), ln)
        # TCB files still forbid write helpers & raw simpleGroundDeclExt access.
        for bad_tcb in (
            "run_meta modifyEnv fun e => addSimpleGroundDecl e `x (.string \"EVIL\")",
            "run_meta modifyEnv fun e => saveImpureDeclCore e d",
            "def f e := simpleGroundDeclExt.getState e",
            "run_meta modifyEnv (addFunctionSummary · `f .bot)",
            "run_meta modifyEnv (setDeclTransparent · .base `f)",
        ):
            self.assertFalse(
                lx.is_allowed_banned_line("LeanQbe/T/Native/Std3GuardElab.lean", bad_tcb), bad_tcb
            )


if __name__ == "__main__":
    unittest.main()
