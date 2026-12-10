#!/usr/bin/env python3
"""Unit tests for P0-1 TCB, `@[expose]`, and Kissat `Proofs/`/`Spec/` guards in `preflight.sh`."""

from __future__ import annotations

import contextlib
import dataclasses
import io
import multiprocessing
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import _common  # noqa: E402
from _common import git_ok  # noqa: E402
import c0_layout  # noqa: E402
import check_readme_claims as crc  # noqa: E402
import l2_audit  # noqa: E402
import lean_imports as li  # noqa: E402
from lean_imports import parse_imports_text, strip_lean_code  # noqa: E402

_FAST_GIT_ENV: dict[str, str] = {
    "GIT_CONFIG_GLOBAL": "/dev/null",
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_AUTHOR_NAME": "Test",
    "GIT_COMMITTER_NAME": "Test",
    "GIT_AUTHOR_EMAIL": "test@example.com",
    "GIT_COMMITTER_EMAIL": "test@example.com",
}


def _extract_step_1c_code() -> object:
    """Compile `step_1c_large_files` Python guard verbatim from `scripts/preflight.sh`."""
    txt = (SCRIPTS_DIR / "preflight.sh").read_text(encoding="utf-8")
    m = re.search(
        r'step_1c_large_files\(\) \{\n\s*timeout 15 python3 -B - "\$BASE" "\$ROOT" <<\'PY\'\n(.*?)\nPY\n\}',
        txt,
        re.S,
    )
    if m is None:
        raise RuntimeError("step_1c_large_files Python block not found in scripts/preflight.sh")
    return compile(m.group(1), str(SCRIPTS_DIR / "preflight.sh") + ":step_1c", "exec")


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


@contextlib.contextmanager
def _c0_memoized_scope_maps():
    """Memoize `c0_layout` per-scope source/fn maps across audit checks."""
    orig_resolve = c0_layout.resolve_scope_src_map
    orig_all = c0_layout.extract_scope_all_cfns
    src_cache: dict[tuple[str, str], dict[str, tuple[str, ...]] | None] = {}
    all_cache: dict[tuple[str, str], frozenset[str] | None] = {}

    def cached_resolve(scope: c0_layout.C0Scope, root: Path) -> dict[str, tuple[str, ...]] | None:
        key = (scope.name, str(root))
        if key not in src_cache:
            src_cache[key] = orig_resolve(scope, root)
        return src_cache[key]

    def cached_all(
        scope: c0_layout.C0Scope, root: Path, cache: dict[tuple[str, str], frozenset[str] | None]
    ) -> frozenset[str] | None:
        key = (scope.name, str(root))
        if key not in all_cache:
            all_cache[key] = orig_all(scope, root, cache)
        return all_cache[key]

    with (
        mock.patch.object(c0_layout, "resolve_scope_src_map", cached_resolve),
        mock.patch.object(c0_layout, "extract_scope_all_cfns", cached_all),
    ):
        yield


def _audit_chunk_worker(items: list[tuple[str, str, str]]) -> list[str]:
    """Audit a shard of `(kind, scope_name, rel)` items across C0 scopes on `REPO_ROOT`."""
    cfn_cache: dict[tuple[str, str], frozenset[str] | None] = {}
    scope_by_name = {s.name: s for s in c0_layout.SCOPES}
    ported_cache: dict[str, set[str] | frozenset[str]] = {}
    baseline: dict[str, int] | None = None
    violations: list[str] = []
    with _c0_memoized_scope_maps():
        for kind, scope_name, rel in items:
            if kind == "file":
                raw_text = (REPO_ROOT / rel).read_text(encoding="utf-8")
                raw_lines = raw_text.splitlines()
                cleaned_lines = strip_lean_code(raw_text).splitlines()
                if len(cleaned_lines) < len(raw_lines):
                    cleaned_lines.extend([""] * (len(raw_lines) - len(cleaned_lines)))
                violations.extend(
                    c0_layout.check_changed_file(
                        rel, raw_text, cleaned_lines, set(range(1, len(raw_lines) + 1)),
                        REPO_ROOT, raw_lines=raw_lines, cfn_cache=cfn_cache, fail_on_gf_r7=False,
                    )
                )
            elif kind == "legacy":
                scope = scope_by_name[scope_name]
                if baseline is None:
                    baseline = c0_layout.load_legacy_baseline(REPO_ROOT / c0_layout.BASELINE_REL_PATH)
                leg_rels = c0_layout.collect_scope_legacy_files(scope, REPO_ROOT)
                for leg_rel in leg_rels:
                    if leg_rel in baseline:
                        cur_loc = len((REPO_ROOT / leg_rel).read_text(encoding="utf-8").splitlines())
                        if cur_loc > baseline[leg_rel]:
                            violations.append(
                                f"{leg_rel}:1: legacy file grew above baseline ({baseline[leg_rel]} -> {cur_loc} LOC)"
                            )
                if scope_name not in ported_cache:
                    ported_cache[scope_name] = c0_layout._collect_ported_fns(scope, REPO_ROOT)
                violations.extend(
                    c0_layout._check_r11_on_files(
                        scope, leg_rels, ported_cache[scope_name], REPO_ROOT, honor_gf=True
                    )
                )
    return violations


class _PreflightWorkRepo:
    """Reusable temp git repo supporting fast reset-to-base and in-process guard runs."""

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
        self._step_1c_code = _extract_step_1c_code()

    def close(self) -> None:
        self._td.cleanup()

    def run(
        self,
        base_files: dict[str, str],
        head_files: dict[str, str],
        *,
        untracked_files: dict[str, str] | None = None,
        delete_files: tuple[str, ...] = (),
        commit_msg: str = "change",
        mode: str = "both",
        env: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        if base_files == {"README.md": "ok\n"}:
            git_ok(self.root, "reset", "-q", "--hard", self._readme_sha)
            git_ok(self.root, "clean", "-qfd")
            base_sha = self._readme_sha
        else:
            git_ok(self.root, "reset", "-q", "--hard", self._scripts_sha)
            git_ok(self.root, "clean", "-qfd")
            for rel, txt in base_files.items():
                p = self.root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(txt, encoding="utf-8")
            if base_files:
                git_ok(self.root, "add", "-A")
                git_ok(self.root, "commit", "-m", "base")
            base_sha = git_ok(self.root, "rev-parse", "HEAD").stdout.strip()

        for rel, txt in head_files.items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(txt, encoding="utf-8")
        for rel in delete_files:
            p = self.root / rel
            if p.exists():
                p.unlink()
        if head_files or delete_files:
            git_ok(self.root, "add", "-A")
            git_ok(self.root, "commit", "-m", commit_msg)

        for rel, txt in (untracked_files or {}).items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(txt, encoding="utf-8")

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

        if mode == "step_1c":
            out_buf = io.StringIO()
            err_buf = io.StringIO()
            rc = 0
            ns: dict[str, object] = {}
            with (
                contextlib.redirect_stdout(out_buf),
                contextlib.redirect_stderr(err_buf),
                mock.patch.object(
                    sys, "argv", ["preflight.sh:step_1c", base_sha, str(self.root)]
                ),
            ):
                try:
                    exec(self._step_1c_code, ns, ns)  # type: ignore[arg-type]
                except SystemExit as exc:
                    code = exc.code
                    rc = int(code) if isinstance(code, int) else (1 if code else 0)
            return subprocess.CompletedProcess(
                args=["inproc:step_1c", base_sha],
                returncode=rc,
                stdout=out_buf.getvalue(),
                stderr=err_buf.getvalue(),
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


class TestPreflightGuards(unittest.TestCase):
    """Covers P0-1 TCB tokens, `@[expose]` on theorems, and Kissat `Proofs/`/`Spec/` guards."""

    _repo: _PreflightWorkRepo

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        _patch_fast_git_env(cls)
        cls._repo = _PreflightWorkRepo()
        cls.addClassCleanup(cls._repo.close)

    def _run_guards(
        self,
        base_files: dict[str, str],
        head_files: dict[str, str],
        *,
        untracked_files: dict[str, str] | None = None,
        delete_files: tuple[str, ...] = (),
        commit_msg: str = "change",
        mode: str = "both",
    ) -> subprocess.CompletedProcess[str]:
        return self._repo.run(
            base_files,
            head_files,
            untracked_files=untracked_files,
            delete_files=delete_files,
            commit_msg=commit_msg,
            mode=mode,
        )

    def test_tcb_guard_rejects_added_tokens_and_avoids_false_positives(self) -> None:
        bad_snippets = [
            ("axiom", "axiom badAx : False\n"),
            ("sorry", "theorem bad : True := by sorry\n"),
            ("admit", "theorem bad : True := by admit\n"),
            ("unsafe", "unsafe def badUnsafe : Nat := 1\n"),
            ("unsafe_meta", "meta unsafe def badMeta : Nat := 1\n"),
            ("unsafe_eval", "def f : IO Nat := unsafe evalExpr Nat (Lean.mkConst ``Nat) d\n"),
            ("implemented_by", "@[implemented_by fooImpl]\nopaque foo : Nat\n"),
            ("native_decide", "native_decide"),
            ("bv_decide", "theorem bad (x : BitVec 8) : x = x := by bv_decide\n"),
            ("decide_rev_native", "decide +revert +native"),
            ("sorry_ax", "theorem bad : False := sorryAx False false\n"),
            ("runcmd_ax", "run_cmd elabCommand (← `(command| axiom $(mkIdent `x) : False))\n"),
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
            ("unclosed_str", 'def s := "unclosed\n'),
        ]
        res_bad_all = self._run_guards(
            _OK_README,
            {
                f"LeanQbe/T/Bad_{k}.lean": "module\n" + (
                    f"theorem bad : 1 = 1 := by {s}\n" if s.endswith((")", "»", "decide")) else s
                )
                for k, s in bad_snippets
            },
        )
        self.assertNotEqual(res_bad_all.returncode, 0, res_bad_all.stdout + res_bad_all.stderr)
        for label, _ in bad_snippets:
            with self.subTest(label=label):
                self.assertIn(f"FAIL: LeanQbe/T/Bad_{label}.lean:", res_bad_all.stderr)

        # `unsafe` is allowlisted for `examples/wordloop/WordLoopExec.lean` only.
        unsafe_src = "module\nunsafe def u : Nat := 0\n"
        res_allowed = self._run_guards(
            {"README.md": "ok\n"},
            {"examples/wordloop/WordLoopExec.lean": unsafe_src},
            mode="tcb_c0",
        )
        self.assertNotIn("forbidden TCB token `unsafe`", res_allowed.stderr)

        # Reject non-allowlisted `unsafe` in tracked, untracked, `bv_decide_qbe/`, `tier1/`,
        # and `AuditAxioms.lean` edits.
        res_unsafe_bad = self._run_guards(
            {"scripts/AuditAxioms.lean": "module\nunsafe enableInitializersExecution\n"},
            {
                "examples/wordloop/WordLoopCollatz.lean": unsafe_src,
                "bv_decide_qbe/BadUnsafe.lean": unsafe_src,
                "tier1/BadUnsafe.lean": unsafe_src,
                "scripts/AuditAxioms.lean": (
                    "module\nunsafe enableInitializersExecution\nunsafe def bad : Nat := 1\n"
                ),
            },
            untracked_files={"LeanQbeTest/T/NewUnsafe.lean": "module\nunsafe def u : Nat := 0\n"},
            mode="tcb_c0",
        )
        self.assertNotEqual(res_unsafe_bad.returncode, 0)
        self.assertIn("forbidden TCB token `unsafe`", res_unsafe_bad.stderr)
        for bad_path in (
            "examples/wordloop/WordLoopCollatz.lean",
            "bv_decide_qbe/BadUnsafe.lean",
            "tier1/BadUnsafe.lean",
            "scripts/AuditAxioms.lean",
            "LeanQbeTest/T/NewUnsafe.lean",
        ):
            with self.subTest(bad_path=bad_path):
                self.assertIn(f"{bad_path}:", res_unsafe_bad.stderr)

        # Existing untouched `unsafe` in a modified file (plus mid-block-comment edit,
        # string literals, identifiers, `archive/`) must NOT fail.
        base_existing = (
            "module\n"
            "/- multi-line block comment\n"
            "line 1\n"
            "-/\n"
            "unsafe def existingElab : Nat := 1\n"
            "def ok : Nat := 2\n"
        )
        head_existing = (
            "module\n"
            "/- multi-line block comment\n"
            "edited comment line mentioning unsafe sorry admit axiom bv_decide native_decide\n"
            "-/\n"
            "unsafe def existingElab : Nat := 1\n"
            "def ok : Nat := 3\n"
        )
        res_ok = self._run_guards(
            {
                "LeanQbe/T/SomeElab.lean": base_existing,
                "scripts/AuditAxioms.lean": (
                    "module\n"
                    "def helper : Nat := 1\n"
                    "unsafe enableInitializersExecution\n"
                ),
            },
            {
                "LeanQbe/T/SomeElab.lean": head_existing,
                "scripts/AuditAxioms.lean": (
                    "module\n"
                    "def helper : Nat := 2\n"
                    "unsafe enableInitializersExecution\n"
                ),
                "LeanQbe/T/CleanNames.lean": (
                    "module\n"
                    'def msg : String := s!"unsafe sorry admit axiom bv_decide native_decide"\n'
                    "def unsafeMod : Nat := 1\n"
                    "theorem unsafe_selfRec : True := trivial\n"
                    "theorem bv_decide_eq_ext : True := trivial\n"
                    "def isUnsafe : Bool := false\n"
                ),
                "LeanQbe/T/CleanUni.lean": (
                    "module\nimport Fooα\nprivate @[simp] def f : Nat := 1\n"
                    'def x := (s! "{\'\"\'}") ++ "ok"\n'
                    'def y := panic! "{" ++ "ok"\n'
                    'def z := println! "{\'\"\'}" ++ "ok"\n'
                    "def w (config : Nat) : Bool := decide (config = 0)\n"
                ),
                "examples/regex_c0/RegexDemo.lean": (
                    "module\ndef chk := do\n  let native := 1\n  pure native\n"
                ),
                "archive/Old.lean": "unsafe def skip2 : Nat := 1\n",
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_expose_on_theorem_variants_rejected(self) -> None:
        bad_cases = [
            ("plain", "module\n@[expose] theorem bad1 : True := trivial\n"),
            ("private", "module\n@[expose] private theorem bad2 : True := trivial\n"),
            ("public", "module\n@[expose] public theorem bad3 : True := trivial\n"),
            ("public_first", "module\npublic @[expose] theorem bad4 : True := trivial\n"),
            ("multiline", "module\n@[expose]\npublic theorem bad5 : True := trivial\n"),
        ]
        res_bad_exp = self._run_guards(
            {"README.md": "ok\n"},
            {f"LeanQbe/T/BadExpose_{label}.lean": src for label, src in bad_cases},
            mode="hygiene",
        )
        self.assertNotEqual(res_bad_exp.returncode, 0, res_bad_exp.stdout + res_bad_exp.stderr)
        for label, _ in bad_cases:
            with self.subTest(label=label):
                self.assertIn(f"LeanQbe/T/BadExpose_{label}.lean:", res_bad_exp.stderr)
                self.assertIn("@[expose] on theorem/lemma", res_bad_exp.stderr)

        res_ok = self._run_guards(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/OkExpose.lean": (
                    "module\n"
                    "@[expose] def okVal : Nat := 1\n"
                    "public theorem ok_thm : okVal = 1 := rfl\n"
                )
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_proofs_public_section_guard(self) -> None:
        kp = "LeanQbe/T/Examples/Kissat"
        bad_pub_sec = {
            f"{kp}/Proofs/Tiers/kissat_tiers_init.lean": "module\npublic section\ntheorem ok : True := trivial\nend\n",
            f"{kp}/Proofs/Arena/Basic.lean": "module\n@[expose] public section\ndef h : Nat := 1\nend\n",
            f"{kp}/Proofs/Tiers.lean": "module\npublic section\ntheorem cert : True := trivial\nend\n",
        }
        dimacs_digit = f"{kp}/Proofs/Dimacs/kissat_is_digit.lean"
        if dimacs_digit not in c0_layout.KISSAT_GF_PUBLIC_SECTION:
            bad_pub_sec[dimacs_digit] = "module\npublic section\ntheorem ok_dimacs : True := trivial\nend\n"
        res_pub_bad = self._run_guards(_OK_README, bad_pub_sec, mode="tcb_c0")
        self.assertNotEqual(res_pub_bad.returncode, 0, res_pub_bad.stdout + res_pub_bad.stderr)
        self.assertIn("module-wide `public section` forbidden", res_pub_bad.stderr)
        for path in bad_pub_sec:
            with self.subTest(path=path):
                self.assertIn(f"{path}:", res_pub_bad.stderr)

        # Clean Proofs/ leaves using `public theorem` + `private def`, comment mention,
        # Spec/ files, and legacy Proof/ files must pass.
        ok_files = {
            f"{kp}/Proofs/Tiers/kissat_tiers_init.lean": (
                "module\n-- Do not use `public section` here.\n"
                "private def helper : Nat := 1\npublic theorem kissat_tiers_init_wp : helper = 1 := rfl\n"
            ),
            dimacs_digit: "module\npublic theorem ok_dimacs : True := trivial\n",
            f"{kp}/Spec/Tiers/kissat_tiers_init.lean": "module\npublic section\n@[expose] def tiersInitSpec : Nat := 1\nend\n",
            f"{kp}/Proof/Arena/Wp0.lean": "module\npublic section\ntheorem legacy_ok : True := trivial\nend\n",
        }
        if c0_layout.KISSAT_GF_PUBLIC_SECTION:
            gf_path = sorted(c0_layout.KISSAT_GF_PUBLIC_SECTION)[0]
            ok_files[gf_path] = "module\npublic section\ntheorem ok_gf : True := trivial\nend\n"
        res_ok = self._run_guards(_OK_README, ok_files)
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

        if not c0_layout.KISSAT_GF_PUBLIC_SECTION:
            syn_scope = dataclasses.replace(c0_layout.KISSAT, gf_public_section=frozenset({dimacs_digit}))
            pub_sec_src = "module\npublic section\ntheorem ok_dimacs : True := trivial\nend\n"
            with tempfile.TemporaryDirectory() as td, mock.patch.object(c0_layout, "SCOPES", (syn_scope,)):
                gf_errs = c0_layout.check_changed_file(
                    dimacs_digit, pub_sec_src, strip_lean_code(pub_sec_src).splitlines(), {2}, Path(td)
                )
                self.assertEqual(gf_errs, [])

    def test_kissat_spec_base_no_spec_contracts(self) -> None:
        kp = "LeanQbe/T/Examples/Kissat/Spec"
        bad_specs = [
            ("expose_def", "fooSpec", "module\n@[expose] def fooSpec : Spec [i64] [] := fun _ _ _ _ => True\n"),
            ("public_def", "barSpec", "module\npublic def barSpec : Spec [] [] := fun _ _ _ _ => True\n"),
            ("plain_def", "bazSpec", "module\ndef bazSpec (x : Nat) : Spec [i64] [] := fun _ _ _ _ => True\n"),
            ("multiline_def", "wrapSpec", "module\n@[expose] def wrapSpec\n    (x : Nat) : Spec [i64] [] :=\n  fun _ _ _ _ => True\n"),
        ]
        combined_base = "module\n" + "".join(src.removeprefix("module\n") for _, _, src in bad_specs)
        res_base_bad = self._run_guards(_OK_README, {f"{kp}/Tiers/Base.lean": combined_base}, mode="tcb_c0")
        self.assertNotEqual(res_base_bad.returncode, 0, res_base_bad.stdout + res_base_bad.stderr)
        self.assertIn("not Base.lean", res_base_bad.stderr)
        for label, sym, src in bad_specs:
            with self.subTest(label=label):
                self.assertIn(sym, res_base_bad.stderr)
                errs = c0_layout.check_changed_file(
                    f"{kp}/Tiers/Base.lean", src, strip_lean_code(src).splitlines(),
                    set(range(1, len(src.splitlines()) + 1)), REPO_ROOT,
                )
                self.assertTrue(any("not Base.lean" in e for e in errs), errs)

        # Adding a `: Spec` (including former `wmGetSpec`) in Config/Base.lean must fail.
        cfg_base = f"{kp}/Config/Base.lean"
        res_cfg_new = self._run_guards(
            {cfg_base: "module\n"},
            {cfg_base: "module\n@[expose] def wmGetSpec : Spec [i64, i64] [i64] := id\n@[expose] def newUnexpectedSpec : Spec [] [] := id\n"},
            mode="tcb_c0",
        )
        self.assertNotEqual(res_cfg_new.returncode, 0)
        self.assertIn("newUnexpectedSpec", res_cfg_new.stderr)
        self.assertIn("wmGetSpec", res_cfg_new.stderr)

        # Valid Base.lean helpers (including `(s : Spec ...)` param) and per-fn Spec files must pass.
        res_ok = self._run_guards(
            _OK_README,
            {
                f"{kp}/Tiers/Base.lean": (
                    "module\npublic section\n@[expose] def tiersOk (n : Nat) : Prop := n > 0\n"
                    "@[expose] def specPred (s : Spec [i64] []) : Prop := True\n"
                    "@[expose] def specRec : SpecRec := default\nend\n"
                ),
                cfg_base: "module\npublic section\n@[expose] def cfgOk (n : Nat) : Prop := n > 0\nend\n",
                f"{kp}/Tiers/kissat_tiers_init.lean": "module\n@[expose] def tiersInitSpec : Spec [i64] [] := id\n",
                f"{kp}/Tiers/kissat_get_watermark.lean": "module\n@[expose] def wmGetSpec : Spec [i64, i64] [i64] := id\n",
                f"{kp}/Tiers/kissat_set_watermark.lean": "module\n@[expose] def wmSetSpec : Spec [i64, i64, i64] [] := id\n",
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_spec_hub_no_spec_contracts(self) -> None:
        kp = "LeanQbe/T/Examples/Kissat/Spec"
        res_hub_bad = self._run_guards(
            _OK_README,
            {f"{kp}/Tiers.lean": "module\n@[expose] def tiersInitSpec : Spec [i64] [] := id\nabbrev tiersAbbrevSpec : Spec [] [] := id\n"},
            mode="tcb_c0",
        )
        self.assertNotEqual(res_hub_bad.returncode, 0, res_hub_bad.stdout + res_hub_bad.stderr)
        self.assertIn("Spec/<Subsys>.lean hub", res_hub_bad.stderr)
        self.assertIn("tiersInitSpec", res_hub_bad.stderr)
        self.assertIn("tiersAbbrevSpec", res_hub_bad.stderr)

        res_ok = self._run_guards(
            _OK_README,
            {
                f"{kp}/Tiers.lean": "module\n@[expose] def specs : List SpecEntry := []\ndef helper (s : Spec [i64] []) : Prop := True\n",
                f"{kp}/UnsatPkg.lean": "module\n@[expose] def solveBytesSpec : Spec [i64, i64] [.bool] := id\n",
                f"{kp}/HdrRecord.lean": "module\ndef h : Nat := 1\n",
                f"{kp}/HdrFrame.lean": "module\ndef f : Nat := 1\n",
                f"{kp}/Ref.lean": "module\ndef r : Nat := 1\n",
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_spec_no_grab_bag_filenames(self) -> None:
        kp = "LeanQbe/T/Examples/Kissat/Spec"
        bad_fnames = ("Spec.lean", "Specs.lean", "Contracts.lean", "Contracts0.lean", "Contracts12.lean", "All.lean")
        res_gb = self._run_guards(_OK_README, {f"{kp}/Tiers/{f}": "" for f in bad_fnames}, mode="tcb_c0")
        self.assertNotEqual(res_gb.returncode, 0, res_gb.stdout + res_gb.stderr)
        self.assertIn("grab-bag Spec filename", res_gb.stderr)
        for fname in bad_fnames:
            with self.subTest(fname=fname):
                self.assertIn(f"/{fname}:", res_gb.stderr)

        # Shared combinator library Spec/Lib/Contracts.lean is explicitly exempted.
        res_ok = self._run_guards(
            _OK_README,
            {
                f"{kp}/Lib/Contracts.lean": (
                    "module\n@[expose] def PureContract.toSpec : Spec [] [] := id\n"
                    "@[expose] def PureContract.det : Spec [] [] := id\n"
                    "@[expose] def StateContract.toSpec : Spec [] [] := id\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_spec_per_fn_naming_and_cardinality(self) -> None:
        k_pfx = "LeanQbe/T/Examples/Kissat/Spec/"
        bad_cases = [
            ("wp_filename", f"{k_pfx}Kitten/WpInit.lean", "module\n@[expose] def kittenInitSpec : Spec [i64] [] := id\n", "lowercase snake_case C fn name"),
            ("helper_filename_with_spec", f"{k_pfx}Kitten/Layout.lean", "module\n@[expose] def straySpec : Spec [] [] := id\n", "lowercase snake_case C fn name"),
            ("private_filename_with_spec", f"{k_pfx}Tiers/Private.lean", "module\n@[expose] def privSpec : Spec [] [] := id\n", "lowercase snake_case C fn name"),
            ("nested_subdir_with_spec", f"{k_pfx}Tiers/Sub/kissat_tiers_init.lean", "module\n@[expose] def tiersInitSpec : Spec [] [] := id\n", "lowercase snake_case C fn name"),
            ("two_unrelated_specs", f"{k_pfx}Tiers/kissat_tiers_init.lean", "module\n@[expose] def tiersInitSpec : Spec [i64] [] := id\n@[expose] def tiersUpdateSpec : Spec [i64] [] := id\n", "at most 1 `: Spec` contract"),
            ("three_specs_even_if_related", f"{k_pfx}Tiers/kissat_get_watermark.lean", "module\n@[expose] def tiersInitImplSpec : Spec [i64] [] := id\n@[expose] def tiersInitAuxSpec : Spec [i64] [] := id\n@[expose] def tiersInitSpec : Spec [i64] [] := tiersInitImplSpec\n", "at most 1 `: Spec` contract"),
        ]
        res_bad_all = self._run_guards(_OK_README, {path: body for _, path, body, _ in bad_cases}, mode="tcb_c0")
        self.assertNotEqual(res_bad_all.returncode, 0, res_bad_all.stdout + res_bad_all.stderr)
        for label, path, _, expected_msg in bad_cases:
            with self.subTest(label=label):
                self.assertIn(f"{path}:", res_bad_all.stderr)
                self.assertIn(expected_msg, res_bad_all.stderr)

        res_ok = self._run_guards(
            _OK_README,
            {
                f"{k_pfx}Kitten/Layout.lean": "module\n@[expose] def k6Words : Nat := 32\n",
                f"{k_pfx}Kitten/State.lean": "module\nstructure K6State where\n  nv : Nat\n",
                f"{k_pfx}Kitten/Mem.lean": "module\n@[expose] def k6Mem : Prop := True\n",
                f"{k_pfx}Ref/Sweep.lean": "module\n@[expose] def refOnlySpec : Spec [] [] := id\n",
                f"{k_pfx}Float64/f64u_add.lean": "module\n@[expose] def f64uAddSpec : Spec [i64, i64] [i64] := id\n",
                f"{k_pfx}Decide/kissat_next_random_decision.lean": "module\n@[expose] def nextRandomDecisionLevelSpec : Spec [i64, i64] [i64] := id\n@[expose] def nextRandomDecisionSpec : Spec [i64] [i64] := id\n",
                f"{k_pfx}Tiers/kissat_tiers_init.lean": "module\n@[expose] def tiersHelperSpec : Spec [i64] [] := id\n@[expose] def kissatTiersInitSpec : Spec [i64] [] := tiersHelperSpec\n",
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_proofs_no_wp_grab_bags_and_no_legacy_proof_imports(self) -> None:
        wp_paths = (
            "LeanQbe/T/Examples/Kissat/Proofs/Tiers/Wp0.lean",
            "LeanQbe/T/Examples/Kissat/Proofs/Kitten/WpAddClause.lean",
            "LeanQbe/T/Examples/Kissat/Proofs/Sub/Nested/WpFinish.lean",
        )
        base_with_legacy = {
            "LeanQbe/T/Examples/Kissat/Proof/Arena/Wp0.lean": "module\ndef legacy : Nat := 1\n",
            "LeanQbe/T/Examples/Kissat/Proofs/Tiers/Basic.lean": "module\ndef h : Nat := 1\n",
        }
        legacy_imp_cases = (
            ("spec_imports_legacy_proof", "LeanQbe/T/Examples/Kissat/Spec/Tiers/kissat_tiers_init.lean"),
            ("proofs_imports_legacy_proof", "LeanQbe/T/Examples/Kissat/Proofs/Tiers/kissat_tiers_init.lean"),
        )
        bad_files = {wp_path: "" for wp_path in wp_paths}
        for _, bad_path in legacy_imp_cases:
            bad_files[bad_path] = (
                "module\n"
                "import LeanQbe.T.Examples.Kissat.Proof.Arena.Wp0\n"
                "def ok : Nat := 1\n"
            )
        res_bad = self._run_guards(base_with_legacy, bad_files, mode="tcb_c0")
        self.assertNotEqual(res_bad.returncode, 0, res_bad.stdout + res_bad.stderr)
        self.assertIn("legacy `Wp*.lean` grab-bag filename forbidden", res_bad.stderr)
        self.assertIn("forbidden legacy `Kissat.Proof.*` import", res_bad.stderr)
        for wp_path in wp_paths:
            with self.subTest(wp_path=wp_path):
                self.assertIn(f"{wp_path}:", res_bad.stderr)
        for label, bad_path in legacy_imp_cases:
            with self.subTest(label=label):
                self.assertIn(f"{bad_path}:", res_bad.stderr)

        res_ok = self._run_guards(
            base_with_legacy,
            {
                "LeanQbe/T/Examples/Kissat/Proofs/Tiers/Basic1.lean": "module\ndef h1 : Nat := 1\n",
                "LeanQbe/T/Examples/Kissat/Proofs/Tiers/kissat_tiers_init.lean": (
                    "module\n"
                    "import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic\n"
                    "public theorem kissat_tiers_init_wp : True := trivial\n"
                ),
                "LeanQbe/T/Examples/Kissat/Proof/Kitten/WpAddClause.lean": (
                    "module\ndef legacy_ok : Nat := 1\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_arisca_spec_cardinality_and_ar_build_r_universe(self) -> None:
        # (a) Arisca Spec/Parse/ar_pnum.lean with 2 unrelated specs AND unknown C fn stem in
        # Spec/Poly when Src/Poly.lean exists -> both FAIL.
        res_bad = self._run_guards(
            {
                "LeanQbe/T/Examples/Arisca/Src/Poly.lean": (
                    'module\narisca_c0! poly "\nvoid ar_build_R(u64 x) { }\n"\n'
                ),
            },
            {
                "LeanQbe/T/Examples/Arisca/Spec/Parse/ar_pnum.lean": (
                    "module\n"
                    "@[expose] def arPnumSpec : Spec [i64] [i64] := id\n"
                    "@[expose] def arPchSpec : Spec [i64] [i64] := id\n"
                ),
                "LeanQbe/T/Examples/Arisca/Spec/Poly/ar_not_a_fn.lean": (
                    "module\n@[expose] def arNotAFnSpec : Spec [i64] [] := id\n"
                ),
            },
            mode="tcb_c0",
        )
        self.assertNotEqual(res_bad.returncode, 0, res_bad.stdout + res_bad.stderr)
        self.assertIn("at most 1 `: Spec` contract", res_bad.stderr)
        self.assertIn("is not a C function", res_bad.stderr)

        # Uppercase C-fn stem `ar_build_R` must PASS when present in Arisca/Src/Poly.lean.
        res_ok = self._run_guards(
            {
                "LeanQbe/T/Examples/Arisca/Src/Poly.lean": (
                    'module\narisca_c0! poly "\nvoid ar_build_R(u64 x) { }\n"\n'
                ),
            },
            {
                "LeanQbe/T/Examples/Arisca/Spec/Poly/ar_build_R.lean": (
                    "module\n@[expose] def arBuildRSpec : Spec [i64] [] := id\n"
                ),
                "LeanQbe/T/Examples/Arisca/Proofs/Poly/ar_build_R.lean": (
                    "module\npublic theorem ar_build_R_wp : True := trivial\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_bitblast_proofs_no_wp_grab_bag(self) -> None:
        # (b) Bitblast/Proofs/OpsCore/Wp0.lean -> FAIL.
        res = self._run_guards(
            {"README.md": "ok\n"},
            {"LeanQbe/T/Examples/Bitblast/Proofs/OpsCore/Wp0.lean": "module\ndef x : Nat := 1\n"},
            mode="tcb_c0",
        )
        self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("legacy `Wp*.lean` grab-bag filename forbidden in Bitblast/Proofs/", res.stderr)

    def test_lcnf_and_cross_scope_legacy_proof_imports_rejected(self) -> None:
        # (c) LeanLCNF/Runtime/Proofs/Strings/lcnf_string_push.lean importing LcnfC0ContainersProof2 -> FAIL.
        res_lcnf = self._run_guards(
            {"LeanQbe/T/LeanLCNF/LcnfC0ContainersProof2.lean": "module\ndef x : Nat := 1\n"},
            {
                "LeanQbe/T/LeanLCNF/Runtime/Proofs/Strings/lcnf_string_push.lean": (
                    "module\n"
                    "import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof2\n"
                    "public theorem lcnf_string_push_wp : True := trivial\n"
                ),
            },
            mode="tcb_c0",
        )
        self.assertNotEqual(res_lcnf.returncode, 0, res_lcnf.stdout + res_lcnf.stderr)
        self.assertIn("forbidden legacy `LeanLCNF.LcnfC0*Proof/Spec` import", res_lcnf.stderr)

        # Cross-scope legacy import (Arisca/Spec importing Bitblast.Proof.*) -> FAIL.
        res_cross = self._run_guards(
            {"LeanQbe/T/Examples/Bitblast/Proof/Aig.lean": "module\ndef x : Nat := 1\n"},
            {
                "LeanQbe/T/Examples/Arisca/Spec/Parse/ar_pnum.lean": (
                    "module\n"
                    "import LeanQbe.T.Examples.Bitblast.Proof.Aig\n"
                    "@[expose] def arPnumSpec : Spec [i64] [i64] := id\n"
                ),
            },
            mode="tcb_c0",
        )
        self.assertNotEqual(res_cross.returncode, 0, res_cross.stdout + res_cross.stderr)
        self.assertIn("forbidden legacy `Bitblast.Proof.*` import", res_cross.stderr)

    def test_r7_framecalc_check_required_and_gf_touch_fails(self) -> None:
        ar = "LeanQbe/T/Examples/Arisca"
        fc_path = f"{ar}/Proofs/Parse/ar_pnum.lean"
        res_fc_bad = self._run_guards(
            _OK_README,
            {
                fc_path: "module\nset_option framecalc.check false\npublic theorem ar_pnum_wp : True := by\n  fsteps\n",
                f"{ar}/Proofs/Parse/ar_pch.lean": "module\npublic theorem ar_pch_wp : True := by\n  framecalc\n",
            },
            mode="tcb_c0",
        )
        self.assertNotEqual(res_fc_bad.returncode, 0, res_fc_bad.stdout + res_fc_bad.stderr)
        self.assertIn("framecalc.check false", res_fc_bad.stderr)
        self.assertIn("missing `set_option framecalc.check true`", res_fc_bad.stderr)
        res_true = self._run_guards(
            _OK_README,
            {fc_path: "module\nset_option framecalc.check true\npublic theorem ar_pnum_wp : True := by\n  fsteps\n"},
        )
        self.assertEqual(res_true.returncode, 0, res_true.stdout + res_true.stderr)
        if c0_layout.KISSAT_GF_FC_CHECK_OFF:
            gf_path = sorted(c0_layout.KISSAT_GF_FC_CHECK_OFF)[0]
            gf_thm = f"{Path(gf_path).stem}_wp"
            gf_false = f"module\nset_option framecalc.check false\npublic theorem {gf_thm} : True := by\n  fsteps\n"
            res_gf_bad = self._run_guards({gf_path: gf_false}, {gf_path: gf_false.replace("fsteps", "fsteps -- touched")}, mode="tcb_c0")
            self.assertNotEqual(res_gf_bad.returncode, 0, res_gf_bad.stdout + res_gf_bad.stderr)
            self.assertIn("grandfathered file modified", res_gf_bad.stderr)
            res_gf_fixed = self._run_guards({gf_path: gf_false}, {gf_path: gf_false.replace("check false", "check true")})
            self.assertEqual(res_gf_fixed.returncode, 0, res_gf_fixed.stdout + res_gf_fixed.stderr)
        else:
            syn_gf = "LeanQbe/T/Examples/Kissat/Proofs/Arena/kissat_arena_next.lean"
            syn_scope = dataclasses.replace(c0_layout.KISSAT, gf_fc_check_off=frozenset({syn_gf}))
            bad_src = "module\nset_option framecalc.check false\npublic theorem kissat_arena_next_wp : True := by\n  fsteps\n"
            good_src = bad_src.replace("check false", "check true")
            with tempfile.TemporaryDirectory() as td, mock.patch.object(c0_layout, "SCOPES", (syn_scope,)):
                bad_errs = c0_layout.check_changed_file(syn_gf, bad_src, strip_lean_code(bad_src).splitlines(), {4}, Path(td), fail_on_gf_r7=True)
                self.assertTrue(any("grandfathered file modified" in e for e in bad_errs), bad_errs)
                self.assertEqual(c0_layout.check_changed_file(syn_gf, good_src, strip_lean_code(good_src).splitlines(), {2}, Path(td), fail_on_gf_r7=True), [])

    def test_r10_legacy_ratchet_and_new_legacy_wp_ban(self) -> None:
        legacy_path = "LeanQbe/T/Examples/Arisca/Proof/SynthLegacy.lean"
        baseline_entry = "scripts/c0_legacy_baseline.d/" + c0_layout.sanitize_baseline_path(legacy_path)
        base_loc = 120
        base_lines = ["module"] + [f"-- line {i}" for i in range(base_loc - 1)]
        base_txt, synth_bl = "\n".join(base_lines) + "\n", f"{base_loc}\n"
        res_bad_all = self._run_guards(
            {legacy_path: base_txt, baseline_entry: synth_bl, "LeanQbe/T/Examples/Bitblast/Src/Aig.lean": 'module\nbitblast_c0! aig "\nu32 bv_aig_not(u32 x) { return x ^ 1u; }\n"\n'},
            {
                legacy_path: "\n".join(base_lines + ["-- extra"]) + "\n",
                "LeanQbe/T/Examples/Cec/Proof/Foo.lean": "module\npublic theorem cec_x_wp : True := trivial\n",
                "LeanQbe/T/Examples/Bitblast/Proof/NewFoo.lean": "module\npublic theorem bv_aig_not_wp : True := trivial\n",
            },
            mode="tcb_c0",
        )
        self.assertNotEqual(res_bad_all.returncode, 0, res_bad_all.stdout + res_bad_all.stderr)
        self.assertIn(f"legacy file grew from {base_loc} to {base_loc + 1} LOC", res_bad_all.stderr)
        self.assertIn("forbidden from defining public C-fn WP theorem `cec_x_wp`", res_bad_all.stderr)
        self.assertIn("forbidden from defining public C-fn WP theorem `bv_aig_not_wp`", res_bad_all.stderr)
        res_ok = self._run_guards(
            {legacy_path: base_txt, baseline_entry: synth_bl},
            {legacy_path: "\n".join(base_lines[:-10]) + "\n", "LeanQbe/T/Examples/Kissat/Proof/Reduce/ShimTest.lean": "module\npublic theorem kissat_reduce_legacy_le : True := trivial\n"},
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)
        bumped_txt = f"{base_loc + 1}\n"
        res_no_trailer = self._run_guards(
            {legacy_path: base_txt, baseline_entry: synth_bl},
            {legacy_path: "\n".join(base_lines + ["-- extra"]) + "\n", baseline_entry: bumped_txt},
            mode="tcb_c0",
        )
        self.assertNotEqual(res_no_trailer.returncode, 0)
        self.assertIn("C0-Legacy-Growth:", res_no_trailer.stderr)
        res_with_trailer = self._run_guards(
            {legacy_path: base_txt, baseline_entry: synth_bl},
            {legacy_path: "\n".join(base_lines + ["-- extra"]) + "\n", baseline_entry: bumped_txt},
            commit_msg="chore: temporary growth\n\nC0-Legacy-Growth: test approved growth\n",
        )
        self.assertEqual(res_with_trailer.returncode, 0, res_with_trailer.stdout + res_with_trailer.stderr)

    def test_r8_one_home_and_r9_one_way_hubs(self) -> None:
        ar = "LeanQbe/T/Examples/Arisca"
        src_parse = 'module\narisca_c0! parse "\nu32 ar_pnum(u64 x) { return 0; }\nu32 ar_pch(u64 x) { return 0; }\n"\n'
        res_bad = self._run_guards(
            {f"{ar}/Spec/Parse.lean": "module\ndef h : Nat := 1\n", f"{ar}/Src/Parse.lean": src_parse},
            {
                f"{ar}/Proofs/Poly/ar_mcmp.lean": f"module\nimport LeanQbe.T.Examples.Arisca.Spec.Parse\npublic theorem ar_mcmp_wp : True := trivial\n",
                f"{ar}/Proofs/Parse/Helpers.lean": "module\npublic theorem ar_pnum_wp : True := trivial\n",
            },
            mode="tcb_c0",
        )
        self.assertNotEqual(res_bad.returncode, 0, res_bad.stdout + res_bad.stderr)
        self.assertIn("one-way hub violation", res_bad.stderr)
        self.assertIn("may live only in", res_bad.stderr)
        res_ok = self._run_guards(
            {
                f"{ar}/Src/Parse.lean": src_parse,
                f"{ar}/Spec/Ctx.lean": "module\ndef ctx : Nat := 1\n",
                f"{ar}/Spec/Parse/ar_pnum.lean": "module\n@[expose] def arPnumSpec : Spec [i64] [i64] := id\n",
            },
            {
                f"{ar}/Proofs/Poly/ar_mcmp.lean": "module\nimport LeanQbe.T.Examples.Arisca.Spec.Ctx\nimport LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pnum\npublic theorem ar_mcmp_wp : True := trivial\n",
                f"{ar}/Proofs/Parse/ar_pnum.lean": "module\n-- c0-scc: ar_pnum ar_pch\npublic theorem ar_pnum_wp : True := trivial\npublic theorem ar_pch_wp : True := trivial\n",
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_r11_ported_function_lock(self) -> None:
        parse_base = "LeanQbe/T/Examples/Arisca/Proof/ParseBase.lean"
        full_wp = "module\npublic theorem ar_pnum_wp : True := by\n  have h1 : True := trivial\n  have h2 : True := trivial\n  have h3 : True := trivial\n  exact h3\n"
        pnum_p = "LeanQbe/T/Examples/Arisca/Proofs/Parse/ar_pnum.lean"
        pnum_src = "module\npublic theorem ar_pnum_wp : True := trivial\n"
        res_bad = self._run_guards({parse_base: full_wp}, {pnum_p: pnum_src}, mode="tcb_c0")
        self.assertNotEqual(res_bad.returncode, 0, res_bad.stdout + res_bad.stderr)
        self.assertIn("R11 ported-function lock", res_bad.stderr)
        res_ok = self._run_guards({parse_base: full_wp}, {parse_base: "module\npublic theorem ar_pnum_wp : True :=\n  trivial\n", pnum_p: pnum_src})
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_large_file_git_history_guard(self) -> None:
        res_big_data = self._run_guards(_OK_README, {"docs/big.xml": "x" * (105 * 1024)}, mode="preflight")
        self.assertNotEqual(res_big_data.returncode, 0, res_big_data.stdout + res_big_data.stderr)
        self.assertIn("large non-.lean file", res_big_data.stderr)
        big_lean_line = "-- " + ("a" * 77) + "\n"
        res_big_lean = self._run_guards(_OK_README, {"LeanQbe/T/BigBlob.lean": "module\n" + (big_lean_line * 3330)}, mode="step_1c")
        self.assertNotEqual(res_big_lean.returncode, 0, res_big_lean.stdout + res_big_lean.stderr)
        self.assertIn("large .lean file", res_big_lean.stderr)
        res_small_shrink_ok = self._run_guards(
            {"third_party/old_big.txt": "x" * (150 * 1024)},
            {"docs/ok.txt": "x" * (50 * 1024), "LeanQbe/T/OkSize.lean": "module\n" + (big_lean_line * 1500), "third_party/old_big.txt": "x" * (110 * 1024)},
            mode="step_1c",
        )
        self.assertEqual(res_small_shrink_ok.returncode, 0, res_small_shrink_ok.stdout + res_small_shrink_ok.stderr)
        res_grow_existing_bad = self._run_guards({"third_party/old_big.txt": "x" * (150 * 1024)}, {"third_party/old_big.txt": "x" * (160 * 1024)}, mode="step_1c")
        self.assertNotEqual(res_grow_existing_bad.returncode, 0)
        self.assertIn("large non-.lean file", res_grow_existing_bad.stderr)
        res_delete_ok = self._run_guards({"third_party/old_big.txt": "x" * (150 * 1024)}, {}, delete_files=("third_party/old_big.txt",), mode="step_1c")
        self.assertEqual(res_delete_ok.returncode, 0, res_delete_ok.stdout + res_delete_ok.stderr)

    def test_baseline_cli_shrink_only_prune_and_allow_growth(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            poly1 = root / "LeanQbe/T/Examples/Arisca/Proof/Poly1.lean"
            poly1.parent.mkdir(parents=True, exist_ok=True)
            poly1.write_text("module\ndef x : Nat := 1\n", encoding="utf-8")
            self.assertEqual(c0_layout.main(["baseline", "--root", str(root), "--write"]), 0)
            bpath = root / c0_layout.BASELINE_REL_PATH
            self.assertEqual(c0_layout.load_legacy_baseline(bpath), {"LeanQbe/T/Examples/Arisca/Proof/Poly1.lean": 2})
            poly1.write_text("module\ndef x : Nat := 1\ndef y : Nat := 2\n", encoding="utf-8")
            self.assertNotEqual(c0_layout.main(["baseline", "--root", str(root), "--write"]), 0)
            self.assertEqual(c0_layout.main(["baseline", "--root", str(root), "--write", "--allow-growth", "test reason"]), 0)
            self.assertEqual(c0_layout.load_legacy_baseline(bpath)["LeanQbe/T/Examples/Arisca/Proof/Poly1.lean"], 3)
            poly1.unlink()
            self.assertEqual(c0_layout.main(["baseline", "--root", str(root), "--prune"]), 0)
            self.assertEqual(c0_layout.load_legacy_baseline(bpath), {})

    def test_grandfather_sets_self_pruning_and_repo_audit_clean(self) -> None:
        # Self-pruning: every gf_* entry in SCOPES must still exist AND still violate its rule.
        cfn_cache: dict[tuple[str, str], frozenset[str] | None] = {}
        with _c0_memoized_scope_maps():
            for scope in c0_layout.SCOPES:
                for rel in sorted(scope.gf_public_section):
                    p = REPO_ROOT / rel
                    self.assertTrue(p.is_file(), f"Missing gf_public_section file: {rel}")
                    cleaned = strip_lean_code(p.read_text(encoding="utf-8"))
                    self.assertTrue(
                        any(c0_layout.PUBLIC_SECTION_RE.match(ln.strip()) for ln in cleaned.splitlines()),
                        f"Fixed gf_public_section entry should be pruned: {rel}",
                    )

                for rel, defs in sorted(scope.gf_spec_base_defs.items()):
                    p = REPO_ROOT / rel
                    self.assertTrue(p.is_file(), f"Missing gf_spec_base_defs file: {rel}")
                    raw = p.read_text(encoding="utf-8")
                    raw_lines = raw.splitlines()
                    cleaned_lines = strip_lean_code(raw).splitlines()
                    while len(cleaned_lines) < len(raw_lines):
                        cleaned_lines.append("")
                    found_names = {sd.name for sd in c0_layout.extract_spec_defs(raw_lines, cleaned_lines)}
                    for d in defs:
                        self.assertIn(d, found_names, f"Fixed gf_spec_base_defs `{d}` in {rel} should be pruned")

                for rel in sorted(scope.gf_fc_check_off):
                    p = REPO_ROOT / rel
                    self.assertTrue(p.is_file(), f"Missing gf_fc_check_off file: {rel}")
                    cleaned = strip_lean_code(p.read_text(encoding="utf-8"))
                    self.assertRegex(cleaned, c0_layout.FC_TACTIC_RE, f"No FC tactics left in {rel}")
                    has_true = bool(c0_layout.FC_CHECK_TRUE_RE.search(cleaned))
                    has_false = bool(c0_layout.FC_CHECK_FALSE_RE.search(cleaned))
                    self.assertFalse(
                        has_true and not has_false,
                        f"Fixed gf_fc_check_off entry should be pruned: {rel}",
                    )

                for rel in sorted(scope.gf_spec_fn_universe):
                    p = REPO_ROOT / rel
                    self.assertTrue(p.is_file(), f"Missing gf_spec_fn_universe file: {rel}")
                    subsys = p.relative_to(REPO_ROOT / scope.root / "Spec").parts[0]
                    cfns = c0_layout.extract_subsys_cfns(scope, subsys, REPO_ROOT, cfn_cache)
                    self.assertIsNotNone(cfns)
                    self.assertNotIn(p.stem, cfns or (), f"Fixed gf_spec_fn_universe should be pruned: {rel}")

                for rel in sorted(scope.gf_proofs_fn_home):
                    p = REPO_ROOT / rel
                    self.assertTrue(p.is_file(), f"Missing gf_proofs_fn_home file: {rel}")
                    subsys = p.relative_to(REPO_ROOT / scope.root / "Proofs").parts[0]
                    cfns = c0_layout.extract_subsys_cfns(scope, subsys, REPO_ROOT, cfn_cache)
                    self.assertIsNotNone(cfns)
                    self.assertNotIn(p.stem, cfns or (), f"Fixed gf_proofs_fn_home should be pruned: {rel}")

                for rel, hubs in sorted(scope.gf_hub_imports.items()):
                    p = REPO_ROOT / rel
                    self.assertTrue(p.is_file(), f"Missing gf_hub_imports file: {rel}")
                    _, imps = parse_imports_text(p.read_text(encoding="utf-8"))
                    imp_mods = {imp.module for imp in imps}
                    for h in hubs:
                        self.assertIn(h, imp_mods, f"Fixed gf_hub_imports `{h}` in {rel} should be pruned")

                ported = c0_layout._collect_ported_fns(scope, REPO_ROOT)
                for rel, thms in sorted(scope.gf_ported_lock.items()):
                    p = REPO_ROOT / rel
                    self.assertTrue(p.is_file(), f"Missing gf_ported_lock file: {rel}")
                    raw = p.read_text(encoding="utf-8")
                    raw_lines = raw.splitlines()
                    cleaned_lines = strip_lean_code(raw).splitlines()
                    while len(cleaned_lines) < len(raw_lines):
                        cleaned_lines.append("")
                    uses_mod, _ = parse_imports_text(raw)
                    wp_map = {
                        wt.name: wt.body_lines
                        for wt in c0_layout.extract_wp_theorems(raw_lines, cleaned_lines, uses_mod)
                    }
                    for thm in thms:
                        fn = thm[:-3]
                        self.assertIn(fn, ported, f"Ported proof missing for gf_ported_lock `{thm}`")
                        self.assertGreater(
                            wp_map.get(thm, 0), 3,
                            f"Fixed gf_ported_lock `{thm}` in {rel} should be pruned",
                        )

        if threading.active_count() == 1 and "fork" in multiprocessing.get_all_start_methods():
            items: list[tuple[str, str, str]] = []
            for scope in c0_layout.SCOPES:
                for kind in ("Spec", "Proofs"):
                    base_dir = REPO_ROOT / scope.root / kind
                    if base_dir.is_dir():
                        for p in sorted(base_dir.rglob("*.lean")):
                            items.append(("file", scope.name, p.relative_to(REPO_ROOT).as_posix()))
                items.append(("legacy", scope.name, ""))
            nworkers = min(12, os.cpu_count() or 4, len(items))
            shards = [items[i::nworkers] for i in range(nworkers)]
            ctx = multiprocessing.get_context("fork")
            with ProcessPoolExecutor(max_workers=nworkers, mp_context=ctx) as pool:
                results = list(pool.map(_audit_chunk_worker, shards))
            violations = [v for r in results for v in r]
            self.assertEqual(violations, [], f"Unexpected audit violations: {violations}")
        else:
            audit = c0_layout.audit_scopes(REPO_ROOT)
            self.assertTrue(audit["ok"], f"Unexpected audit violations: {audit['violations']}")

    def test_preflight_end_to_end_wiring_smoke(self) -> None:
        res_ok = self._run_guards(
            {"README.md": "ok\n"},
            {"LeanQbe/T/CleanSmoke.lean": "module\ndef okVal : Nat := 1\n"},
            mode="preflight",
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)
        self.assertIn("== preflight: ALL PASSED ==", res_ok.stdout)

        res_bad_hyg = self._run_guards(
            {"README.md": "ok\n"},
            {"LeanQbe/T/BadHygSmoke.lean": "module\ntheorem bad : True := by sorry\n"},
            mode="preflight",
        )
        self.assertNotEqual(res_bad_hyg.returncode, 0)
        self.assertIn("sorry", res_bad_hyg.stderr)

        res_bad_tcb = self._run_guards(
            {"README.md": "ok\n"},
            {"LeanQbe/T/BadTcbSmoke.lean": "module\nunsafe def u : Nat := 0\n"},
            mode="preflight",
        )
        self.assertNotEqual(res_bad_tcb.returncode, 0)
        self.assertIn("forbidden TCB token `unsafe`", res_bad_tcb.stderr)

    def test_preflight_triggers_claims_parity_when_claims_change(self) -> None:
        res = self._run_guards(
            {
                "LeanQbe/Claims/X64/Machine.lean": "module\n",
                "LeanQbe/Claims/Arm64/Machine.lean": "module\n",
            },
            {"LeanQbe/Claims/X64/OnlyX64.lean": "module\ntheorem bad_x64_only : True := trivial\n"},
            mode="preflight",
        )
        self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("LeanQbe/Claims/ X64/Arm64 parity guard", res.stdout)
        self.assertIn("missing Arm64 counterpart", res.stderr)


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
        chk_src = (REPO_ROOT / "native" / "check.sh").read_text(encoding="utf-8")
        (cls._native_root / "native").mkdir(parents=True, exist_ok=True)
        (cls._native_root / "native" / "check.sh").write_text(chk_src, encoding="utf-8")
        m = re.search(
            r'timeout 30 python3 -B - "\$REPO_ROOT" "\$NATIVE_DIR" <<\'PY\'\n(.*?)\nPY\n',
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
                while parent not in (root, root / "native") and parent.is_dir():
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
        good_test = "module\nmeta import LeanQbeAttest\ndef t := runAttestedWith (.axiomDecl 1)\n"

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
            ("meta def bad : 1 = 1 := by decide +«native»\n", ft),
        ]
        t0_bad = [
            ("Bypass.lean", "def f := runAttestedWith\n", "`runAttestedWith` may be referenced under attest/Test/ only"),
            ("examples/demo/Demo.lean", "def f := Lean.addDecl (.axiomDecl x)\n", axd),
            ("LeanQbeTest/T/WasmAriscaBVFfi.lean", "def f := addDecl (.axiomDecl x)\n", axd),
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
                "bv_decide_qbe/BvDecideQbe/FFI.lean": "module\ndef f := addDecl <| .axiomDecl x\n",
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
        good_native = _GOOD_NATIVE_SRC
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
        # Check computed FNV-1a-64 directly in Python to keep test exact.
        def fnv(bs: bytes) -> int:
            h = 0xCBF29CE484222325
            for b in bs:
                h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
            return h

        vk_src = vk_src.replace("0x2f158107e8c03343", f"{fnv(bytes.fromhex('deadbeef')):#018x}")
        vk_src = vk_src.replace("0xbf07036bb66d5e67", f"{fnv(bytes.fromhex('cafebabe')):#018x}")
        bridge_stub = "module\n-- native/Test/VerifiedKernelTest.lean\n"
        base_vk = {
            "native/LeanQbeNative.lean": good_native,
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


class TestL2AuditNativeExclusion(unittest.TestCase):
    """Covers `scripts/l2_audit.py` `native/` exemptions, target planning, and static checks."""

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        _patch_fast_git_env(cls)
        for mod in (_common, l2_audit):
            p = mock.patch.object(mod, "systemd_scope_available", lambda: False)
            p.start()
            cls.addClassCleanup(p.stop)

    _BASE_AUDIT_FILES: dict[str, str] = {
        "lean-toolchain": _TC_VERSION,
        "LeanQbe.lean": "module\n",
        "scripts/sync_hubs.py": "import sys\nsys.exit(0)\n",
        "scripts/check_firewall.py": "import sys\nprint('{}')\nsys.exit(0)\n",
    }

    def _init_repo(self, root: Path, files: dict[str, str]) -> str:
        git_ok(root, "init", "-q", "-b", "leanqbe/main")
        return self._commit_files(root, files, "base")

    def _commit_files(self, root: Path, files: dict[str, str], msg: str) -> str:
        _write_files(root, files)
        git_ok(root, "add", "-A")
        git_ok(root, "commit", "-m", msg)
        return git_ok(root, "rev-parse", "HEAD").stdout.strip()

    def test_audit_lean_text_exempts_native_extern_only(self) -> None:
        rep_ok = l2_audit.audit_lean_text("native/LeanQbeNative.lean", _GOOD_NATIVE_SRC)
        self.assertEqual(rep_ok["banned_hits"], [])

        # Real banned tokens, @[implemented_by], and width violations in native/ still fail.
        bad_mixed = (
            "module\n"
            '@[extern "foo", implemented_by bar] private opaque p1 : Nat\n'
            '@[extern "bar"] private def p2 : Nat := sorry\n'
            "axiom badAx : False\n"
            f"def wide : String := \"{'x' * 105}\"\n"
        )
        rep_bad = l2_audit.audit_lean_text("native/LeanQbeNative.lean", bad_mixed)
        hit_lines = [h["line"] for h in rep_bad["banned_hits"]]
        self.assertEqual(hit_lines, [2, 3, 4])
        self.assertEqual(len(rep_bad["long_lines"]), 1)

        # Non-native files still ban @[extern].
        rep_root = l2_audit.audit_lean_text(
            "LeanQbe/T/BadExtern.lean",
            'module\n@[extern "foo"] private opaque bad : Nat\n',
        )
        self.assertEqual([h["line"] for h in rep_root["banned_hits"]], [2])

    def _dry_audit(self, repo: Path, base: str, target: str) -> dict[str, object]:
        return l2_audit.run_audit(repo, base, target, main_ref=base, worktree_pool=None, dry_run=True)

    def test_run_audit_excludes_native_targets_and_runs_native_check(self) -> None:
        chk_src = (REPO_ROOT / "native" / "check.sh").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base_sha = self._init_repo(repo, self._BASE_AUDIT_FILES)
            nat_sha = self._commit_files(repo, {
                "native/lean-toolchain": _TC_VERSION, "native/check.sh": chk_src,
                "native/lakefile.toml": 'name = "leanqbe_native"\n',
                "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
                "native/Test/NativeTest.lean": "module\nimport LeanQbeNative\n",
            }, "add native package")
            rep_n = self._dry_audit(repo, base_sha, nat_sha)
            self.assertTrue(rep_n["ok"], rep_n)
            self.assertEqual(rep_n["steps"]["static_hygiene"]["status"], "pass")
            self.assertEqual(rep_n["steps"]["native_check"]["status"], "pass")
            self.assertEqual(rep_n["steps"]["rdeps_canary"]["build_targets"], [])

            mix_sha = self._commit_files(repo, {"LeanQbe/T/Native/Spec.lean": "module\ndef ok : Nat := 1\n"}, "spec")
            rep_m = self._dry_audit(repo, base_sha, mix_sha)
            self.assertTrue(rep_m["ok"], rep_m)
            self.assertEqual(rep_m["steps"]["rdeps_canary"]["build_targets"], ["LeanQbe.T.Native.Spec"])

            rep_nn = self._dry_audit(repo, nat_sha, mix_sha)
            self.assertTrue(rep_nn["ok"], rep_nn)
            self.assertEqual(rep_nn["steps"]["native_check"]["status"], "skip")

            bad_sha = self._commit_files(repo, {
                "native/Test/NativeTest.lean": 'module\n@[extern c inline "0"] private opaque illicit : Nat\n',
            }, "bad extern")
            rep_b = self._dry_audit(repo, nat_sha, bad_sha)
            self.assertFalse(rep_b["ok"])
            self.assertEqual(rep_b["failed_steps"], ["native_check"])
            self.assertIn("only allowed in native/LeanQbeNative.lean", rep_b["steps"]["native_check"]["output"])

    def test_run_audit_treats_attest_as_standalone_package(self) -> None:
        chk_src = (REPO_ROOT / "native" / "check.sh").read_text(encoding="utf-8")
        hook = (
            "module\npublic meta import Lean\npublic meta import LeanQbeNative\n"
            "meta def runAttestedWith : Nat := 0\nmeta def mint : Nat := addDecl (.axiomDecl 0)\n"
        )
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base_sha = self._init_repo(repo, {
                **self._BASE_AUDIT_FILES, "native/lean-toolchain": _TC_VERSION,
                "native/check.sh": chk_src, "native/lakefile.toml": 'name = "leanqbe_native"\n',
                "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
            })
            att_sha = self._commit_files(repo, {
                "attest/lean-toolchain": _TC_VERSION, "attest/lakefile.toml": 'name = "leanqbe_attest"\n',
                "attest/LeanQbeAttest.lean": hook,
                "attest/Test/AttestTest.lean": "module\nmeta import LeanQbeAttest\ndef t := runAttestedWith (.axiomDecl 1)\n",
            }, "add attest")
            rep_a = self._dry_audit(repo, base_sha, att_sha)
            self.assertTrue(rep_a["ok"], rep_a)
            self.assertEqual(rep_a["steps"]["native_check"]["status"], "pass")
            self.assertIn("attest static guard: OK", rep_a["steps"]["native_check"]["output"])
            self.assertEqual(rep_a["steps"]["rdeps_canary"]["build_targets"], [])

            bad_sha = self._commit_files(repo, {"attest/LeanQbeAttest.lean": hook + "meta def bad := evalExpr Nat\n"}, "bad")
            rep_b = self._dry_audit(repo, att_sha, bad_sha)
            self.assertFalse(rep_b["ok"])
            self.assertEqual(rep_b["failed_steps"], ["native_check"])
            self.assertIn("forbidden compiled evaluation", rep_b["steps"]["native_check"]["output"])

    def test_claims_dir_bans_opaque_partial_extern_implemented_by_reducebool_macro(self) -> None:
        bad_cases = [
            ("opaque", "opaque hidden : Nat", "forbidden token 'opaque'"),
            ("partial", "partial def loop : Nat := loop", "forbidden token 'partial'"),
            ("implemented_by", "@[implemented_by fooImpl] def foo : Nat := 0", "forbidden attribute '@[implemented_by'"),
            ("extern", '@[extern "c_fn"] def bar : Nat := 0', "forbidden attribute '@[extern'"),
            ("ofReduceBool", "theorem t : True := Lean.ofReduceBool true rfl", "forbidden token 'ofReduceBool'"),
            ("trustCompiler", "theorem t : True := Lean.trustCompiler", "forbidden token 'trustCompiler'"),
            ("macro", 'macro "my_tac" : tactic => `(tactic| trivial)', "forbidden token 'macro'"),
        ]
        for label, snippet, expected in bad_cases:
            with self.subTest(label=label):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    p = root / "LeanQbe" / "Claims" / "Core" / "Bad.lean"
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_text(
                        "section KeyDefinitions\nend KeyDefinitions\n"
                        f"{snippet}\n"
                        "#guard_msgs in #print axioms t\n",
                        encoding="utf-8",
                    )
                    errs = crc.check_claims_dir_hygiene(root)
                    self.assertTrue(any(expected in e for e in errs), errs)

        # Partial bare #print axioms mixed with #guard_msgs must also be rejected.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            p = root / "LeanQbe" / "Claims" / "Core" / "Mixed.lean"
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(
                "section KeyDefinitions\nend KeyDefinitions\n"
                "theorem a : True := trivial\n"
                "theorem b : True := trivial\n"
                "#guard_msgs in #print axioms a\n"
                "#print axioms b\n",
                encoding="utf-8",
            )
            errs = crc.check_claims_dir_hygiene(root)
            self.assertTrue(any("bare '#print axioms'" in e for e in errs), errs)


class TestByteArrayLEPolyfillAllowlist(unittest.TestCase):
    """Covers `EXTERN_C_INLINE_POLYFILL_ALLOWLIST` in `lean_imports.py`."""

    _repo: _PreflightWorkRepo

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        _patch_fast_git_env(cls)
        cls._repo = _PreflightWorkRepo(with_native=True)
        cls.addClassCleanup(cls._repo.close)

    _POLYFILL_REL = "LeanQbe/T/FastInterp/ByteArrayLE.lean"
    _GOOD_SRC = (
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

    def test_allowlisted_extern_c_inline_passes_audits(self) -> None:
        rep = li.audit_lean_source(self._POLYFILL_REL, self._GOOD_SRC)
        self.assertEqual(rep["banned_hits"], [])
        self.assertEqual(li.collect_hygiene_violations(self._POLYFILL_REL, rep), [])

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            p = root / self._POLYFILL_REL
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(self._GOOD_SRC, encoding="utf-8")
            self.assertEqual(li.scan_forbidden_tokens(root), [])

        res = self._repo.run({"README.md": "ok\n"}, {self._POLYFILL_REL: self._GOOD_SRC})
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)

    def test_polyfill_file_still_rejects_banned_constructs(self) -> None:
        bad_audit_cases = [
            ("implemented_by", "@[implemented_by c_impl]\ndef f1 : UInt32 := 0"),
            ("bare_extern", '@[extern "foo"]\ndef f2 : UInt32 := 0'),
            (
                "mixed_extern_c_inline_and_implemented_by",
                '@[expose, extern c inline "0", implemented_by c_impl]\ndef f3 : UInt32 := 0',
            ),
            ("mixed_extern_c_inline_and_bare_extern", '@[extern c inline "0", extern "bar"]\ndef f4 : UInt32 := 0'),
            ("opaque", '@[expose, extern c inline "0"]\nopaque f5 : UInt32'),
            ("axiom", "axiom bad : False"),
            ("sorry", "theorem bad2 : True := by sorry"),
        ]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            p = root / self._POLYFILL_REL
            p.parent.mkdir(parents=True, exist_ok=True)
            for label, body in bad_audit_cases:
                src = f"module\n{body}\n"
                with self.subTest(label=label):
                    rep = li.audit_lean_source(self._POLYFILL_REL, src)
                    self.assertTrue(rep["banned_hits"], f"expected banned_hits for {label}")
                    self.assertTrue(
                        li.collect_hygiene_violations(self._POLYFILL_REL, rep),
                        f"expected hygiene violations for {label}",
                    )
                    p.write_text(src, encoding="utf-8")
                    self.assertTrue(
                        li.scan_forbidden_tokens(root),
                        f"expected scan_forbidden_tokens hit for {label}",
                    )
        combined_bad = "module\n" + "\n".join(body for _, body in bad_audit_cases) + "\n"
        res_bad = self._repo.run(_OK_README, {self._POLYFILL_REL: combined_bad})
        self.assertNotEqual(res_bad.returncode, 0)
        for line_no in (2, 4, 6, 8, 11, 12, 13):
            self.assertIn(f"{self._POLYFILL_REL}:{line_no}:", res_bad.stderr)

        # `unsafe` in ByteArrayLE.lean must still be rejected by preflight TCB guard.
        unsafe_src = "module\nunsafe def badUnsafe : UInt32 := 0\n"
        res_unsafe = self._repo.run(_OK_README, {self._POLYFILL_REL: unsafe_src})
        self.assertNotEqual(res_unsafe.returncode, 0)
        self.assertIn("forbidden TCB token `unsafe`", res_unsafe.stderr)

    def test_other_file_with_extern_c_inline_fails(self) -> None:
        other_rel = "LeanQbe/T/FastInterp/Other.lean"
        rep = li.audit_lean_source(other_rel, self._GOOD_SRC)
        self.assertTrue(rep["banned_hits"])
        self.assertTrue(li.collect_hygiene_violations(other_rel, rep))

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            p = root / other_rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(self._GOOD_SRC, encoding="utf-8")
            self.assertTrue(li.scan_forbidden_tokens(root))

        res = self._repo.run({"README.md": "ok\n"}, {other_rel: self._GOOD_SRC})
        self.assertNotEqual(res.returncode, 0)

    def test_scan_forbidden_tokens_covers_bv_decide_qbe_sundance_and_native(self) -> None:
        bvd = "bv_decide_qbe/BvDecideQbe"
        ok_files = {
            "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC,
            f"{bvd}Plugin.lean": 'module\n@[extern c inline "0"] private opaque f : IO Unit\n',
            **{
                f"{bvd}/{s}.lean": 'module\n@[extern c inline "0"] public opaque f : ByteArray\n'
                for s in ("FFI", "AriscaFFI", "CecFFI", "FFIUtil")
            },
        }
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), ok_files)
            self.assertEqual(li.scan_forbidden_tokens(root), [])
            bad = [
                (f"{bvd}/Bad.lean", "theorem b : True := by sorry"),
                (f"{bvd}/BadBvd.lean", "theorem b : True := by bv_decide"),
                (f"{bvd}/BadExt.lean", '@[extern "f"] opaque b : Nat'),
                (f"{bvd}/FFI.lean", "@[implemented_by f] def b := 0"),
                (f"{bvd}/CecFFI.lean", '@[extern "f"] opaque b : Nat'),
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

    def test_r49_p1_4_preflight_step_3d_indirect_bytearrayle(self) -> None:
        nat, fi, lt = "LeanQbe/T/Native/", "LeanQbe/T/FastInterp/", "lean-toolchain"
        base = {
            lt: _TC_VERSION, f"native/{lt}": _TC_VERSION,
            "native/LeanQbeNative.lean": _GOOD_NATIVE_SRC, f"attest/{lt}": _TC_VERSION,
            "attest/LeanQbeAttest.lean": _attest_hook("public import LeanQbe.T.Native.InterpCodec\n"),
            **{f"{nat}{nm}.lean": "module\ndef ok : Nat := 1\n" for nm in _NATIVE_RT_MODS},
            f"{nat}Interp.lean": "module\nimport LeanQbe.T.Flat\n",
            "LeanQbe/T/Flat.lean": "module\nimport LeanQbe.T.FastInterp.Helper\n",
            f"{fi}Helper.lean": "module\ndef h : Nat := 1\n",
            self._POLYFILL_REL: self._GOOD_SRC,
        }
        with tempfile.TemporaryDirectory() as td:
            env = {**os.environ, **_FAST_GIT_ENV, "XDG_CACHE_HOME": td}
            p03_ok = {"LeanQbe/T/Ok.lean": "module\ndef u : Nat := 0\n"}
            ok = self._repo.run(base, p03_ok, mode="preflight", env=env)
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            import json
            cp = Path(td) / "lean-qbe" / "native_static_scan_v1.json"
            k0 = set(json.loads(cp.read_text())["blobs_by_script"])
            for rs in ("scripts/preflight.sh", "scripts/_lean_lexer.py"):
                r = self._repo.run({**base, rs: (self._repo.root / rs).read_text() + "\n# b\n"}, p03_ok, mode="preflight", env=env)
                self.assertEqual(r.returncode, 0, r.stderr)
                k1 = set(json.loads(cp.read_text())["blobs_by_script"])
                self.assertTrue(k1 - k0, rs); k0 = k1
            for rel, cfg in (("A", "{ «native» := true }"), ("B", "{ native /- c -/ := true }"), ("C", "⟨false, true, false, false⟩")):
                src = f"module\ntheorem t : 1 = 1 := by decide (config := {cfg})\n"
                for hd, un in (({f"tier1/P03{rel}.lean": src}, None), (p03_ok, {f"tier1/P03{rel}u.lean": src})):
                    r = self._repo.run(base, hd, untracked_files=un, mode="preflight", env=env)
                    self.assertNotEqual(r.returncode, 0, (rel, un is not None))
                    self.assertIn("native/ TCB & import-all guard", r.stdout)
                    self.assertIn("forbidden token", r.stderr)
            imp_le = "module\nimport\n  «LeanQbe».«T».«FastInterp».«ByteArrayLE»\ndef h := 1\n"
            bad1 = self._repo.run(base, p03_ok, untracked_files={f"{fi}Helper.lean": imp_le}, mode="preflight", env=env)
            self.assertNotEqual(bad1.returncode, 0)
            self.assertIn("LeanQbe.T.FastInterp.ByteArrayLE", bad1.stderr)
            bad2 = self._repo.run(base, {f"{fi}Helper.lean": imp_le}, mode="preflight", env=env)
            self.assertNotEqual(bad2.returncode, 0)
            self.assertIn("LeanQbe.T.FastInterp.ByteArrayLE", bad2.stderr)

    def test_r50_p1_1_bv_decide_check_sh_fail_closed_audit_axioms(self) -> None:
        chk = (REPO_ROOT / "bv_decide_qbe" / "scripts" / "check.sh").read_text(encoding="utf-8")
        m_blk = re.search(r'(if ! AUDIT_BIN=.*?\n  "\$REPO_ROOT/scripts/headlines\.d/tier1/bv_decide_qbe\.txt"\n)', chk, re.S)
        self.assertIsNotNone(m_blk)
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            repo, fake_bin, cache_dir = tmp / "repo", tmp / "bin", tmp / "cache"
            fake_bin.mkdir()
            _write_files(repo, {
                "lean-toolchain": _TC_VERSION, "scripts/AuditAxioms.lean": "-- a\n",
                "scripts/headlines.d/tier1/bv_decide_qbe.txt": "BvDecideQbe.Ok thm\n",
                "scripts/_common.py": "import sys\nsys.exit(1)\n",
            })
            harness = tmp / "run_tail.sh"
            harness.write_text(f"#!/usr/bin/env bash\nset -euo pipefail\nREPO_ROOT=\"{repo}\"\nTOTAL_STEPS=8\nRUN_SCOPE=()\n{m_blk.group(1)}\necho \"== bv_decide_qbe/scripts/check.sh: ALL PASSED ==\"\n", encoding="utf-8")  # type: ignore[union-attr]
            lake, marker = fake_bin / "lake", tmp / "audit_ran.log"
            env = {**os.environ, "PATH": f"{fake_bin}:{os.environ.get('PATH', '')}", "AUDIT_AXIOMS_CACHE_DIR": str(cache_dir)}
            for body, needle in (("#!/usr/bin/env bash\nexit 1\n", ""), ("#!/usr/bin/env bash\nexit 0\n", "audit_axioms")):
                lake.write_text(body, encoding="utf-8")
                lake.chmod(0o755)
                r = subprocess.run(["bash", str(harness)], env=env, capture_output=True, text=True)
                self.assertNotEqual(r.returncode, 0)
                self.assertNotIn("ALL PASSED", r.stdout)
                if needle:
                    self.assertIn(needle, r.stderr)
            lake.write_text(
                f"#!/usr/bin/env bash\nset -euo pipefail\nif [ \"${{1:-}}\" = build ]; then mkdir -p \"{repo}/.lake/build/bin\"; "
                f"printf '#!/usr/bin/env bash\\nprintf \"%%s\\\\n\" \"$*\" > \"{marker}\"\\n' > \"{repo}/.lake/build/bin/audit_axioms\"; "
                f"chmod +x \"{repo}/.lake/build/bin/audit_axioms\"; exit 0; fi\nshift; exec \"$@\"\n",
                encoding="utf-8",
            )
            r_ok = subprocess.run(["bash", str(harness)], env=env, capture_output=True, text=True)
            self.assertEqual(r_ok.returncode, 0, r_ok.stdout + r_ok.stderr)
            self.assertIn("ALL PASSED", r_ok.stdout)
            self.assertIn("--allow-attest-obs", marker.read_text(encoding="utf-8"))
            self.assertTrue((repo / ".lake" / "build" / "bin" / "audit_axioms.key").is_file())


if __name__ == "__main__":
    unittest.main()
