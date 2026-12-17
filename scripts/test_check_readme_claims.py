#!/usr/bin/env python3
"""Unit tests for scripts/check_readme_claims.py and its preflight/check hooks."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_readme_claims as crc  # noqa: E402


def _write(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


def _make_sample_repo(
    tmp: Path,
    *,
    readme: str | None = None,
    manifest: dict | None = None,
    lean_files: dict[str, str] | None = None,
    headline_files: dict[str, str] | None = None,
    legacy_single_manifest: bool = False,
) -> Path:
    default_lean = {
        "LeanQbe/T/Sample.lean": (
            "section Generic\n"
            "variable [hh : Host]\n"
            "theorem sample_arbitrary : x64Target.FnSpec hh \"f\" env 0 0 := sorry\n"
            "end Generic\n"
            "theorem direct_host (host : T.mach.Host) : T.FnSpec host \"g\" env 0 0 := by exact h\n"
        )
    }
    for rel, body in (lean_files if lean_files is not None else default_lean).items():
        _write(tmp / rel, body)

    default_headlines = {
        "scripts/headlines.d/sample.txt": (
            "LeanQbe.T.Sample LeanQbe.T.Sample.sample_arbitrary\n"
            "LeanQbe.T.Sample LeanQbe.T.Sample.direct_host\n"
        )
    }
    for rel, body in (headline_files if headline_files is not None else default_headlines).items():
        _write(tmp / rel, body)

    default_readme = (
        "# Sample\n\n"
        "See [Sample](LeanQbe/T/Sample.lean#L1-L4) and [dir](LeanQbe/T).\n"
        "Files: <!-- count:sample_src -->1<!-- /count -->.\n\n"
        "## Work in Progress\n"
        "- `XedMatchesKraken` is WIP.\n"
    )
    _write(tmp / "LeanQbe-README.md", readme if readme is not None else default_readme)

    default_manifest = {
        "schema_version": 1,
        "readme": "LeanQbe-README.md",
        "counts": {"sample_src": "LeanQbe/T/*.lean"},
        "unlanded_denylist_in_status_table": ["XedMatchesKraken", "CecSound"],
        "claims": [
            {
                "id": "sample_claim",
                "workstream": "Sample",
                "status": "landed",
                "file": "LeanQbe/T/Sample.lean",
                "module": "LeanQbe.T.Sample",
                "theorems": [
                    "LeanQbe.T.Sample.sample_arbitrary",
                    "LeanQbe.T.Sample.direct_host",
                ],
                "layout": "arbitrary_host",
                "forbid_hypotheses": ["ModuleOk"],
                "axioms": "std3",
                "headlines_file": "scripts/headlines.d/sample.txt",
            }
        ],
    }
    m = manifest if manifest is not None else default_manifest
    if legacy_single_manifest:
        _write(tmp / "docs" / "claims_manifest.json", json.dumps(m, indent=2))
    else:
        meta = {k: v for k, v in m.items() if k != "claims"}
        _write(tmp / "docs" / "claims_meta.json", json.dumps(meta, indent=2) + "\n")
        grouped: dict[str, list[object]] = {}
        raw_claims = m.get("claims", [])
        if isinstance(raw_claims, list):
            for c in raw_claims:
                ws = str(c.get("workstream") or "misc") if isinstance(c, dict) else "misc"
                fname = crc.workstream_group_filename(ws)
                grouped.setdefault(fname, []).append(c)
        if not grouped:
            grouped["empty.json"] = []
        for fname, gclaims in sorted(grouped.items()):
            _write(
                tmp / "docs" / "claims.d" / fname,
                json.dumps({"claims": gclaims}, indent=2) + "\n",
            )
    return tmp


class TestRealRepoClaimsGuard(unittest.TestCase):
    def test_real_repo_passes_fast_and_verify_headlines(self) -> None:
        errors = crc.run_checks(REPO_ROOT, fast=True, verify_headlines=True)
        self.assertEqual(errors, [])

    def test_real_repo_live_count_globs(self) -> None:
        meta = json.loads(
            (REPO_ROOT / "docs" / "claims_meta.json").read_text(encoding="utf-8")
        )
        counts = {
            k: crc.compute_glob_count(REPO_ROOT, pat)
            for k, pat in meta["counts"].items()
        }
        for key in ("kissat_src_files", "kissat_spec_files", "kissat_proofs_files", "xed_datafiles"):
            self.assertIn(key, counts)
            self.assertGreater(counts[key], 0)

    def test_hooks_present_in_preflight_and_check_scripts(self) -> None:
        preflight = (REPO_ROOT / "scripts" / "preflight.sh").read_text(encoding="utf-8")
        check = (REPO_ROOT / "scripts" / "check.sh").read_text(encoding="utf-8")
        self.assertIn("check_readme_claims.py", preflight)
        self.assertIn("--fast", preflight)
        self.assertIn("check_readme_claims.py", check)
        self.assertIn("--verify-headlines", check)


class TestLinksAndCounts(unittest.TestCase):
    def test_valid_links_external_fragments_and_fences_pass(self) -> None:
        readme = (
            "# Title\n\n"
            "[ok](LeanQbe/T/Sample.lean#L1-L4) "
            "[dir](LeanQbe/T) "
            "[ext](https://example.com/missing.md) "
            "[anchor](#title) "
            "[mail](mailto:test@example.com) "
            "`[inline](Missing/File.lean)`\n\n"
            "```markdown\n[fenced](Also/Missing.lean)\n```\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(Path(td), readme=readme)
            self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=True), [])

    def test_broken_relative_link_rejected(self) -> None:
        readme = "# Title\n\nSee [broken](LeanQbe/T/Missing.lean#L10).\n"
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(Path(td), readme=readme)
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertTrue(any("broken relative link" in e and "Missing.lean" in e for e in errs))

    def test_escaping_relative_link_rejected(self) -> None:
        readme = "# Title\n\nSee [escape](../../etc/passwd).\n"
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(Path(td), readme=readme)
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertTrue(any("escapes repo root" in e for e in errs))

    def test_stale_count_tag_rejected(self) -> None:
        readme = "# Title\n\nCount: <!-- count:sample_src -->99<!-- /count --> files.\n"
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(Path(td), readme=readme)
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertTrue(
                any("stale count tag 'sample_src'" in e and "99" in e and "1" in e for e in errs)
            )

    def test_unknown_count_id_rejected(self) -> None:
        readme = "# Title\n\nCount: <!-- count:nonexistent -->1<!-- /count -->.\n"
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(Path(td), readme=readme)
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertTrue(any("unknown count tag id 'nonexistent'" in e for e in errs))

    def test_compute_glob_count_brace_and_recursive_exact(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write(root / "a" / "x.lean", "")
            _write(root / "a" / "sub" / "y.lean", "")
            _write(root / "b" / "z.txt", "")
            _write(root / "c" / "w.txt", "")
            self.assertEqual(crc.compute_glob_count(root, "a/**/*.lean"), 2)
            self.assertEqual(crc.compute_glob_count(root, "{b,c}/*.txt"), 2)


class TestUnlandedDenylist(unittest.TestCase):
    def test_denylist_in_table_above_wip_rejected(self) -> None:
        readme = (
            "# Status\n\n"
            "| Workstream | Status | Theorem |\n"
            "| --- | --- | --- |\n"
            "| XED | Verified | `XedMatchesKraken` |\n\n"
            "## Work in Progress\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(Path(td), readme=readme)
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertTrue(any("unlanded identifier 'XedMatchesKraken'" in e for e in errs))

    def test_denylist_positive_claim_same_line_with_second_wip_sentence_rejected(self) -> None:
        readme = (
            "# Status\n\n"
            "We proved `CecSound`. Other modules are in progress.\n\n"
            "## Work in Progress\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(Path(td), readme=readme)
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertTrue(any("unlanded identifier 'CecSound'" in e for e in errs))

    def test_denylist_in_progress_sentence_exempt_and_below_wip_allowed(self) -> None:
        readme = (
            "# Status\n\n"
            "- Connecting `XedDb.Decodes` to x86-64 (`XedMatchesKraken`) is in progress.\n\n"
            "## Work in Progress\n"
            "- `CecSound` is planned.\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(Path(td), readme=readme)
            self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=False), [])

    def test_denylist_allowed_once_landed_in_manifest(self) -> None:
        readme = "# Status\n\n`CecSound` is proved in `LeanQbe/T/Sample.lean`.\n"
        lean = {
            "LeanQbe/T/Sample.lean": "theorem CecSound [hh : Host] : T.FnSpec hh \"c\" env 0 0 := sorry\n"
        }
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {},
            "unlanded_denylist_in_status_table": ["CecSound"],
            "claims": [
                {
                    "id": "cec_landed",
                    "workstream": "CEC",
                    "status": "landed",
                    "file": "LeanQbe/T/Sample.lean",
                    "module": "LeanQbe.T.Sample",
                    "theorems": ["CecSound"],
                    "layout": "arbitrary_host",
                    "forbid_hypotheses": ["ModuleOk"],
                    "axioms": "std3",
                    "headlines_file": "",
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td), readme=readme, manifest=manifest, lean_files=lean, headline_files={}
            )
            self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=False), [])


class TestSignatureAndHypothesisGuards(unittest.TestCase):
    def test_arbitrary_host_violated_by_cert_host_conclusion(self) -> None:
        lean = {
            "LeanQbe/T/Sample.lean": (
                "theorem bad_host [hh : Host] (wf : Foo := bar) :\n"
                "    x64Target.FnSpec cert.host \"f\" env 0 0 := by exact h\n"
            )
        }
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {"sample_src": "LeanQbe/T/*.lean"},
            "unlanded_denylist_in_status_table": [],
            "claims": [
                {
                    "id": "bad_host_claim",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "LeanQbe/T/Sample.lean",
                    "module": "LeanQbe.T.Sample",
                    "theorems": ["bad_host"],
                    "layout": "arbitrary_host",
                    "forbid_hypotheses": ["ModuleOk"],
                    "axioms": "std3",
                    "headlines_file": "",
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td), manifest=manifest, lean_files=lean, headline_files={}
            )
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertEqual(len(errs), 1)
            self.assertIn("concludes FnSpec over concrete 'cert.host'", errs[0])

    def test_theorem_name_substring_of_keyword_and_parenthesized_cert_host(self) -> None:
        lean = {
            "LeanQbe/T/Sample.lean": (
                "  public theorem rem [hh : Host] : x64Target.FnSpec hh \"rem\" env 0 0 := sorry\n"
                "theorem bad_paren [hh : Host] : x64Target.FnSpec (cert.host) \"bad\" env 0 0 := sorry\n"
            )
        }
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {"sample_src": "LeanQbe/T/*.lean"},
            "unlanded_denylist_in_status_table": [],
            "claims": [
                {
                    "id": "sub_ok",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "LeanQbe/T/Sample.lean",
                    "module": "LeanQbe.T.Sample",
                    "theorems": ["rem"],
                    "layout": "arbitrary_host",
                    "forbid_hypotheses": ["ModuleOk"],
                    "axioms": "std3",
                    "headlines_file": "",
                },
                {
                    "id": "paren_bad",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "LeanQbe/T/Sample.lean",
                    "module": "LeanQbe.T.Sample",
                    "theorems": ["bad_paren"],
                    "layout": "arbitrary_host",
                    "forbid_hypotheses": ["ModuleOk"],
                    "axioms": "std3",
                    "headlines_file": "",
                },
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td), manifest=manifest, lean_files=lean, headline_files={}
            )
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertEqual(len(errs), 1)
            self.assertIn("concludes FnSpec over concrete '(cert.host)'", errs[0])

    def test_arbitrary_host_missing_quantifier_even_if_in_comment(self) -> None:
        lean = {
            "LeanQbe/T/Sample.lean": (
                "/-- fake binder [hh : Host] in docstring -/\n"
                "theorem no_host_binder : x64Target.FnSpec myHost \"f\" env 0 0 := sorry\n"
            )
        }
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {"sample_src": "LeanQbe/T/*.lean"},
            "unlanded_denylist_in_status_table": [],
            "claims": [
                {
                    "id": "no_quant",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "LeanQbe/T/Sample.lean",
                    "module": "LeanQbe.T.Sample",
                    "theorems": ["no_host_binder"],
                    "layout": "arbitrary_host",
                    "forbid_hypotheses": [],
                    "axioms": "std3",
                    "headlines_file": "",
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td), manifest=manifest, lean_files=lean, headline_files={}
            )
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertEqual(len(errs), 1)
            self.assertIn("does not quantify over a Host binder", errs[0])

    def test_arbitrary_host_allows_quantifier_in_return_type(self) -> None:
        lean = {
            "LeanQbe/T/Sample.lean": (
                "theorem det_exists : ∃ F : Nat → Nat, ∀ [hh : Host] (n : Nat), "
                "x64Target.Defined hh \"f\" := sorry\n"
                "theorem det_forall_kw : forall (k : Nat) (hh : T.mach.Host), "
                "T.Defined hh \"g\" → True := sorry\n"
                "theorem det_unbracketed : ∃ F : Nat → Nat, ∀ hh : Host, "
                "x64Target.Defined hh \"h\" := sorry\n"
            )
        }
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {"sample_src": "LeanQbe/T/*.lean"},
            "unlanded_denylist_in_status_table": [],
            "claims": [
                {
                    "id": "ret_quant",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "LeanQbe/T/Sample.lean",
                    "module": "LeanQbe.T.Sample",
                    "theorems": ["det_exists", "det_forall_kw", "det_unbracketed"],
                    "layout": "arbitrary_host",
                    "forbid_hypotheses": [],
                    "axioms": "std3",
                    "headlines_file": "",
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td), manifest=manifest, lean_files=lean, headline_files={}
            )
            self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=False), [])

    def test_arbitrary_host_rejects_bare_host_in_return_type_without_forall(self) -> None:
        bad_theorems = {
            "ex_host": "theorem ex_host : ∃ [hh : Host], x64Target.Defined hh \"f\" := sorry\n",
            "bare_host": "theorem bare_host : PropFn [Host] := sorry\n",
            "ex_after_forall": (
                "theorem ex_after_forall : ∀ (n : Nat), ∃ [hh : Host], "
                "x64Target.Defined hh \"f\" := sorry\n"
            ),
            "forall_in_antecedent": (
                "theorem forall_in_antecedent : "
                "(∀ [hh : Host], x64Target.Defined hh \"f\") → True := sorry\n"
            ),
        }
        for name, src in bad_theorems.items():
            with self.subTest(theorem=name):
                lean = {"LeanQbe/T/Sample.lean": src}
                manifest = {
                    "readme": "LeanQbe-README.md",
                    "counts": {"sample_src": "LeanQbe/T/*.lean"},
                    "unlanded_denylist_in_status_table": [],
                    "claims": [
                        {
                            "id": f"bad_{name}",
                            "workstream": "Sample",
                            "status": "landed",
                            "file": "LeanQbe/T/Sample.lean",
                            "module": "LeanQbe.T.Sample",
                            "theorems": [name],
                            "layout": "arbitrary_host",
                            "forbid_hypotheses": [],
                            "axioms": "std3",
                            "headlines_file": "",
                        }
                    ],
                }
                with tempfile.TemporaryDirectory() as td:
                    root = _make_sample_repo(
                        Path(td), manifest=manifest, lean_files=lean, headline_files={}
                    )
                    errs = crc.run_checks(root, fast=True, verify_headlines=False)
                    self.assertEqual(len(errs), 1, f"{name}: got {errs}")
                    self.assertIn("does not quantify over a Host binder", errs[0])

        self.assertTrue(crc._has_host_quantifier("[Host]"))
        self.assertFalse(crc._has_host_quantifier("[Host]", require_forall=True))
        self.assertFalse(crc._has_host_quantifier("∃ [Host], P", require_forall=True))
        self.assertTrue(crc._has_host_quantifier("∀ [Host], P", require_forall=True))

    def test_landed_forbids_module_ok_parameter_but_compilation_only_allows(self) -> None:
        lean = {
            "LeanQbe/T/Sample.lean": (
                "theorem bad_landed [hh : Host] (hM : ModuleOk G m) :\n"
                "    T.FnSpec hh \"f\" env 0 0 := sorry\n"
                "theorem concludes_module_ok (hValid : Valid m) :\n"
                "    ModuleOk G m := sorry\n"
            )
        }
        for status, expect_error in (("landed", True), ("compilation_only", False)):
            manifest = {
                "readme": "LeanQbe-README.md",
                "counts": {"sample_src": "LeanQbe/T/*.lean"},
                "unlanded_denylist_in_status_table": [],
                "claims": [
                    {
                        "id": "c1",
                        "workstream": "Sample",
                        "status": status,
                        "file": "LeanQbe/T/Sample.lean",
                        "module": "LeanQbe.T.Sample",
                        "theorems": ["bad_landed"],
                        "layout": "arbitrary_host",
                        "forbid_hypotheses": ["ModuleOk"],
                        "axioms": "std3",
                        "headlines_file": "",
                    },
                    {
                        "id": "c2",
                        "workstream": "Sample",
                        "status": "landed",
                        "file": "LeanQbe/T/Sample.lean",
                        "module": "LeanQbe.T.Sample",
                        "theorems": ["concludes_module_ok"],
                        "layout": "n/a",
                        "forbid_hypotheses": ["ModuleOk"],
                        "axioms": "std3",
                        "headlines_file": "",
                    },
                ],
            }
            with tempfile.TemporaryDirectory() as td:
                root = _make_sample_repo(
                    Path(td), manifest=manifest, lean_files=lean, headline_files={}
                )
                errs = crc.run_checks(root, fast=True, verify_headlines=False)
                if expect_error:
                    self.assertEqual(len(errs), 1)
                    self.assertIn("forbidden hypothesis 'ModuleOk'", errs[0])
                else:
                    self.assertEqual(errs, [])

    def test_private_or_missing_theorem_rejected(self) -> None:
        lean = {
            "LeanQbe/T/Sample.lean": "private theorem hidden [Host] : True := trivial\n"
        }
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {"sample_src": "LeanQbe/T/*.lean"},
            "unlanded_denylist_in_status_table": [],
            "claims": [
                {
                    "id": "priv",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "LeanQbe/T/Sample.lean",
                    "theorems": ["hidden"],
                    "layout": "n/a",
                    "axioms": "std3",
                    "headlines_file": "",
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td), manifest=manifest, lean_files=lean, headline_files={}
            )
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertEqual(len(errs), 1)
            self.assertIn("not found as theorem/public theorem", errs[0])


class TestClaimsDirHygieneAndHeadlines(unittest.TestCase):
    def test_claims_dir_clean_passes_ignoring_comments_and_strings(self) -> None:
        boundary_prefix = (
            "section KeyDefinitions\nend KeyDefinitions\n"
            "#guard_msgs in #print axioms core_ok\n"
        )
        boundary_file = (
            boundary_prefix
            + "\n".join(["-- line"] * 396)
            + "\ntheorem core_ok : True := trivial\n"
        )
        lean = {
            "LeanQbe/T/Sample.lean": "theorem ok [Host] : True := trivial\n",
            "LeanQbe/Claims/Core/Summary.lean": (
                "import LeanQbe.T.MainLemmas\n"
                "/-- Comments may mention sorry, axiom, opaque, partial, Kraken.X64 safely. -/\n"
                "def note : String := \"native_decide ofReduceBool\"\n"
                "section KeyDefinitions\nend KeyDefinitions\n"
                "theorem core_ok : True := trivial\n"
                "#guard_msgs in #print axioms core_ok\n"
            ),
            "LeanQbe/Claims/Core/AtLimit.lean": boundary_file,
            "LeanQbe/Claims/X64/Summary.lean": (
                "import LeanQbe.T.Amd64.KissatPlainMode\n"
                "section KeyDefinitions\nend KeyDefinitions\n"
                "theorem x64_ok [Host] : True := trivial\n"
                "#guard_msgs (whitespace := lax) in\n#print axioms x64_ok\n"
            ),
            "LeanQbe/Claims/Arm64/Summary.lean": (
                "import LeanQbe.T.Arm64.KissatPlainMode\n"
                "section KeyDefinitions\nend KeyDefinitions\n"
                "theorem arm_ok [Host] : True := trivial\n"
                "#guard_msgs in #print axioms arm_ok\n"
            ),
        }
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {},
            "unlanded_denylist_in_status_table": [],
            "claims": [],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                readme="# Ok\n",
                manifest=manifest,
                lean_files=lean,
                headline_files={},
            )
            self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=False), [])

    def test_claims_dir_line_limit_forbidden_tokens_and_isa_isolation(self) -> None:
        long_file = (
            "section KeyDefinitions\nend KeyDefinitions\n"
            "#guard_msgs in #print axioms a\n"
            + "\n".join(["-- line"] * 398)
            + "\n"
        )
        lean = {
            "LeanQbe/Claims/Core/TooLong.lean": long_file,
            "LeanQbe/Claims/Core/BadImport.lean": (
                "import Kraken.X64.Semantics\n"
                "section KeyDefinitions\nend KeyDefinitions\n"
                "#guard_msgs in #print axioms a\n"
            ),
            "LeanQbe/Claims/Core/BadSorry.lean": (
                "section KeyDefinitions\nend KeyDefinitions\n"
                "theorem bad : False := by sorry\n"
                "#guard_msgs in #print axioms bad\n"
            ),
            "LeanQbe/Claims/X64/BadCross.lean": (
                "import LeanQbe.T.Arm64.LratBytes\n"
                "section KeyDefinitions\nend KeyDefinitions\n"
                "#guard_msgs in #print axioms a\n"
            ),
            "LeanQbe/Claims/Arm64/BadCross.lean": (
                "import Kraken.X64.Semantics\n"
                "section KeyDefinitions\nend KeyDefinitions\n"
                "#guard_msgs in #print axioms a\n"
            ),
            "LeanQbe/Claims/Core/NoKeyDef.lean": (
                "theorem ok : True := trivial\n#guard_msgs in #print axioms ok\n"
            ),
            "LeanQbe/Claims/Core/BareAxioms.lean": (
                "section KeyDefinitions\nend KeyDefinitions\n"
                "theorem ok : True := trivial\n#print axioms ok\n"
            ),
        }
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {},
            "unlanded_denylist_in_status_table": [],
            "claims": [],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                readme="# Claims\n",
                manifest=manifest,
                lean_files=lean,
                headline_files={},
            )
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertTrue(any("401 lines (limit <= 400)" in e for e in errs))
            self.assertTrue(any("Core/ Claims file must not import ISA module" in e for e in errs))
            self.assertTrue(any("forbidden token 'sorry'" in e for e in errs))
            self.assertTrue(any("X64/ Claims file must not import Arm64" in e for e in errs))
            self.assertTrue(any("Arm64/ Claims file must not import X64" in e for e in errs))
            self.assertTrue(any("missing 'section KeyDefinitions'" in e for e in errs))
            self.assertTrue(any("missing '#guard_msgs in #print axioms'" in e for e in errs))

    def test_r50_p1_3_claims_dir_uses_full_import_parser_and_banned_tokens(self) -> None:
        hdr_tail = (
            "private @[simp] def okHelper : Nat := 1\n"
            "def note : String := s! \"{'\"'}\"\n"
            "section KeyDefinitions\nend KeyDefinitions\n"
            "#guard_msgs in #print axioms a\n"
        )
        clean_lean = {
            "LeanQbe/Claims/X64/CleanUnicode.lean": (
                "module\npublic import LeanQbe.T.Amd64.Helperα\n" + hdr_tail
            ),
        }
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {},
            "unlanded_denylist_in_status_table": [],
            "claims": [],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                readme="# Claims\n",
                manifest=manifest,
                lean_files=clean_lean,
                headline_files={},
            )
            self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=False), [])

        bad_cases: list[tuple[str, str, str]] = [
            (
                "LeanQbe/Claims/Core/PrivIsa.lean",
                "private import Kraken.X64.Semantics\n" + hdr_tail,
                "Core/ Claims file must not import ISA module 'Kraken.X64.Semantics'",
            ),
            (
                "LeanQbe/Claims/X64/MlCommentIsa.lean",
                "import\n  /- c -/\n  LeanQbe.T.Arm64.LratBytes\n" + hdr_tail,
                "X64/ Claims file must not import Arm64/AArch64 module 'LeanQbe.T.Arm64.LratBytes'",
            ),
            (
                "LeanQbe/Claims/Arm64/GuillIsa.lean",
                "import «Kraken».Amd64.Semantics\n" + hdr_tail,
                "Arm64/ Claims file must not import X64/Amd64 module 'Kraken.Amd64.Semantics'",
            ),
            (
                "LeanQbe/Claims/Core/UnicodeTruncIsa.lean",
                "module\nimport Helperα\nimport Kraken.X64.Semantics\n" + hdr_tail,
                "Core/ Claims file must not import ISA module 'Kraken.X64.Semantics'",
            ),
            (
                "LeanQbe/Claims/Core/ImpAll.lean",
                "import all LeanQbe.T.MainLemmas\n" + hdr_tail,
                "forbidden token 'import all LeanQbe.T.MainLemmas'",
            ),
            (
                "LeanQbe/Claims/Core/BadHeader.lean",
                "import Foo;\n" + hdr_tail,
                "header import parse error",
            ),
            (
                "LeanQbe/Claims/Core/BadSorryAx.lean",
                hdr_tail + "theorem a : False := sorryAx False false\n",
                "forbidden token 'sorryAx'",
            ),
            (
                "LeanQbe/Claims/Core/BadMkSorry.lean",
                hdr_tail + 'elab "s" : term => Lean.Meta.mkSorry (.const ``False []) false\n',
                "forbidden token 'mkSorry'",
            ),
            (
                "LeanQbe/Claims/Core/BadPlusNative.lean",
                hdr_tail + "theorem a : 1 = 1 := by decide +«native»\n",
                "forbidden token '+«native»'",
            ),
            (
                "LeanQbe/Claims/Core/BadNativeCfg.lean",
                hdr_tail + "theorem a : 1 = 1 := by\n  decide (config := {\n    kernel := false\n    native := Bool.true\n  })\n",
                "forbidden token 'native :='",
            ),
            (
                "LeanQbe/Claims/Core/BadElabAx.lean",
                hdr_tail + "def a := elabAxiom\n",
                "forbidden token 'elabAxiom'",
            ),
            (
                "LeanQbe/Claims/Core/BadMlAttr.lean",
                hdr_tail + "@[\n  implemented_by foo] def a := 1\n",
                "forbidden attribute",
            ),
            (
                "LeanQbe/Claims/Core/BadSInterp.lean",
                "def s := s! \"{'\"'}\"\ntheorem sneaky : False := by sorry\n" + hdr_tail,
                "forbidden token 'sorry'",
            ),
            (
                "LeanQbe/Claims/Core/BadPanicBrace.lean",
                'def a := panic! "{"\ntheorem sneaky : False := by sorry\n' + hdr_tail,
                "forbidden token 'sorry'",
            ),
            (
                "LeanQbe/Claims/Core/BadUnclosedStr.lean",
                'def a := "unclosed\n' + hdr_tail,
                "unterminated string literal at EOF",
            ),
            (
                "LeanQbe/Claims/Core/BadDecAnon.lean",
                hdr_tail + "theorem a : 1 + 1 = 2 := by decide (config := ⟨false, true, false, false⟩)\n",
                "forbidden token 'decide (config :='",
            ),
            (
                "LeanQbe/Claims/Core/BadDecMk.lean",
                hdr_tail + "theorem a : 1 + 1 = 2 := by decide (config := .mk false true false false)\n",
                "forbidden token 'decide (config :='",
            ),
            (
                "LeanQbe/Claims/Core/BadDecGuillCfg.lean",
                hdr_tail + "theorem a : 1 + 1 = 2 := by decide («config» := ⟨false, true, false, false⟩)\n",
                "forbidden token 'decide («config» :='",
            ),
            (
                "LeanQbe/Claims/Core/BadDecRevCfg.lean",
                hdr_tail + "theorem a : 1 + 1 = 2 := by decide +revert (config := ⟨false, true, false, false⟩)\n",
                "forbidden token 'decide +revert (config :='",
            ),
            (
                "LeanQbe/Claims/Core/BadDecMlCfg.lean",
                hdr_tail + "theorem a : 1 + 1 = 2 := by\n  decide\n    (config := ⟨false, true, false, false⟩)\n",
                "forbidden token 'decide (config :='",
            ),
            (
                "LeanQbe/Claims/Core/BadDecideCfgTy.lean",
                hdr_tail + "def c : DecideConfig := ⟨false, true, false, false⟩\n",
                "forbidden token 'DecideConfig'",
            ),
            (
                "LeanQbe/Claims/Core/BadGuillDecide.lean",
                hdr_tail + "theorem a : 1 = 1 := by «decide»\n",
                "forbidden token '«decide»'",
            ),
            (
                "LeanQbe/Claims/Core/BadEvalDecCore.lean",
                hdr_tail + "def f := evalDecideCore\n",
                "forbidden token 'evalDecideCore'",
            ),
            (
                "LeanQbe/Claims/Core/BadGuillNatBrace.lean",
                hdr_tail + "theorem a : 1 + 1 = 2 := by decide (config := { «native» := true })\n",
                "forbidden token '{ «native» :='",
            ),
            (
                "LeanQbe/Claims/Core/BadCmtNatBrace.lean",
                hdr_tail + "theorem a : 1 + 1 = 2 := by decide (config := { native /- c -/ := true })\n",
                "forbidden token '{ native :='",
            ),
        ]
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                readme="# Claims\n",
                manifest=manifest,
                lean_files={rel: src for rel, src, _ in bad_cases},
                headline_files={},
            )
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            for rel, _, needle in bad_cases:
                with self.subTest(rel=rel):
                    self.assertTrue(
                        any(rel in e and needle in e for e in errs),
                        (rel, needle, errs),
                    )

        # Benign `panic! "{"` + benign `decide (config = 0)` + `println! "{'"'}"` stay clean.
        clean_r51 = {
            "LeanQbe/Claims/Core/CleanR51.lean": (
                "module\n"
                'def ok1 := panic! "{" ++ "hidden"\n'
                'def ok2 := println! "{\'\"\'}" ++ "hidden"\n'
                "def ok3 (config : Nat) : Bool := decide (config = 0)\n"
                + hdr_tail
            )
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                readme="# Claims\n",
                manifest=manifest,
                lean_files=clean_r51,
                headline_files={},
            )
            self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=False), [])

    def test_r52_p0_1_p0_2_claims_nested_decide_and_interp_macros(self) -> None:
        hdr_tail = "\nsection KeyDefinitions\nend KeyDefinitions\n#guard_msgs in #print axioms a\n"
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {"sample_src": "LeanQbe/T/*.lean"},
            "unlanded_denylist_in_status_table": [],
            "claims": [],
        }
        bad_cases = [
            (
                "LeanQbe/Claims/Core/BadDecNest.lean",
                hdr_tail + "theorem a : 1 + 1 = 2 := by decide (kernel := ((false))) (config := ⟨false, true, false, false⟩)\n",
                "forbidden token 'decide (kernel := ((false))) (config :='",
            ),
            (
                "LeanQbe/Claims/Core/BadDecGuillP.lean",
                hdr_tail + "theorem a : 1 + 1 = 2 := by decide (kernel := let «)» := false; «)») (config := .mk false true false false)\n",
                "forbidden token 'decide (kernel := let «)» := false; «)») (config :='",
            ),
            (
                "LeanQbe/Claims/Core/BadDbgTrace.lean",
                'def a := dbg_trace "{\n  by native_decide\n  0}"\n0\n' + hdr_tail,
                "forbidden token 'native_decide'",
            ),
            (
                "LeanQbe/Claims/Core/BadThrowErrAt.lean",
                'def f s := throwErrorAt s "{let _ := "x"; by sorry}"\n' + hdr_tail,
                "forbidden token 'sorry'",
            ),
            (
                "LeanQbe/Claims/Core/BadTraceCls.lean",
                'def f := trace[Meta] "{let _ := "x"; by admit}"\n' + hdr_tail,
                "forbidden token 'admit'",
            ),
            (
                "LeanQbe/Claims/Core/BadCustomInterp.lean",
                'def f := custom_fmt "{by native_decide}"\n' + hdr_tail,
                "forbidden token 'native_decide'",
            ),
            (
                "LeanQbe/Claims/Core/BadSplitBrace.lean",
                'def x := "{"\ntheorem sneaky : False := by sorry\ndef y := "}"\n' + hdr_tail,
                "forbidden token 'sorry'",
            ),
        ]
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                readme="# Claims\n",
                manifest=manifest,
                lean_files={rel: src for rel, src, _ in bad_cases},
                headline_files={},
            )
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            for rel, _, needle in bad_cases:
                with self.subTest(rel=rel):
                    self.assertTrue(any(rel in e and needle in e for e in errs), (rel, needle, errs))

        clean_r52 = {
            "LeanQbe/Claims/Core/CleanR52.lean": (
                "module\n"
                'def ok1 := Lean.throwError "{" ++ "hidden"\n'
                'def ok2 := ["{", "hello", "}"]\n'
                'def ok2b := "sorry"\n'
                'def ok3 := dbg_trace "{\'\"\'}"\n0\n'
                "def ok4 : Bool := decide (kernel := ((true)))\n"
                + hdr_tail
            )
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                readme="# Claims\n",
                manifest=manifest,
                lean_files=clean_r52,
                headline_files={},
            )
            self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=False), [])

    def test_verify_headlines_rejects_empty_headlines_file_on_std3_and_attest_obs(self) -> None:
        manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {"sample_src": "LeanQbe/T/*.lean"},
            "unlanded_denylist_in_status_table": [],
            "claims": [
                {
                    "id": "no_hl",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "LeanQbe/T/Sample.lean",
                    "module": "LeanQbe.T.Sample",
                    "theorems": ["direct_host"],
                    "layout": "n/a",
                    "axioms": "std3",
                    "headlines_file": "",
                },
                {
                    "id": "no_hl_t1",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "tier1/Tier1/Demo.lean",
                    "module": "Tier1.Demo",
                    "theorems": ["demo_obs"],
                    "layout": "n/a",
                    "axioms": "attest_obs",
                    "headlines_file": "",
                },
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(Path(td), manifest=manifest)
            _write(root / "tier1" / "Tier1" / "Demo.lean", "public theorem demo_obs : True := trivial\n")
            errs = crc.run_checks(root, fast=False, verify_headlines=True)
            self.assertTrue(any("std3 claim has empty 'headlines_file'" in e for e in errs), errs)
            self.assertTrue(
                any("attest_obs claim has empty 'headlines_file'" in e for e in errs), errs
            )

    def test_is_tier0_claim_module_and_file_module_agreement_guard(self) -> None:
        # P0-4a + P2-2: `is_tier0_claim_module` checks BOTH `mod` and `rel_file`, including Claims & Main*.
        self.assertTrue(crc.is_tier0_claim_module("Tier1.Fake", "LeanQbe/Claims/X64/Foo.lean"))
        self.assertTrue(crc.is_tier0_claim_module("Tier1.Fake", "./LeanQbe/Claims/X64/Foo.lean"))
        self.assertTrue(crc.is_tier0_claim_module("Tier1.Fake", "tier1/../LeanQbe/T/Sample.lean"))
        self.assertTrue(crc.is_tier0_claim_module("Claims.X64.Foo", "tier1/Demo.lean"))
        self.assertTrue(crc.is_tier0_claim_module("Tier1.Fake", "Claims/X64/Foo.lean"))
        self.assertTrue(crc.is_tier0_claim_module("MainCustom", "tier1/Demo.lean"))
        self.assertTrue(crc.is_tier0_claim_module("Tier1.Fake", "MainCustom.lean"))
        self.assertFalse(crc.is_tier0_claim_module("Tier1.Demo", "tier1/Tier1/Demo.lean"))

        # Split-brain `file` (`LeanQbe/Claims/...`) + `module` (`Tier1.Fake`) with `attest_obs` fails closed.
        lean = {
            "LeanQbe/Claims/X64/Foo.lean": (
                "section KeyDefinitions\nend KeyDefinitions\n"
                "public theorem foo_thm : True := trivial\n"
                "#guard_msgs in #print axioms foo_thm\n"
            ),
            "tier1/Tier1/SubPkgDemo.lean": "public theorem sub_thm : True := trivial\n",
        }
        headlines = {
            "scripts/headlines.d/tier1/sub.txt": (
                "GROUP t1 TIER1_ATTEST_OBS\nTier1.SubPkgDemo sub_thm\n"
            )
        }
        bad_manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {},
            "unlanded_denylist_in_status_table": [],
            "claims": [
                {
                    "id": "r49_split_brain",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "LeanQbe/Claims/X64/Foo.lean",
                    "module": "Tier1.Fake",
                    "theorems": ["foo_thm"],
                    "layout": "n/a",
                    "axioms": "attest_obs",
                    "headlines_file": "scripts/headlines.d/tier1/sub.txt",
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                readme="# Ok\n",
                manifest=bad_manifest,
                lean_files=lean,
                headline_files=headlines,
            )
            fast_errs = crc.run_checks(root, fast=True, verify_headlines=False)
            hl_errs = crc.run_checks(root, fast=False, verify_headlines=True)
            for errs in (fast_errs, hl_errs):
                self.assertTrue(
                    any("forbidden on Tier-0 module 'LeanQbe.Claims.X64.Foo'" in e for e in errs),
                    errs,
                )
                self.assertTrue(any("does not match file" in e for e in errs), errs)

        # Legitimate Tier-1 subpackage path `tier1/Tier1/SubPkgDemo.lean` -> `Tier1.SubPkgDemo` passes.
        good_manifest = {
            "readme": "LeanQbe-README.md",
            "counts": {},
            "unlanded_denylist_in_status_table": [],
            "claims": [
                {
                    "id": "tier1_subpkg_ok",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "tier1/Tier1/SubPkgDemo.lean",
                    "module": "Tier1.SubPkgDemo",
                    "theorems": ["sub_thm"],
                    "layout": "n/a",
                    "axioms": "attest_obs",
                    "headlines_file": "scripts/headlines.d/tier1/sub.txt",
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                readme="# Ok\n",
                manifest=good_manifest,
                lean_files=lean,
                headline_files=headlines,
            )
            self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=True), [])

    def test_verify_headlines_detects_missing_entry_and_cli_exit_codes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                headline_files={
                    "scripts/headlines.d/sample.txt": "LeanQbe.T.Sample LeanQbe.T.Sample.sample_arbitrary\n"
                },
            )
            errs = crc.run_checks(root, fast=False, verify_headlines=True)
            self.assertEqual(len(errs), 1)
            self.assertIn("direct_host", errs[0])

            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "check_readme_claims.py"),
                    "--root",
                    str(root),
                    "--fast",
                    "--verify-headlines",
                ],
                capture_output=True,
                text=True,
                timeout=15,
            )
            self.assertEqual(proc.returncode, 1)
            self.assertIn("direct_host", proc.stderr)

    def test_claim_levels_only_accept_qbe_and_assembly(self) -> None:
        base_claim = {
            "id": "lvl_test",
            "workstream": "Sample",
            "status": "landed",
            "file": "LeanQbe/T/Sample.lean",
            "module": "LeanQbe.T.Sample",
            "theorems": ["LeanQbe.T.Sample.direct_host"],
            "layout": "arbitrary_host",
            "forbid_hypotheses": ["ModuleOk"],
            "axioms": "std3",
            "headlines_file": "scripts/headlines.d/sample.txt",
            "arch": "core",
            "verdicts": ["ok"],
            "witness": "none",
        }
        for valid_lvl in ("QBE", "Assembly"):
            manifest = {
                "schema_version": 2,
                "readme": "LeanQbe-README.md",
                "counts": {"sample_src": "LeanQbe/T/*.lean"},
                "unlanded_denylist_in_status_table": [],
                "claims": [{**base_claim, "level": valid_lvl}],
            }
            with tempfile.TemporaryDirectory() as td:
                root = _make_sample_repo(Path(td), manifest=manifest)
                self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=True), [])

        for bad_lvl in ("L0", "L1", "L2", "L3", "L4", "L5", "IR"):
            manifest = {
                "schema_version": 2,
                "readme": "LeanQbe-README.md",
                "counts": {"sample_src": "LeanQbe/T/*.lean"},
                "unlanded_denylist_in_status_table": [],
                "claims": [{**base_claim, "level": bad_lvl}],
            }
            with tempfile.TemporaryDirectory() as td:
                root = _make_sample_repo(Path(td), manifest=manifest)
                errs = crc.run_checks(root, fast=True, verify_headlines=False)
                self.assertTrue(
                    any("invalid or missing 'level'" in e for e in errs),
                    f"expected rejection for level={bad_lvl!r}, got {errs}",
                )


class TestCompactSchemaDefaultsAndSync(unittest.TestCase):
    def test_schema_defaults_and_relative_theorems_pass(self) -> None:
        lean = {
            "LeanQbe/Claims/X64/Demo.lean": (
                "section KeyDefinitions\n"
                "end KeyDefinitions\n"
                "theorem demo_thm (host : T.mach.Host) : T.FnSpec host \"f\" env 0 0 := by exact h\n"
                "#guard_msgs in #print axioms demo_thm\n"
            )
        }
        headlines = {
            "scripts/headlines.d/claims/x64/Demo.txt": (
                "LeanQbe.Claims.X64.Demo LeanQbe.Claims.X64.Demo.demo_thm\n"
            )
        }
        manifest = {
            "schema_version": 2,
            "readme": "LeanQbe-README.md",
            "counts": {},
            "unlanded_denylist_in_status_table": [],
            "claims": [
                {
                    "id": "demo_compact",
                    "workstream": "Demo",
                    "status": "landed",
                    "file": "LeanQbe/Claims/X64/Demo.lean",
                    "theorems": ["demo_thm"],
                    "layout": "arbitrary_host",
                    "level": "Assembly",
                    "arch": "x64",
                    "verdicts": ["ok"],
                    "witness": "none",
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td),
                readme="# Demo\n",
                manifest=manifest,
                lean_files=lean,
                headline_files=headlines,
            )
            self.assertEqual(crc.run_checks(root, fast=True, verify_headlines=True), [])

    def test_default_forbid_hypotheses_rejects_module_ok(self) -> None:
        lean = {
            "LeanQbe/T/Sample.lean": (
                "theorem bad_modok (hm : ModuleOk G m) (host : T.mach.Host) : "
                "T.FnSpec host \"f\" env 0 0 := by exact h\n"
            )
        }
        manifest = {
            "schema_version": 2,
            "readme": "LeanQbe-README.md",
            "counts": {},
            "unlanded_denylist_in_status_table": [],
            "claims": [
                {
                    "id": "modok_default",
                    "workstream": "Sample",
                    "status": "landed",
                    "file": "LeanQbe/T/Sample.lean",
                    "theorems": ["bad_modok"],
                    "layout": "arbitrary_host",
                    "headlines_file": "scripts/headlines.d/sample.txt",
                    "level": "Assembly",
                    "arch": "core",
                    "verdicts": ["ok"],
                    "witness": "none",
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_sample_repo(
                Path(td), readme="# Demo\n", manifest=manifest, lean_files=lean
            )
            errs = crc.run_checks(root, fast=True, verify_headlines=False)
            self.assertTrue(any("forbidden hypothesis 'ModuleOk'" in e for e in errs), errs)

    def test_compact_claim_strips_defaults_and_prefixes(self) -> None:
        raw = {
            "id": "c1",
            "file": "LeanQbe/Claims/Arm64/Demo.lean",
            "module": "LeanQbe.Claims.Arm64.Demo",
            "theorems": ["LeanQbe.Claims.Arm64.Demo.thm1", "Other.Ns.thm2"],
            "axioms": "std3",
            "forbid_hypotheses": ["ModuleOk"],
            "headlines_file": "scripts/headlines.d/claims/arm64/Demo.txt",
        }
        comp = crc.compact_claim(raw)
        self.assertNotIn("module", comp)
        self.assertNotIn("axioms", comp)
        self.assertNotIn("forbid_hypotheses", comp)
        self.assertNotIn("headlines_file", comp)
        self.assertEqual(comp["theorems"], ["thm1", "Other.Ns.thm2"])

    def test_check_sync_flags_stale_and_invalid_base_commit(self) -> None:
        manifest, _, load_errs = crc.load_manifest(REPO_ROOT)
        self.assertEqual(load_errs, [])
        # Repo's recorded base_commit must remain a valid ancestor of HEAD (without flaking
        # every 50 unrelated commits in unit tests).
        self.assertEqual(
            crc.check_manifest_sync(REPO_ROOT, manifest, max_behind=10**9), []
        )

        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_sample_repo(Path(tmp))
            git_env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            subprocess.run(["git", "add", "."], cwd=repo, check=True)
            subprocess.run(
                ["git", "commit", "-q", "-m", "c0"], cwd=repo, env=git_env, check=True
            )
            c0 = subprocess.check_output(
                ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
            ).strip()

            # Create a non-ancestor side commit to test ancestry enforcement.
            subprocess.run(["git", "checkout", "-q", "-b", "side"], cwd=repo, check=True)
            _write(repo / "side.txt", "side\n")
            subprocess.run(["git", "add", "side.txt"], cwd=repo, check=True)
            subprocess.run(
                ["git", "commit", "-q", "-m", "side"], cwd=repo, env=git_env, check=True
            )
            side_sha = subprocess.check_output(
                ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
            ).strip()

            subprocess.run(["git", "checkout", "-q", "-"], cwd=repo, check=True)
            for idx in (1, 2):
                _write(repo / f"step{idx}.txt", f"{idx}\n")
                subprocess.run(["git", "add", f"step{idx}.txt"], cwd=repo, check=True)
                subprocess.run(
                    ["git", "commit", "-q", "-m", f"c{idx}"],
                    cwd=repo,
                    env=git_env,
                    check=True,
                )
            head_sha = subprocess.check_output(
                ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
            ).strip()

            meta_path = repo / crc.CLAIMS_META_REL_PATH
            meta = json.loads(meta_path.read_text(encoding="utf-8"))
            meta["base_commit"] = head_sha
            meta_path.write_text(json.dumps(meta) + "\n", encoding="utf-8")
            self.assertEqual(
                crc.run_checks(
                    repo, fast=False, verify_headlines=False, check_sync=True, max_behind=1
                ),
                [],
            )

            meta["base_commit"] = c0
            meta_path.write_text(json.dumps(meta) + "\n", encoding="utf-8")
            stale_errs = crc.run_checks(
                repo, fast=False, verify_headlines=False, check_sync=True, max_behind=1
            )
            self.assertTrue(any("stale base_commit" in e for e in stale_errs), stale_errs)

            non_anc_errs = crc.check_manifest_sync(repo, {"base_commit": side_sha})
            self.assertTrue(any("not an ancestor" in e for e in non_anc_errs), non_anc_errs)

        bad_errs = crc.check_manifest_sync(REPO_ROOT, {"base_commit": "000000000000"})
        self.assertTrue(any("not a valid commit" in e for e in bad_errs), bad_errs)

    def test_docs_links_and_file_uri_guard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_sample_repo(Path(tmp))
            good_doc = repo / "docs" / "reports" / "good.md"
            _write(
                good_doc,
                "# Good\nSee [Sample](../../LeanQbe/T/Sample.lean) and [ok](https://example.com).\n"
                "Inline `file:///ignored/in/code` is ignored.\n",
            )
            self.assertEqual(crc.run_checks(repo, fast=True, verify_headlines=False), [])

            broken_doc = repo / "docs" / "reports" / "broken.md"
            _write(broken_doc, "Missing [target](../../scripts/nope.py).\n")
            errs = crc.run_checks(repo, fast=True, verify_headlines=False)
            self.assertTrue(
                any("docs/reports/broken.md:1: broken relative link" in e for e in errs),
                errs,
            )
            broken_doc.unlink()

            file_doc = repo / "docs" / "reports" / "stale_uri.md"
            _write(file_doc, "Tool: [tool](file:///tmp/wt/tool.py) and <file:///tmp/raw>.\n")
            errs = crc.run_checks(repo, fast=True, verify_headlines=False)
            self.assertTrue(
                any("docs/reports/stale_uri.md:1: forbidden local file:// URI" in e for e in errs),
                errs,
            )
            file_doc.unlink()

            # Bare file:// URI outside markdown link syntax must also be rejected in README.
            readme_path = repo / "LeanQbe-README.md"
            readme_path.write_text(
                readme_path.read_text(encoding="utf-8") + "\nSee file:///local/wt/foo.md\n",
                encoding="utf-8",
            )
            errs = crc.run_checks(repo, fast=True, verify_headlines=False)
            self.assertTrue(
                any("LeanQbe-README.md:" in e and "forbidden local file:// URI" in e for e in errs),
                errs,
            )

    def test_repo_wide_markdown_links_and_gitignore_scope(self) -> None:
        git_env = {
            "GIT_AUTHOR_NAME": "Test",
            "GIT_COMMITTER_NAME": "Test",
            "GIT_AUTHOR_EMAIL": "test@example.com",
            "GIT_COMMITTER_EMAIL": "test@example.com",
        }
        with tempfile.TemporaryDirectory() as tmp:
            # 1. Non-git fallback (`os.walk`): catches md files outside `docs/`, skips `.lake/`.
            repo = _make_sample_repo(Path(tmp))
            bench_md = repo / "bench" / "notes.md"
            _write(bench_md, "See [missing](../nope.md).\n")
            _write(repo / ".lake" / "ignored_by_walk.md", "file:///should/be/skipped.md\n")
            errs = crc.run_checks(repo, fast=True, verify_headlines=False)
            self.assertTrue(
                any("bench/notes.md:1: broken relative link" in e for e in errs),
                errs,
            )
            self.assertFalse(any("ignored_by_walk.md" in e for e in errs), errs)

            # Fix bench_md and switch to git-tracked discovery.
            _write(bench_md, "See [Sample](../LeanQbe/T/Sample.lean).\n")
            _write(repo / ".gitignore", ".lake/\nignored_*.md\n")
            subprocess.run(["git", "init", "-q"], cwd=repo, env=git_env, check=True)
            subprocess.run(["git", "add", "-A"], cwd=repo, env=git_env, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, env=git_env, check=True)

            _write(repo / "ignored_notes.md", "Broken [x](missing.md) file:///tmp/bad\n")
            guide_md = repo / "tools" / "guide.md"
            _write(guide_md, "Tracked bad [x](missing_target.py)\n")
            subprocess.run(["git", "add", "tools/guide.md"], cwd=repo, env=git_env, check=True)

            errs_git = crc.run_checks(repo, fast=True, verify_headlines=False)
            self.assertTrue(
                any("tools/guide.md:1: broken relative link" in e for e in errs_git),
                errs_git,
            )
            self.assertFalse(any("ignored_notes.md" in e for e in errs_git), errs_git)

            # Untracked, un-ignored `.md` files are also scanned via `--others --exclude-standard`.
            _write(guide_md, "Tracked [Sample](../LeanQbe/T/Sample.lean)\n")
            untracked_md = repo / "examples" / "untracked.md"
            _write(untracked_md, "See file:///local/path.txt\n")
            errs_untracked = crc.run_checks(repo, fast=True, verify_headlines=False)
            self.assertTrue(
                any("examples/untracked.md:1: forbidden local file:// URI" in e for e in errs_untracked),
                errs_untracked,
            )
            untracked_md.unlink()
            self.assertEqual(crc.run_checks(repo, fast=True, verify_headlines=False), [])

    def test_check_stale_tcb_doc_claims(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            doc = root / "LeanQbe-README.md"
            _write(
                doc,
                "All solver backends route via LeanQbe.Attest (zero `libkissat_qbe.so`, and zero\n"
                "  `_leanqbe.bv_solve.ax` axioms).\n",
            )
            self.assertEqual(crc.check_stale_tcb_doc_claims(root, [doc]), [])

            _write(
                doc,
                "Plain `bv_decide_qbe` loads `libkissat_qbe.so` and mints `_leanqbe.bv_solve.ax`.\n",
            )
            errs = crc.check_stale_tcb_doc_claims(root, [doc])
            self.assertEqual(len(errs), 2, errs)
            self.assertTrue(any("libkissat_qbe.so" in e for e in errs), errs)
            self.assertTrue(any("_leanqbe.bv_solve.ax" in e for e in errs), errs)

            # Adversarial R201-P2-1 checks: `0#64` bitvec literal and comma-separated `no` must
            # NOT suppress affirmative mentions of retired TCB paths.
            _write(
                doc,
                "Returns 0#64 on unknown and mints `_leanqbe.bv_solve.ax`.\n"
                "Has no FFI hook, loads `libkissat_qbe.so`.\n",
            )
            errs_adv = crc.check_stale_tcb_doc_claims(root, [doc])
            self.assertEqual(len(errs_adv), 2, errs_adv)
            self.assertTrue(any("_leanqbe.bv_solve.ax" in e for e in errs_adv), errs_adv)
            self.assertTrue(any("libkissat_qbe.so" in e for e in errs_adv), errs_adv)

            # Adversarial R202-P2-1 checks: table pipes, bullet items, and paragraph breaks
            # must NOT carry negation into affirmative mentions.
            _write(
                doc,
                "| no | uses `libkissat_qbe.so` |\n"
                "- zero axioms\n"
                "- loads `libkissat_qbe.so`\n"
                "No FFI\n\n"
                "Uses `_leanqbe.bv_solve.ax`\n",
            )
            errs_md = crc.check_stale_tcb_doc_claims(root, [doc])
            self.assertEqual(len(errs_md), 3, errs_md)

    def test_check_manifest_stack_bounds(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write(
                root / "LeanQbe" / "Claims" / "X64" / "Sample.lean",
                "module\n"
                "theorem sample_x64_bound_eq : cert.bound \"f\" = 2072 := rfl\n",
            )
            ok_claims = [
                {
                    "id": "sample_x64_bounds",
                    "file": "LeanQbe/Claims/X64/Sample.lean",
                    "verdicts": ["sig_legality", "stack_bound_2072"],
                }
            ]
            self.assertEqual(crc.check_manifest_stack_bounds(root, ok_claims), [])

            stale_claims = [
                {
                    "id": "sample_x64_bounds",
                    "file": "LeanQbe/Claims/X64/Sample.lean",
                    "verdicts": ["sig_legality", "stack_bound_2120"],
                }
            ]
            errs = crc.check_manifest_stack_bounds(root, stale_claims)
            self.assertEqual(len(errs), 1, errs)
            self.assertIn("stack_bound_2120", errs[0])
            self.assertIn("2072", errs[0])

    def test_r207_bounds_le_extraction_and_manifest_drift(self) -> None:
        """R207-P1-2: `_CLAIMS_BOUNDS_LE_THEOREM_RE` matches `fun p => Nat.ble p.2 N`."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write(
                root / "LeanQbe" / "Claims" / "X64" / "LcnfRuntimeCore.lean",
                "module\n"
                "theorem rtC0CoreCert_bounds_len : rtC0CoreCert.bounds.length = 80 := rfl\n"
                "theorem rtC0CoreCert_bounds_le : rtC0CoreCert.bounds.all "
                "(fun p => Nat.ble p.2 328) = true := rfl\n",
            )
            _write(
                root / "LeanQbe" / "Claims" / "Arm64" / "LcnfRuntimeCore.lean",
                "module\n"
                "theorem rtC0CoreArm64Cert_bounds_le :\n"
                "    rtC0CoreArm64Cert.bounds.all (fun p => Nat.ble p.2 272) = true := rfl\n",
            )
            _write(
                root / "LeanQbe" / "Claims" / "X64" / "BitblastArisca.lean",
                "module\n"
                "theorem ba_x64_bounds_le : ALinked.baCert.bounds.all "
                "(fun p => Nat.ble p.2 32768) = true := rfl\n",
            )
            _write(
                root / "LeanQbe" / "Claims" / "Arm64" / "BitblastArisca.lean",
                "module\n"
                "theorem ba_arm64_bounds_le : ALinked.baCert.bounds.all "
                "(fun p => Nat.ble p.2 32768) = true := rfl\n",
            )

            extracted = crc._extract_claims_stack_bounds(root)
            self.assertEqual(extracted[("X64", "LcnfRuntimeCore")], 328)
            self.assertEqual(extracted[("Arm64", "LcnfRuntimeCore")], 272)
            self.assertEqual(extracted[("X64", "BitblastArisca")], 32768)
            self.assertEqual(extracted[("Arm64", "BitblastArisca")], 32768)

            ok_claims = [
                {
                    "id": "lcnf_rt_c0_x64_bounds",
                    "file": "LeanQbe/Claims/X64/LcnfRuntimeCore.lean",
                    "verdicts": ["stack_bound_328"],
                },
                {
                    "id": "lcnf_rt_c0_arm64_bounds",
                    "file": "LeanQbe/Claims/Arm64/LcnfRuntimeCore.lean",
                    "verdicts": ["stack_bound_272"],
                },
            ]
            self.assertEqual(crc.check_manifest_stack_bounds(root, ok_claims), [])

            # Mutating `stack_bound_328` -> `stack_bound_312` MUST fail.
            bad_claims = [
                {
                    "id": "lcnf_rt_c0_x64_bounds",
                    "file": "LeanQbe/Claims/X64/LcnfRuntimeCore.lean",
                    "verdicts": ["stack_bound_312"],
                }
            ]
            errs = crc.check_manifest_stack_bounds(root, bad_claims)
            self.assertEqual(len(errs), 1, errs)
            self.assertIn("stack_bound_312", errs[0])
            self.assertIn("328", errs[0])

        # Verify live repo Claims/ extraction for LcnfRuntimeCore & BitblastArisca.
        live_bounds = crc._extract_claims_stack_bounds(REPO_ROOT)
        self.assertEqual(live_bounds.get(("X64", "LcnfRuntimeCore")), 328)
        self.assertEqual(live_bounds.get(("Arm64", "LcnfRuntimeCore")), 272)
        self.assertEqual(live_bounds.get(("X64", "BitblastArisca")), 32768)
        self.assertEqual(live_bounds.get(("Arm64", "BitblastArisca")), 32768)

    def test_r207_dual_specs_and_le_stack_bounds_drift(self) -> None:
        """R207-P2-1: extended `dual_specs` + `≤` dual stack bounds enforce doc parity."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pairs = {
                "LcnfRuntimeCore": (
                    "theorem rtC0CoreCert_bounds_le : c.bounds.all (fun p => Nat.ble p.2 328) = true := rfl\n",
                    "theorem rtC0CoreArm64Cert_bounds_le : c.bounds.all (fun p => Nat.ble p.2 272) = true := rfl\n",
                ),
                "AigerWitness": (
                    'theorem wit_x64_bound_eq : c.bound "f" = 192 := rfl\n',
                    'theorem wit_arm64_bound_eq : c.bound "f" = 192 := rfl\n',
                ),
                "AigerBmc": (
                    'theorem bmc_x64_bound_eq : c.bound "f" = 2104 := rfl\n',
                    'theorem bmc_arm64_bound_eq : c.bound "f" = 1936 := rfl\n',
                ),
                "CecFrontDoor": (
                    'theorem cecFd_x64_bound_eq : c.bound "f" = 2120 := rfl\n',
                    'theorem cecFd_arm64_bound_eq : c.bound "f" = 2016 := rfl\n',
                ),
                "CecFrontDoor19": (
                    'theorem cecFd19_x64_bound_eq : c.bound "f" = 2120 := rfl\n',
                    'theorem cecFd19_arm64_bound_eq : c.bound "f" = 1952 := rfl\n',
                ),
                "CecHybrid": (
                    'theorem cecHyb_x64_bound_eq : c.bound "f" = 31120 := rfl\n',
                    'theorem cecHyb_arm64_bound_eq : c.bound "f" = 31120 := rfl\n',
                ),
                "CecHybridGuest": (
                    'theorem cecHyb_x64_guest_bound_eq : c.bound "f" = 6352 := rfl\n',
                    'theorem cecHyb_arm64_guest_bound_eq : c.bound "f" = 5440 := rfl\n',
                ),
            }
            for stem, (x64_src, arm_src) in pairs.items():
                _write(root / "LeanQbe" / "Claims" / "X64" / f"{stem}.lean", f"module\n{x64_src}")
                _write(root / "LeanQbe" / "Claims" / "Arm64" / f"{stem}.lean", f"module\n{arm_src}")

            doc = root / "docs" / "details_and_claims.md"
            good_md = (
                "| **LCNF** | `80`-fn runtime (`≤ 328 B` / `≤ 272 B` stack) | "
                "[X64/LcnfRuntimeCore](../LeanQbe/Claims/X64/LcnfRuntimeCore.lean) |\n"
                "| **HWMCC (`AigerWitness` & `AigerBmc`)** | safety-witness checker (`192 B` / "
                "`192 B` stack) and bounded model checker (`2,104 B` / `1,936 B` stack) | |\n"
                "| **Front Doors (`CecFrontDoor` & `CecFrontDoor19`)** | `CecFrontDoor` "
                "(`2,120 B` / `2,016 B` stack) & `CecFrontDoor19` (`2,120 B` / `1,952 B` stack) | |\n"
                "| **Hybrid (`CecHybrid`, `CecHybridGuest`)** | Hybrid (`31,120 B` host stack) "
                "and `WasmGuest` (`6,352 B` / `5,440 B` guest stack) | |\n"
            )
            _write(doc, good_md)
            self.assertEqual(crc.check_readme_stack_bounds(root, doc, good_md), [])

            for label, old, new in (
                ("LcnfRuntimeCore", "`≤ 328 B` / `≤ 272 B` stack", "`≤ 312 B` / `≤ 272 B` stack"),
                ("AigerWitness", "`192 B` / `192 B` stack", "`200 B` / `192 B` stack"),
                ("AigerBmc", "`2,104 B` / `1,936 B` stack", "`2,104 B` / `1,900 B` stack"),
                ("CecFrontDoor", "`2,120 B` / `2,016 B` stack", "`2,120 B` / `2,000 B` stack"),
                ("CecFrontDoor19", "`2,120 B` / `1,952 B` stack", "`2,120 B` / `1,960 B` stack"),
                ("CecHybridGuest", "`6,352 B` / `5,440 B` guest stack", "`6,352 B` / `5,400 B` guest stack"),
            ):
                bad_md = good_md.replace(old, new, 1)
                errs = crc.check_readme_stack_bounds(root, doc, bad_md)
                self.assertEqual(len(errs), 1, (label, errs))
                self.assertIn(label, errs[0])

    def test_r208_remaining_claims_bounds_wrapped_docs_and_manifest_notes(self) -> None:
        """R208-P1-2 & R208-P2-1: 5 remaining Claims bound modules, WasmGuest dead-branch fix,
        wrapped dual bounds, BitblastArisca/Bitblast `≤` single bounds, and ByteSem note checks."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pairs = {
                "Arisca": (
                    'theorem ariscaX64_entry_bound : c.bound "f" = 784 := rfl\n',
                    'theorem ariscaArm64_entry_bound : c.bound "f" = 688 := rfl\n',
                ),
                "AriscaWasm": (
                    'theorem ariscaX64WasmFull_bytes_bound_le :\n'
                    '    c.bound "f" ≤ 32768 := rfl\n'
                    'theorem ariscaX64WasmGuest_stack_bound :\n'
                    '    g.bound "g" = 6352 := rfl\n',
                    'theorem ariscaArm64WasmFull_bytes_bound_le :\n'
                    '    c.bound "f" ≤ 32768 := rfl\n'
                    'theorem ariscaArm64WasmGuest_stack_bound :\n'
                    '    g.bound "g" = 5440 := rfl\n',
                ),
                "Bitblast": (
                    'theorem kb_x64_bound_le : c.bound "f" ≤ 2048 := rfl\n',
                    'theorem kb_arm64_bound_le : c.bound "f" ≤ 2048 := rfl\n',
                ),
                "BitblastArisca": (
                    "theorem ba_x64_bounds_le : c.bounds.all (fun p => Nat.ble p.2 32768) = true := rfl\n",
                    "theorem ba_arm64_bounds_le : c.bounds.all (fun p => Nat.ble p.2 32768) = true := rfl\n",
                ),
                "WasmSfi": (
                    'theorem x64WasmCert_bound_le : c.bound "f" ≤ 2048 := rfl\n',
                    'theorem armWasmCert_bound_le : c.bound "f" ≤ 2048 := rfl\n',
                ),
                "WasmSfiBulk": (
                    'theorem x64BulkCert_bound_le : c.bound "f" ≤ 2048 := rfl\n',
                    'theorem armBulkCert_bound_le : c.bound "f" ≤ 2048 := rfl\n',
                ),
                "VibesatClosed": (
                    "public theorem vibesatX64GuestBound_def : vibesatX64GuestBound = 1048 := rfl\n",
                    "public theorem vibesatArm64GuestBound_def : vibesatArm64GuestBound = 864 := rfl\n",
                ),
                "CecFrontDoor": (
                    'theorem cecFd_x64_bound_eq : c.bound "f" = 2120 := rfl\n',
                    'theorem cecFd_arm64_bound_eq : c.bound "f" = 2016 := rfl\n',
                ),
                "CecFrontDoor19": (
                    'theorem cecFd19_x64_bound_eq : c.bound "f" = 2120 := rfl\n',
                    'theorem cecFd19_arm64_bound_eq : c.bound "f" = 1952 := rfl\n',
                ),
                "CecHybridGuest": (
                    'theorem cecHyb_x64_guest_bound_eq : c.bound "f" = 6352 := rfl\n',
                    'theorem cecHyb_arm64_guest_bound_eq : c.bound "f" = 5440 := rfl\n',
                ),
                "AigerWitness": (
                    'theorem wit_x64_bound_eq : c.bound "f" = 192 := rfl\n',
                    'theorem wit_arm64_bound_eq : c.bound "f" = 192 := rfl\n',
                ),
                "AigerBmc": (
                    'theorem bmc_x64_bound_eq : c.bound "f" = 2104 := rfl\n',
                    'theorem bmc_arm64_bound_eq : c.bound "f" = 1936 := rfl\n',
                ),
                "LcnfRuntimeCore": (
                    "theorem rtC0CoreCert_bounds_le : c.bounds.all (fun p => Nat.ble p.2 328) = true := rfl\n",
                    "theorem rtC0CoreArm64Cert_bounds_le : c.bounds.all (fun p => Nat.ble p.2 272) = true := rfl\n",
                ),
            }
            for stem, (x64_src, arm_src) in pairs.items():
                _write(root / "LeanQbe" / "Claims" / "X64" / f"{stem}.lean", f"module\n{x64_src}")
                _write(root / "LeanQbe" / "Claims" / "Arm64" / f"{stem}.lean", f"module\n{arm_src}")

            bounds, le_only, le_bounds = crc._extract_claims_stack_bounds_detailed(root)
            self.assertEqual(bounds[("X64", "AriscaWasm")], 6352)
            self.assertEqual(bounds[("Arm64", "AriscaWasm")], 5440)
            self.assertEqual(le_bounds[("X64", "AriscaWasm")], 32768)
            self.assertEqual(bounds[("X64", "Bitblast")], 2048)
            self.assertEqual(bounds[("Arm64", "Bitblast")], 2048)
            self.assertEqual(bounds[("X64", "WasmSfi")], 2048)
            self.assertEqual(bounds[("X64", "WasmSfiBulk")], 2048)
            self.assertEqual(bounds[("X64", "VibesatClosed")], 1048)
            self.assertEqual(bounds[("Arm64", "VibesatClosed")], 864)
            self.assertIn(("X64", "Bitblast"), le_only)
            self.assertIn(("X64", "BitblastArisca"), le_only)

            # Manifest notes check catches ByteSem/Arisca under-claims (`704 B`, `672 B`).
            ok_manifest = [
                {
                    "id": "arisca_x64v2_native",
                    "file": "LeanQbe/Claims/X64/ByteSem.lean",
                    "notes": "Closed ARiSCA Realization (abiClean checked, 784 B stack).",
                    "verdicts": ["20_accept_circuit"],
                },
                {
                    "id": "arisca_arm64v2_native",
                    "file": "LeanQbe/Claims/Arm64/ByteSem.lean",
                    "notes": "Closed ARiSCA Realization (abiClean checked, 688 B stack).",
                    "verdicts": ["20_accept_circuit"],
                },
            ]
            self.assertEqual(crc.check_manifest_stack_bounds(root, ok_manifest), [])

            bad_manifest = [
                {
                    "id": "arisca_x64v2_native",
                    "file": "LeanQbe/Claims/X64/ByteSem.lean",
                    "notes": "Closed ARiSCA Realization (abiClean checked, 704 B stack).",
                    "verdicts": ["20_accept_circuit"],
                },
                {
                    "id": "arisca_arm64v2_native",
                    "file": "LeanQbe/Claims/Arm64/ByteSem.lean",
                    "notes": "Closed ARiSCA Realization (abiClean checked, 672 B stack).",
                    "verdicts": ["20_accept_circuit"],
                },
            ]
            errs_m = crc.check_manifest_stack_bounds(root, bad_manifest)
            self.assertEqual(len(errs_m), 2, errs_m)
            self.assertIn("704 B stack", errs_m[0])
            self.assertIn("672 B stack", errs_m[1])

            # Wrapped bullets, WasmGuest-only line, and `≤` BitblastArisca/Bitblast single bounds.
            doc = root / "docs" / "details_and_claims.md"
            good_md = (
                "- **`baCert` (`Bitblast + ARiSCA`):**\n"
                "  [Claims/X64/BitblastArisca.lean](../LeanQbe/Claims/X64/BitblastArisca.lean) and\n"
                "  [Claims/Arm64/BitblastArisca.lean](../LeanQbe/Claims/Arm64/BitblastArisca.lean) link\n"
                "  host (`≤ 32,768 B` host stack) over any guest (`≤ 30,720 B` stack).\n"
                "- **Bitblast (`kbCert`):**\n"
                "  [Claims/X64/Bitblast.lean](../LeanQbe/Claims/X64/Bitblast.lean) proves\n"
                "  UNSAT soundness (`≤ 2,048 B` stack).\n"
                "- **Wasm-sandboxed ARiSCA host & materialized `WasmGuest`:**\n"
                "  [Claims/X64/AriscaWasm.lean](../LeanQbe/Claims/X64/AriscaWasm.lean) provides the\n"
                "  host wrapper (`≤ 32,768 B` stack) and `WasmGuest` certificate\n"
                "  (`6,352 B` x86-64 / `5,440 B` Arm64 guest stack).\n"
                "- `CecFrontDoor` (`2,120 B` / `2,016 B` stack) & `CecFrontDoor19` (`2,120 B` /\n"
                "  `1,952 B` stack): AIGER 1.9 front door.\n"
                "- C++20 `WasmGuest` (`6,352 B` / `5,440 B` guest stack) in standalone note.\n"
                "- `AigerWitness` (`192 B` / `192 B` stack) & `AigerBmc` (`2,104 B` /\n"
                "  `1,936 B` stack): HWMCC BMC.\n"
                "- **LCNF:**\n"
                "  [Claims/X64/LcnfRuntimeCore.lean](../LeanQbe/Claims/X64/LcnfRuntimeCore.lean)\n"
                "  pure-C0 runtime (`≤ 328 B` / `≤ 272 B` stack).\n"
            )
            _write(doc, good_md)
            self.assertEqual(crc.check_readme_stack_bounds(root, doc, good_md), [])

            for label, old, new in (
                ("BitblastArisca", "`≤ 32,768 B` host stack", "`≤ 32,000 B` host stack"),
                ("Bitblast", "`≤ 2,048 B` stack", "`≤ 2,000 B` stack"),
                ("AriscaWasm", "host wrapper (`≤ 32,768 B` stack)", "host wrapper (`≤ 32,000 B` stack)"),
                ("CecFrontDoor19", "`2,120 B` /\n  `1,952 B` stack", "`2,120 B` /\n  `1,960 B` stack"),
                ("CecHybridGuest", "C++20 `WasmGuest` (`6,352 B` / `5,440 B` guest stack)", "C++20 `WasmGuest` (`6,352 B` / `5,400 B` guest stack)"),
                ("AigerBmc", "`2,104 B` /\n  `1,936 B` stack", "`2,104 B` /\n  `1,900 B` stack"),
                ("LcnfRuntimeCore", "`≤ 328 B` / `≤ 272 B` stack", "`≤ 312 B` / `≤ 272 B` stack"),
            ):
                bad_md = good_md.replace(old, new, 1)
                errs = crc.check_readme_stack_bounds(root, doc, bad_md)
                self.assertTrue(errs, (label, old))
                self.assertTrue(any(label in e for e in errs), (label, errs))

        # Live repo extraction check for all 5 newly covered Claims modules.
        live = crc._extract_claims_stack_bounds(REPO_ROOT)
        self.assertEqual(live.get(("X64", "AriscaWasm")), 6352)
        self.assertEqual(live.get(("Arm64", "AriscaWasm")), 6656)
        self.assertEqual(live.get(("X64", "Bitblast")), 2048)
        self.assertEqual(live.get(("Arm64", "Bitblast")), 2048)
        self.assertEqual(live.get(("X64", "WasmSfi")), 2048)
        self.assertEqual(live.get(("Arm64", "WasmSfi")), 2048)
        self.assertEqual(live.get(("X64", "WasmSfiBulk")), 2048)
        self.assertEqual(live.get(("Arm64", "WasmSfiBulk")), 2048)
        self.assertEqual(live.get(("X64", "VibesatClosed")), 1048)
        self.assertEqual(live.get(("Arm64", "VibesatClosed")), 864)

    def test_r210_claims_nv_docstring_bound_drift(self) -> None:
        """R210-P2-2: `Claims/*Nv.lean` docstrings must match base module proved `entry_bound`."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _write(
                root / "LeanQbe" / "Claims" / "Arm64" / "KissatFidelity.lean",
                'module\ntheorem entry_bound : fullCert.bound "kissat_solve_bytes" = 1664 := rfl\n',
            )
            nv_path = root / "LeanQbe" / "Claims" / "Arm64" / "KissatFidelityNv.lean"
            # Matching exact bound and separate ceiling docstring PASS.
            _write(
                nv_path,
                "module\n"
                "/-- Unconditional UNSAT execution at exact bound `1664`. -/\n"
                "theorem run_unsat : True := trivial\n"
                "/-- Unconditional UNSAT execution at `2048B` ceiling (`≤ 2048 B` stack). -/\n"
                "theorem run_unsat_maxB : True := trivial\n",
            )
            self.assertEqual(crc.check_claims_nv_docstrings(root), [])

            # Stale `1600` in docstring MUST fail.
            _write(
                nv_path,
                "module\n"
                "/-- Unconditional UNSAT execution at exact bound `1600`. -/\n"
                "theorem run_unsat : True := trivial\n",
            )
            errs = crc.check_claims_nv_docstrings(root)
            self.assertEqual(len(errs), 1, errs)
            self.assertIn("1600", errs[0])
            self.assertIn("1664", errs[0])
            self.assertIn("KissatFidelityNv.lean:2", errs[0])

            # Stale `1600 B stack` or `entry_bound = 1600` MUST also fail.
            _write(
                nv_path,
                "module\n"
                "/-- Runs at `1600 B` stack (entry_bound = 1600). -/\n"
                "theorem run_unsat : True := trivial\n",
            )
            errs2 = crc.check_claims_nv_docstrings(root)
            self.assertEqual(len(errs2), 2, errs2)

        # Live repo `*Nv.lean` docstrings are in sync.
        self.assertEqual(crc.check_claims_nv_docstrings(REPO_ROOT), [])

    def test_r212_secondary_wasm_doc_stack_bounds(self) -> None:
        """R212-P2-1: Secondary Wasm README and status report stack bounds are guarded."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for arch, bound in (("X64", 6352), ("Arm64", 6656)):
                for stem in ("AriscaWasm", "CecHybridGuest"):
                    _write(
                        root / "LeanQbe" / "Claims" / arch / f"{stem}.lean",
                        f"module\ntheorem guest_bound_eq : guestCert.bound = {bound} := rfl\n",
                    )
            wasm_readme = root / "LeanQbe" / "T" / "Wasm" / "README.md"
            good_wasm = (
                "| ARiSCA guest + host | Assembly | "
                "[`X64/AriscaWasm`](../../Claims/X64/AriscaWasm.lean), "
                "[`Arm64/AriscaWasm`](../../Claims/Arm64/AriscaWasm.lean) | "
                "guest stack `6352` B (x64) / `6656` B (arm64) |\n"
            )
            _write(wasm_readme, good_wasm)
            self.assertEqual(crc.check_readme_stack_bounds(root, wasm_readme, good_wasm), [])
            bad_wasm = good_wasm.replace("`6656`", "`5440`")
            errs_wasm = crc.check_readme_stack_bounds(root, wasm_readme, bad_wasm)
            self.assertTrue(errs_wasm, bad_wasm)
            self.assertTrue(any("AriscaWasm" in e and "5440 B" in e for e in errs_wasm), errs_wasm)

            report = root / "docs" / "reports" / "wasm_sfi_arisca_status.md"
            good_rep = (
                "| **ARiSCA** | Closed | (`Claims/X64/AriscaWasm.lean`, `6,352 B` guest stack) | "
                "(`Claims/Arm64/AriscaWasm.lean`, `6,656 B` guest stack) |\n"
            )
            _write(report, good_rep)
            self.assertEqual(crc.check_readme_stack_bounds(root, report, good_rep), [])
            bad_rep = good_rep.replace("6,656 B", "5,440 B")
            errs_rep = crc.check_readme_stack_bounds(root, report, bad_rep)
            self.assertTrue(errs_rep, bad_rep)
            self.assertTrue(any("Arm64/AriscaWasm" in e and "5440 B" in e for e in errs_rep), errs_rep)

        # Live secondary docs pass check_readme_stack_bounds.
        for rel in (
            "LeanQbe/T/Wasm/README.md",
            "docs/reports/wasm_sfi_arisca_status.md",
            "LeanQbe/T/Examples/Arisca/README.md",
        ):
            p = REPO_ROOT / rel
            self.assertEqual(crc.check_readme_stack_bounds(REPO_ROOT, p, p.read_text(encoding="utf-8")), [], rel)

    def test_r213_full_repo_markdown_stack_bounds(self) -> None:
        """R213-P2-1: All repo markdown files (incl. Arisca/README.md) are stack-bound guarded."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for arch, bound in (("X64", 784), ("Arm64", 688)):
                _write(
                    root / "LeanQbe" / "Claims" / arch / "Arisca.lean",
                    f"module\ntheorem entry_bound : ariscaCert.bound \"arisca_check_bytes\" = {bound} := rfl\n",
                )
            arisca_readme = root / "LeanQbe" / "T" / "Examples" / "Arisca" / "README.md"
            good_md = (
                "| C0 checker | Assembly | [`X64/Arisca`](../../../Claims/X64/Arisca.lean), "
                "[`Arm64/Arisca`](../../../Claims/Arm64/Arisca.lean) | "
                "entry stack `784` B (x64) / `688` B (arm64) |\n"
            )
            _write(arisca_readme, good_md)
            self.assertEqual(crc.check_readme_stack_bounds(root, arisca_readme, good_md), [])
            bad_md = good_md.replace("`688`", "`720`")
            errs = crc.check_readme_stack_bounds(root, arisca_readme, bad_md)
            self.assertTrue(errs, bad_md)
            self.assertTrue(any("Arisca" in e and "720 B" in e for e in errs), errs)

    def test_r215_table_header_stack_column_guard(self) -> None:
        """R215-P2-1: Markdown table rows under a `Stack` column header are checked."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for arch, bound in (("X64", 328), ("Arm64", 272)):
                _write(
                    root / "LeanQbe" / "Claims" / arch / "LcnfRuntimeCore.lean",
                    f"module\ntheorem rt_bound_le : cert.bound <= {bound} := by decide\n",
                )
            doc = root / "LeanQbe" / "T" / "LeanLCNF" / "README.md"
            good_md = (
                "| Layer | Level | Stack / Heap Bound | Entrypoints |\n"
                "| :--- | :---: | :---: | :--- |\n"
                "| **Runtime** | Assembly | `≤ 328 B` x86-64 / `≤ 272 B` Arm64 | "
                "[`X64/LcnfRuntimeCore`](../../Claims/X64/LcnfRuntimeCore.lean) |\n"
            )
            _write(doc, good_md)
            self.assertEqual(crc.check_readme_stack_bounds(root, doc, good_md), [])
            bad_single = good_md.replace("`≤ 328 B` x86-64 / `≤ 272 B` Arm64", "`≤ 272 B` across all fns")
            errs = crc.check_readme_stack_bounds(root, doc, bad_single)
            self.assertTrue(errs, bad_single)
            self.assertTrue(any("LcnfRuntimeCore" in e and "272 B" in e for e in errs), errs)
            bad_ascii = good_md.replace("`≤ 328 B` x86-64 / `≤ 272 B` Arm64", "`<= 272 B` across all fns")
            errs_ascii = crc.check_readme_stack_bounds(root, doc, bad_ascii)
            self.assertTrue(errs_ascii, bad_ascii)
            bad_ascii_dual = good_md.replace("`≤ 328 B` x86-64 / `≤ 272 B` Arm64", "`<= 300 B` / `<= 272 B`")
            errs_ad = crc.check_readme_stack_bounds(root, doc, bad_ascii_dual)
            self.assertTrue(errs_ad, bad_ascii_dual)
            for arch, bound in (("X64", 784), ("Arm64", 688)):
                _write(
                    root / "LeanQbe" / "Claims" / arch / "Arisca.lean",
                    f"module\ntheorem entry_bound : ariscaCert.bound \"arisca_check_bytes\" = {bound} := rfl\n",
                )
            bad_unequal = (
                "| Checker | Stack Bound | Entrypoints |\n"
                "| :--- | :---: | :--- |\n"
                "| Arisca | `784 B` | [`X64/Arisca`](../../Claims/X64/Arisca.lean) |\n"
            )
            errs_uq = crc.check_readme_stack_bounds(root, doc, bad_unequal)
            self.assertTrue(errs_uq, bad_unequal)
            self.assertTrue(any("Arisca" in e and "784 B" in e for e in errs_uq), errs_uq)

        lcnf_readme = REPO_ROOT / "LeanQbe" / "T" / "LeanLCNF" / "README.md"
        self.assertEqual(
            crc.check_readme_stack_bounds(REPO_ROOT, lcnf_readme, lcnf_readme.read_text(encoding="utf-8")),
            [],
        )


if __name__ == "__main__":
    unittest.main()
