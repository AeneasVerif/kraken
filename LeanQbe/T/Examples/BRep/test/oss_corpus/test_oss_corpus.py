#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Offline unit test suite for LeanQbe's OSS CAD Corpus inspector & CLI harness.

Run (zero network required, zero __pycache__ written):
  PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover \
    -s LeanQbe/T/Examples/BRep/test/oss_corpus -v
"""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import sys
import tempfile
import unittest
import urllib.request
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import cad_inspect  # noqa: E402
import oss_corpus  # noqa: E402


def _make_synthetic_slvs(path: Path, include_helix: bool = False, include_linked: bool = False) -> None:
    lines = [
        "SolveSpaceREVa",
        "Group.h.v=1", "Group.type=5000", "AddGroup",
        "Group.h.v=2", "Group.type=5001", "AddGroup",
        "Group.h.v=3", "Group.type=5100", "Group.meshCombine=0", "AddGroup",
        "Group.h.v=4", "Group.type=5001", "AddGroup",
        "Group.h.v=5", "Group.type=5100", "Group.meshCombine=1", "AddGroup",
        "Group.h.v=6", "Group.type=5001", "AddGroup",
        "Group.h.v=7", "Group.type=5101", "Group.meshCombine=0", "AddGroup",
        "Group.h.v=8", "Group.type=5200", "Group.meshCombine=0", "AddGroup",
    ]
    if include_helix:
        lines.extend(["Group.h.v=9", "Group.type=5103", "Group.meshCombine=0", "AddGroup"])
    if include_linked:
        lines.extend([
            "Group.h.v=10", "Group.type=5300", "Group.impFileRel=subpart.slvs",
            "Group.meshCombine=2", "AddGroup",
        ])
    lines.extend([
        "Entity.type=200", "AddEntity",
        "Entity.type=400", "AddEntity",
        "Entity.type=500", "AddEntity",
        "Constraint.type=20", "AddConstraint",
        "Constraint.type=30", "AddConstraint",
        "Param.h.v=1", "AddParam",
    ])
    path.write_bytes(b"\xb1\xb2\xb3" + ("\n".join(lines) + "\n").encode("latin-1"))


def _make_synthetic_d3ddoc(path: Path, with_step: bool = False, with_clone: bool = False) -> None:
    gtypes = [
        "reference", "sketch", "extrude", "sketch", "extrude",
        "chamfer", "fillet", "polar_array", "lathe",
    ]
    if with_clone:
        gtypes.append("clone")
    entities: dict[str, dict[str, str]] = {
        "e1": {"type": "line_2d"},
        "e2": {"type": "arc_2d"},
        "e3": {"type": "circle_2d"},
    }
    if with_step:
        entities["e_step"] = {"type": "step", "path": "pcb_ref.step"}
    doc = {
        "version": 27,
        "groups": {f"g{i}": {"type": t, "operation": "union"} for i, t in enumerate(gtypes)},
        "entities": entities,
        "constraints": {"c1": {"type": "horizontal"}, "c2": {"type": "distance"}},
    }
    path.write_text(json.dumps(doc), encoding="utf-8")


def _make_synthetic_fcstd(path: Path, partdesign: bool = False) -> None:
    if partdesign:
        objs = [
            '<Object type="PartDesign::Body" name="Body" />',
            '<Object type="Sketcher::SketchObject" name="Sketch" />',
            '<Object type="PartDesign::Pad" name="Pad" />',
            '<Object type="Sketcher::SketchObject" name="Sketch001" />',
            '<Object type="PartDesign::Pocket" name="Pocket" />',
            '<Object type="PartDesign::Fillet" name="Fillet" />',
            '<Object type="PartDesign::Chamfer" name="Chamfer" />',
            '<Object type="PartDesign::PolarPattern" name="Polar" />',
            '<Object type="PartDesign::Mirrored" name="Mirror" />',
        ]
    else:
        objs = [
            '<Object type="Part::Box" name="Box" />',
            '<Object type="Part::Cylinder" name="Cyl" />',
            '<Object type="Part::Cut" name="Cut" />',
            '<Object type="Part::Box" name="Box2" />',
            '<Object type="Part::Fuse" name="Fuse" />',
            '<Object type="Part::Cylinder" name="Cyl2" />',
            '<Object type="Part::Cut" name="Cut2" />',
            '<Object type="Part::Sphere" name="Sph" />',
            '<Object type="Part::Common" name="Common" />',
        ]
    xml = (
        '<?xml version="1.0" encoding="utf-8"?>'
        '<Document ProgramVersion="1.1.3">'
        f"<Objects>{''.join(objs)}</Objects>"
        '<ObjectData><Object name="Sketch"><Properties>'
        '<Property name="Constraints"><ConstraintList count="14" /></Property>'
        "</Properties></Object></ObjectData>"
        "</Document>"
    )
    with zipfile.ZipFile(path, "w") as zf:
        zf.writestr("Document.xml", xml)
        zf.writestr("PartShape.brp", "CASCADE_SYNTHETIC")


class TestCadInspect(unittest.TestCase):
    def test_solvespace_supported_and_edge_cases(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "bracket.slvs"
            _make_synthetic_slvs(p)
            info = cad_inspect.inspect_file(p)
            self.assertEqual(info["app"], "solvespace")
            self.assertEqual(info["group_count"], 8)
            self.assertEqual(info["solid_op_count"], 4)
            self.assertEqual(info["entity_count"], 3)
            self.assertEqual(info["constraint_count"], 2)
            self.assertEqual(info["op_histogram"]["EXTRUDE"], 2)
            self.assertEqual(info["op_histogram"]["LATHE"], 1)
            self.assertEqual(info["op_histogram"]["ROTATE"], 1)
            self.assertEqual(info["static_compat"], "supported")
            self.assertEqual(info["complexity_tier"], "modest")
            self.assertFalse(info["has_external_refs"])

            p_helix = Path(td) / "helix.slvs"
            _make_synthetic_slvs(p_helix, include_helix=True)
            h_info = cad_inspect.inspect_file(p_helix)
            self.assertEqual(h_info["static_compat"], "fail_closed_expected")
            self.assertIn("HELIX(transcendental_fail_closed)", h_info["unsupported_ops"])

            p_link = Path(td) / "assy.slvs"
            _make_synthetic_slvs(p_link, include_linked=True)
            l_info = cad_inspect.inspect_file(p_link)
            self.assertTrue(l_info["has_external_refs"])
            self.assertEqual(l_info["external_refs"], ["subpart.slvs"])
            self.assertEqual(l_info["static_compat"], "partial_external_ref")

    def test_dune3d_pure_and_step_ref(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "adapter.d3ddoc"
            _make_synthetic_d3ddoc(p)
            info = cad_inspect.inspect_file(p)
            self.assertEqual(info["app"], "dune3d")
            self.assertEqual(info["group_count"], 9)
            self.assertEqual(info["solid_op_count"], 6)
            self.assertEqual(info["static_compat"], "supported")
            self.assertFalse(info["has_external_refs"])

            p_step = Path(td) / "case.d3ddoc"
            _make_synthetic_d3ddoc(p_step, with_step=True)
            s_info = cad_inspect.inspect_file(p_step)
            self.assertTrue(s_info["has_external_refs"])
            self.assertEqual(s_info["static_compat"], "partial_step_ref")

            p_clone = Path(td) / "clone.d3ddoc"
            _make_synthetic_d3ddoc(p_clone, with_clone=True)
            c_info = cad_inspect.inspect_file(p_clone)
            self.assertEqual(c_info["static_compat"], "partial_unsupported_group")
            self.assertIn("group:clone", c_info["unsupported_ops"])

    def test_freecad_csg_and_partdesign(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p_csg = Path(td) / "csg_part.FCStd"
            _make_synthetic_fcstd(p_csg, partdesign=False)
            ci = cad_inspect.inspect_file(p_csg)
            self.assertEqual(ci["app"], "freecad")
            self.assertEqual(ci["feature_count"], 9)
            self.assertEqual(ci["csg_verified_op_count"], 9)
            self.assertEqual(ci["static_compat"], "supported")
            self.assertEqual(ci["constraint_count"], 14)

            p_pd = Path(td) / "pd_part.FCStd"
            _make_synthetic_fcstd(p_pd, partdesign=True)
            pi = cad_inspect.inspect_file(p_pd)
            self.assertEqual(pi["static_compat"], "occt_stock_only_adapter_gap")
            self.assertEqual(pi["sketch_count"], 2)
            self.assertIn("PartDesign::Pad", pi["unsupported_ops"])
            self.assertIn("PartDesign::Pocket", pi["unsupported_ops"])


class TestOssCorpusCli(unittest.TestCase):
    def test_url_parsing_github_and_gitlab(self) -> None:
        g1 = oss_corpus.parse_remote_cad_url(
            "https://github.com/carrotIndustries/usbkvm/blob/main/mech/case.d3ddoc"
        )
        self.assertEqual(g1["forge"], "github")
        self.assertEqual(g1["repo"], "carrotIndustries/usbkvm")
        self.assertEqual(g1["ref"], "main")
        self.assertEqual(g1["path"], "mech/case.d3ddoc")

        sha = "b" * 40
        raw_u = oss_corpus.build_pinned_raw_url(
            "github", "carrotIndustries/seek-shot-pro-macro-lens", sha, "seek shot pro lens adapter.d3ddoc"
        )
        self.assertEqual(
            raw_u,
            f"https://raw.githubusercontent.com/carrotIndustries/seek-shot-pro-macro-lens/{sha}/seek%20shot%20pro%20lens%20adapter.d3ddoc",
        )

        g2 = oss_corpus.parse_remote_cad_url(
            f"https://gitlab.com/org/sub/repo/-/blob/{sha}/cad/part.slvs"
        )
        self.assertEqual(g2["forge"], "gitlab")
        self.assertEqual(g2["repo"], "org/sub/repo")
        self.assertEqual(g2["path"], "cad/part.slvs")

    def test_manifest_validate_passes_offline(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = oss_corpus.main(["validate"])
        self.assertEqual(rc, 0)
        self.assertIn("VALIDATION OK", buf.getvalue())

    def test_list_and_inspect_cli(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = oss_corpus.main(["list", "--app", "dune3d", "--json"])
        self.assertEqual(rc, 0)
        rows = json.loads(buf.getvalue())
        self.assertGreaterEqual(len(rows), 6)
        self.assertTrue(all(r["app"] == "dune3d" for r in rows))

        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "sample.slvs"
            _make_synthetic_slvs(p)
            ibuf = io.StringIO()
            with contextlib.redirect_stdout(ibuf):
                irc = oss_corpus.main(["inspect", str(p), "--json"])
            self.assertEqual(irc, 0)
            parsed = json.loads(ibuf.getvalue())
            self.assertEqual(parsed["group_count"], 8)

    def test_add_end_to_end_temp_manifest(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            manifest_copy = tmp / "manifest.json"
            manifest_copy.write_text(
                oss_corpus.DEFAULT_MANIFEST.read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            fc_p = tmp / "my_mount.FCStd"
            _make_synthetic_fcstd(fc_p, partdesign=False)
            sha = "c" * 40

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = oss_corpus.main(
                    [
                        "--manifest", str(manifest_copy),
                        "add",
                        f"https://github.com/acme/robotics/blob/{sha}/cad/my_mount.FCStd",
                        "--local-file", str(fc_p),
                        "--license", "Apache-2.0",
                        "--category", "robotics",
                        "--cache-dir", str(tmp / "cache"),
                    ]
                )
            self.assertEqual(rc, 0)
            loaded = oss_corpus.load_manifest(manifest_copy)
            added = [m for m in loaded["models"] if m["id"] == "fc_acme_my_mount"]
            self.assertEqual(len(added), 1)
            self.assertEqual(added[0]["license"], "Apache-2.0")
            self.assertEqual(added[0]["commit"], sha)
            self.assertEqual(oss_corpus.validate_manifest_data(loaded), [])

    def test_validate_rejects_bad_manifest(self) -> None:
        bad = {
            "schema_version": 1,
            "models": [
                {
                    "id": "Bad ID!",
                    "app": "solvespace",
                    "name": "x",
                    "category": "x",
                    "repo": "a/b",
                    "repo_url": "https://github.com/a/b",
                    "author": "a",
                    "license": "NOT A VALID LICENSE!!!",
                    "license_source": "LICENSE",
                    "commit": "shortsha",
                    "path": "/etc/passwd",
                    "raw_url": "file:///tmp/x.slvs",
                    "sha256": "deadbeef",
                    "size_bytes": 99999999,
                    "metrics": {"complexity_tier": "huge", "feature_count": 0, "op_histogram": {}},
                    "expected_status": "BOGUS",
                    "notes": "bad",
                }
            ],
        }
        errs = oss_corpus.validate_manifest_data(bad)
        self.assertGreaterEqual(len(errs), 8)


class _DummyStreamResp:
    """In-memory mock HTTP response for testing bounded streaming in download_bytes."""

    def __init__(self, url: str, data: bytes, headers: dict[str, str] | None = None) -> None:
        self._url = url
        self._bio = io.BytesIO(data)
        self.headers = headers or {}

    def geturl(self) -> str:
        return self._url

    def read(self, amt: int = -1) -> bytes:
        return self._bio.read(amt)

    def __enter__(self) -> "_DummyStreamResp":
        return self

    def __exit__(self, *_args: object) -> None:
        self._bio.close()


class _DummyOpener:
    def __init__(self, resp: _DummyStreamResp) -> None:
        self._resp = resp

    def open(self, _req: urllib.request.Request, timeout: int = 30) -> _DummyStreamResp:
        _ = timeout
        return self._resp


class TestSecurityHardening(unittest.TestCase):
    """Regression suite covering 1P adversarial review findings P0-1, P1-1..P1-3, P2-1..P2-5."""

    def test_p0_1_file_url_ssrf_redirects_and_bounded_stream(self) -> None:
        sha = "d" * 40
        # 1. Direct file://, http://, and non-allowlisted host URLs fail closed.
        for bad_url in (
            "file:///etc/passwd",
            "FILE:///etc/hosts",
            f"http://raw.githubusercontent.com/org/repo/{sha}/a.slvs",
            f"https://evil.example.com/org/repo/{sha}/a.slvs",
            f"https://user:pass@raw.githubusercontent.com/org/repo/{sha}/a.slvs",
            f"https://raw.githubusercontent.com:8443/org/repo/{sha}/a.slvs",
        ):
            with self.assertRaises(ValueError, msg=f"expected rejection for {bad_url}"):
                oss_corpus.download_bytes(bad_url)

        # 2. Redirect to file:// or disallowed host fails closed in _SafeRedirectHandler.
        handler = oss_corpus._SafeRedirectHandler()
        orig_req = urllib.request.Request(
            f"https://raw.githubusercontent.com/org/repo/{sha}/part.slvs"
        )
        for bad_redir in (
            "file:///etc/passwd",
            "http://raw.githubusercontent.com/org/repo/main/part.slvs",
            "https://169.254.169.254/latest/meta-data/",
        ):
            with self.assertRaises(ValueError, msg=f"expected redirect rejection for {bad_redir}"):
                handler.redirect_request(orig_req, None, 302, "Found", {}, bad_redir)

        # 3. Oversized HTTP stream rejected without buffering past max_bytes + 1.
        ok_url = f"https://raw.githubusercontent.com/org/repo/{sha}/part.slvs"
        big_resp = _DummyStreamResp(ok_url, b"A" * 2048)
        with self.assertRaises(ValueError):
            oss_corpus.download_bytes(ok_url, max_bytes=1024, opener=_DummyOpener(big_resp))  # type: ignore[arg-type]

        # 4. cmd_inspect rejects file:// URL fail-closed.
        with self.assertRaises(ValueError):
            oss_corpus.main(["inspect", "file:///etc/passwd"])

    def test_p0_1_path_traversal_and_url_segment_injection_rejected(self) -> None:
        sha = "e" * 40
        # 1. Traversal / unsafe characters in GitHub/GitLab URLs fail closed.
        for bad_url in (
            f"https://github.com/org/repo/blob/{sha}/../../etc/passwd.slvs",
            f"https://github.com/org/repo/blob/{sha}/%2e%2e/secret.slvs",
            f"https://github.com/org/repo/blob/{sha}/dir/%2f/part.slvs",
            f"https://github.com/org/repo/blob/{sha}/dir/part.slvs?raw=1",
            f"http://github.com/org/repo/blob/{sha}/part.slvs",
            f"https://github.com/org/repo/blob/--upload-pack=evil/part.slvs",
        ):
            with self.assertRaises(ValueError, msg=f"expected URL rejection for {bad_url}"):
                oss_corpus.parse_remote_cad_url(bad_url)

        # 2. Traversal in manifest ID or suffix fails closed in cached_model_path().
        with tempfile.TemporaryDirectory() as td:
            cache_dir = Path(td)
            for bad_entry in (
                {"id": "../../../escape", "app": "solvespace", "path": "part.slvs"},
                {"id": "ok_id", "app": "solvespace", "path": "part.sh"},
                {"id": "ok_id", "app": "../escape", "path": "part.slvs"},
            ):
                with self.assertRaises(ValueError):
                    oss_corpus.cached_model_path(bad_entry, cache_dir)

            # 3. Malicious manifest with traversal ID / file:// raw_url fails closed in fetch & run.
            bad_manifest = {
                "schema_version": 1,
                "models": [
                    {
                        "id": "../../../escape",
                        "app": "solvespace",
                        "name": "evil",
                        "category": "evil",
                        "repo": "a/b",
                        "repo_url": "https://github.com/a/b",
                        "author": "a",
                        "license": "MIT",
                        "license_source": "LICENSE",
                        "commit": sha,
                        "path": "part.slvs",
                        "raw_url": "file:///etc/passwd",
                        "sha256": "0" * 64,
                        "size_bytes": 100,
                        "metrics": {
                            "feature_count": 8,
                            "op_histogram": {"EXTRUDE": 1},
                            "complexity_tier": "modest",
                        },
                        "expected_status": "PASS",
                        "notes": "evil",
                    }
                ],
            }
            mp = cache_dir / "bad_manifest.json"
            mp.write_text(json.dumps(bad_manifest), encoding="utf-8")
            with self.assertRaises(SystemExit):
                oss_corpus.main(["--manifest", str(mp), "fetch", "--cache-dir", str(cache_dir)])
            with self.assertRaises(SystemExit):
                oss_corpus.main(
                    [
                        "--manifest", str(mp),
                        "run", "--no-fetch",
                        "--cache-dir", str(cache_dir),
                        "--report", str(cache_dir / "rep.json"),
                    ]
                )

    def test_p1_1_corrupted_cache_fails_closed_under_no_fetch(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            d3d_p = tmp / "orig.d3ddoc"
            _make_synthetic_d3ddoc(d3d_p)
            orig_bytes = d3d_p.read_bytes()
            sha = "f" * 40
            m = {
                "schema_version": 1,
                "models": [
                    {
                        "id": "d3d_test_corrupt_guard",
                        "app": "dune3d",
                        "name": "Test Corrupt Guard",
                        "category": "bracket",
                        "repo": "acme/cad",
                        "repo_url": "https://github.com/acme/cad",
                        "author": "acme",
                        "license": "MIT",
                        "license_source": "LICENSE",
                        "commit": sha,
                        "path": "part.d3ddoc",
                        "raw_url": f"https://raw.githubusercontent.com/acme/cad/{sha}/part.d3ddoc",
                        "sha256": hashlib.sha256(orig_bytes).hexdigest(),
                        "size_bytes": len(orig_bytes),
                        "metrics": {
                            "feature_count": 9,
                            "op_histogram": {"extrude": 2},
                            "complexity_tier": "modest",
                        },
                        "expected_status": "PENDING_BASELINE",
                        "notes": "test",
                    }
                ],
            }
            mp = tmp / "manifest.json"
            mp.write_text(json.dumps(m), encoding="utf-8")
            cache_dir = tmp / "cache_root"
            cached = oss_corpus.cached_model_path(m["models"][0], cache_dir)
            cached.parent.mkdir(parents=True, exist_ok=True)
            # Corrupt cached bytes while preserving exact file length (catches SHA-256 check).
            tampered = b"X" + orig_bytes[1:]
            cached.write_bytes(tampered)

            rep_p = tmp / "report.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = oss_corpus.main(
                    [
                        "--manifest", str(mp),
                        "run", "--no-fetch",
                        "--cache-dir", str(cache_dir),
                        "--report", str(rep_p),
                    ]
                )
            self.assertEqual(rc, 0)
            rep = json.loads(rep_p.read_text(encoding="utf-8"))
            self.assertEqual(rep["results"][0]["status"], "ERROR")
            self.assertIn("SHA-256 mismatch", rep["results"][0]["error"])

    def test_p1_1_add_duplicate_and_dry_run_preserve_cache(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            manifest_copy = tmp / "manifest.json"
            manifest_copy.write_text(
                oss_corpus.DEFAULT_MANIFEST.read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            d3d_p = tmp / "new_part.d3ddoc"
            _make_synthetic_d3ddoc(d3d_p)
            sha = "1" * 40

            # 1. Duplicate ID without --update must fail BEFORE touching existing cache file.
            cache_dir = tmp / "cache_dup"
            existing_id = "d3d_carrot_macro_lens_adapter"
            sentinel = cache_dir / "cache" / "dune3d" / f"{existing_id}.d3ddoc"
            sentinel.parent.mkdir(parents=True, exist_ok=True)
            sentinel.write_bytes(b"ORIGINAL_SENTINEL_BYTES")

            with self.assertRaises(SystemExit):
                oss_corpus.main(
                    [
                        "--manifest", str(manifest_copy),
                        "add",
                        f"https://github.com/acme/cad/blob/{sha}/new_part.d3ddoc",
                        "--id", existing_id,
                        "--local-file", str(d3d_p),
                        "--license", "MIT",
                        "--cache-dir", str(cache_dir),
                    ]
                )
            self.assertEqual(sentinel.read_bytes(), b"ORIGINAL_SENTINEL_BYTES")

            # 2. --dry-run must NOT create or mutate anything inside cache_dir.
            dry_cache = tmp / "cache_dry"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = oss_corpus.main(
                    [
                        "--manifest", str(manifest_copy),
                        "add",
                        f"https://github.com/acme/cad/blob/{sha}/fresh_part.d3ddoc",
                        "--local-file", str(d3d_p),
                        "--license", "MIT",
                        "--cache-dir", str(dry_cache),
                        "--dry-run",
                    ]
                )
            self.assertEqual(rc, 0)
            self.assertFalse(dry_cache.exists())

    def test_p1_2_fcstd_zip_bomb_and_dtd_entity_bomb_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)

            # 1. < 50 KiB .FCStd zip-bomb expanding > MAX_DOC_XML_BYTES (17 MiB).
            bomb_p = tmp / "zip_bomb.FCStd"
            huge_xml = (
                b'<?xml version="1.0" encoding="utf-8"?><Document>'
                + b" " * (cad_inspect.MAX_DOC_XML_BYTES + 1024 * 1024)
                + b"</Document>"
            )
            with zipfile.ZipFile(bomb_p, "w", compression=zipfile.ZIP_DEFLATED) as zf:
                zf.writestr("Document.xml", huge_xml)
            self.assertLess(bomb_p.stat().st_size, 50 * 1024)
            with self.assertRaises(ValueError):
                cad_inspect.inspect_file(bomb_p)

            # 2. DTD / billion-laughs ENTITY bomb inside .FCStd Document.xml.
            dtd_p = tmp / "dtd_bomb.FCStd"
            dtd_xml = (
                '<?xml version="1.0" encoding="utf-8"?>'
                '<!DOCTYPE lolz [<!ENTITY lol "lol"><!ENTITY lol2 "&lol;&lol;">]>'
                "<Document><Objects>&lol2;</Objects></Document>"
            )
            with zipfile.ZipFile(dtd_p, "w", compression=zipfile.ZIP_DEFLATED) as zf:
                zf.writestr("Document.xml", dtd_xml)
            with self.assertRaises(ValueError):
                cad_inspect.inspect_file(dtd_p)

    def test_p2_2_malformed_inputs_and_p2_3_guards(self) -> None:
        # Garbage .slvs missing SolveSpaceREV header raises ValueError.
        with self.assertRaises(ValueError):
            cad_inspect.inspect_solvespace_bytes(b"not a solvespace file at all\n")

        # Non-dict / missing-groups .d3ddoc raises ValueError (not AttributeError).
        for bad_json in (b"[1, 2, 3]", b"{}", b'{"groups": []}', b'{"groups": {"g1": 42}}'):
            with self.assertRaises(ValueError):
                cad_inspect.inspect_dune3d_bytes(bad_json)

        # Leading '-' ref rejected in resolve_commit_sha (option injection guard).
        with self.assertRaises(ValueError):
            oss_corpus.resolve_commit_sha(
                "https://github.com/acme/repo.git", "--upload-pack=evil", "github", "acme/repo"
            )

        # Newline in model_path rejected in run_solvespace_model (stdin command injection guard).
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaises(ValueError):
                oss_corpus.run_solvespace_model(
                    {"id": "slvs_safe_id", "app": "solvespace"},
                    Path("/tmp/evil\nLOAD 1 /etc/passwd"),
                    Path(td),
                    timeout=5,
                )


class TestStrictVerifiedCorpusAudit(unittest.TestCase):
    """Tests for Stage V5d-3 honest 25-model static triage + synthetic strict proxy audit."""

    def test_classify_strict_model_ops_all_25_offline(self) -> None:
        # Honest op taxonomy must NOT classify restricted/unverified ops in STRICT_SUPPORTED_OPS.
        for bad_op in ("SKETCH", "LATHE", "REVOLVE", "EXTRUDE"):
            self.assertNotIn(bad_op, oss_corpus.STRICT_SUPPORTED_OPS["solvespace"])
        for bad_op in ("sketch", "lathe", "fillet", "extrude"):
            self.assertNotIn(bad_op, oss_corpus.STRICT_SUPPORTED_OPS["dune3d"])
        for bad_op in ("Cone", "Revolution", "Groove", "Hole", "Pad", "Pocket", "Fillet"):
            self.assertNotIn(bad_op, oss_corpus.STRICT_SUPPORTED_OPS["freecad"])

        manifest = oss_corpus.load_manifest()
        self.assertEqual(len(manifest["models"]), 25)
        counts = {"STATIC_DIRECT_ONLY": 0, "STATIC_SUBSET_RESTRICTED": 0, "STATIC_FAIL_CLOSED": 0}
        by_id: dict[str, dict[str, object]] = {}
        for entry in manifest["models"]:
            c = oss_corpus.classify_strict_model_ops(entry)
            by_id[entry["id"]] = c
            self.assertIn(c["static_triage_class"], counts)
            self.assertNotEqual(c["static_triage_class"], "STRICT_FULL_VERIFIED")
            tot = c["direct_feature_count"] + c["subset_restricted_feature_count"] + c["fail_closed_feature_count"]
            self.assertGreater(tot, 0, entry["id"])
            counts[c["static_triage_class"]] += 1

        # Static manifest triage never claims 100% direct verified on complex real-world models.
        self.assertEqual(counts["STATIC_DIRECT_ONLY"], 0)
        self.assertEqual(counts["STATIC_SUBSET_RESTRICTED"], 6)
        self.assertEqual(counts["STATIC_FAIL_CLOSED"], 19)
        self.assertEqual(by_id["slvs_tomsci_inky_statuspanel"]["static_triage_class"], "STATIC_SUBSET_RESTRICTED")
        self.assertEqual(by_id["d3d_carrot_macro_lens_adapter"]["static_triage_class"], "STATIC_FAIL_CLOSED")
        self.assertEqual(by_id["fc_freecad_partdesign_example"]["static_triage_class"], "STATIC_FAIL_CLOSED")

    def test_freecad_strict_gate_per_case_never_global_returncode(self) -> None:
        # Case A passed both StepVerify and FreeCAD; Case B failed StepVerify (omitted from fc_cases);
        # Case C passed StepVerify but was NOT in FreeCAD passed_names.
        fake_results = [
            {
                "id": "case_a",
                "proxy_ok": True,
                "step_verify_strict_ok": True,
                "freecad_strict_ok": None,
                "proxy_verification": {
                    "step_verify_strict_ok": True,
                    "freecad_strict_ok": None,
                    "proxy_ok": True,
                },
            },
            {
                "id": "case_b_step_failed",
                "proxy_ok": False,
                "step_verify_strict_ok": False,
                "freecad_strict_ok": None,
                "proxy_verification": {
                    "step_verify_strict_ok": False,
                    "freecad_strict_ok": None,
                    "proxy_ok": False,
                },
            },
            {
                "id": "case_c_fc_missing",
                "proxy_ok": True,
                "step_verify_strict_ok": True,
                "freecad_strict_ok": None,
                "proxy_verification": {
                    "step_verify_strict_ok": True,
                    "freecad_strict_ok": None,
                    "proxy_ok": True,
                },
            },
        ]
        case_keys = {"case_a": "m00_case_a", "case_c_fc_missing": "m02_case_c_fc_missing"}
        passed_names = oss_corpus._parse_freecad_passed_names(
            "m00_case_a                 PASS   OK        1   1    6       100.0\n"
            "m02_case_c_fc_missing      FAIL   ERR       0   0    0         NaN\n"
        )
        n_pass = oss_corpus._apply_freecad_strict_gate(fake_results, case_keys, passed_names)
        self.assertEqual(n_pass, 1)
        self.assertTrue(fake_results[0]["freecad_strict_ok"])
        self.assertTrue(fake_results[0]["proxy_ok"])
        self.assertFalse(fake_results[1]["freecad_strict_ok"])
        self.assertFalse(fake_results[1]["proxy_ok"])
        self.assertFalse(fake_results[2]["freecad_strict_ok"])
        self.assertFalse(fake_results[2]["proxy_ok"])

    def test_strict_audit_live_25_models_and_freecad(self) -> None:
        import os

        if not (
            os.environ.get("VERIFIED_X64_OBJ_DIR", "").strip()
            or os.environ.get("PYBREP_VERIFIED_X64_OBJ_DIR", "").strip()
            or os.environ.get("PYBREP_STRICT_SO", "").strip()
        ):
            self.skipTest("Set VERIFIED_X64_OBJ_DIR to run live strict 25-model corpus audit")
        manifest = oss_corpus.load_manifest()
        report = oss_corpus.audit_corpus_strict(manifest, verify_freecad=True)
        self.assertEqual(report["total_models"], 25)
        self.assertEqual(report["errors"], 0)
        self.assertEqual(report["binary_audit"]["unverified_brep_syms"], 0)
        self.assertEqual(report["binary_audit"]["occt_libs"], 0)
        self.assertGreaterEqual(report["binary_audit"]["verified_total_syms"], 245)
        st = report["static_manifest_triage"]
        self.assertEqual(st["static_direct_only"], 0)
        self.assertEqual(st["static_subset_restricted"], 6)
        self.assertEqual(st["static_fail_closed"], 19)
        px = report["synthetic_feature_pattern_proxy"]
        self.assertTrue(px["is_synthetic_proxy"])
        self.assertEqual(px["proxy_passed"], 25)
        self.assertEqual(px["step_verify_strict_passed"], 25)
        if px["freecad_strict"]["ran"]:
            self.assertEqual(px["freecad_strict"]["passed"], 25)
            self.assertEqual(px["freecad_strict"]["total"], 25)
        md = oss_corpus._format_strict_audit_md(report)
        self.assertIn("Static Manifest Feature Triage", md)
        self.assertIn("Synthetic Feature-Pattern Proxy", md)
        self.assertNotIn("STRICT_FULL_VERIFIED", md)


if __name__ == "__main__":
    unittest.main()
