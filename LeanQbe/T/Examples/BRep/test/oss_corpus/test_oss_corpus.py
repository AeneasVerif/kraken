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
import io
import json
import sys
import tempfile
import unittest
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


if __name__ == "__main__":
    unittest.main()
