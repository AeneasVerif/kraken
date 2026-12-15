#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""
Zero-dependency static inspector for open-source CAD models across all three
LeanQbe verified B-Rep adapter targets:

  - SolveSpace (`.slvs`, ASCII/header text format)
  - Dune 3D    (`.d3ddoc`, JSON document format)
  - FreeCAD    (`.FCStd` / `.fcstd`, ZIP container with `Document.xml`)

Extracts exact group/feature counts, operation histograms, entity/constraint
counts, external reference detection, complexity tier classification, and a
static compatibility report against our verified B-Rep adapters.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import re
import sys
import xml.etree.ElementTree as ET
import xml.parsers.expat as expat
import zipfile
from collections import Counter
from pathlib import Path
from typing import Any

# Size limit for "modest" OSS corpus models (5 MiB).
DEFAULT_MAX_BYTES = 5 * 1024 * 1024
# Hard cap on uncompressed Document.xml read from a .FCStd ZIP (prevents zip-bombs).
MAX_DOC_XML_BYTES = 16 * 1024 * 1024
# Hard cap on local file read by inspect_file() unless caller overrides max_bytes.
MAX_INSPECT_FILE_BYTES = 32 * 1024 * 1024

_XML_FORBIDDEN_DECL_RE = re.compile(rb"<!(?:DOCTYPE|ENTITY)\b", re.IGNORECASE)

# ---- SolveSpace enum tables (from upstream src/sketch.h) ----

SLVS_GROUP_TYPES: dict[int, str] = {
    5000: "DRAWING_3D",
    5001: "SKETCH",
    5100: "EXTRUDE",
    5101: "LATHE",
    5102: "REVOLVE",
    5103: "HELIX",
    5200: "ROTATE",
    5201: "TRANSLATE",
    5300: "LINKED",
}

SLVS_COMBINE_TYPES: dict[int, str] = {
    0: "UNION",
    1: "DIFFERENCE",
    2: "ASSEMBLE",
    3: "INTERSECTION",
}

SLVS_ENTITY_TYPES: dict[int, str] = {
    100: "WORKPLANE",
    101: "DATUM_POINT",
    200: "LINE_SEGMENT",
    300: "CUBIC",
    301: "CUBIC_PERIODIC",
    400: "CIRCLE",
    500: "ARC_OF_CIRCLE",
    600: "TTF_TEXT",
    700: "IMAGE",
    800: "NAMED_PARAMETER",
}

SLVS_SOLID_GROUP_TYPES = frozenset(
    {"EXTRUDE", "LATHE", "REVOLVE", "HELIX", "ROTATE", "TRANSLATE", "LINKED"}
)

# Operations handled natively by LeanQbe's SolveSpace verified B-Rep adapter.
SLVS_SUPPORTED_GROUPS = frozenset(
    {"DRAWING_3D", "SKETCH", "EXTRUDE", "LATHE", "REVOLVE", "ROTATE", "TRANSLATE"}
)

# ---- Dune 3D enum tables (from upstream src/document/group/group.cpp) ----

D3D_SOLID_GROUP_TYPES = frozenset(
    {
        "extrude",
        "lathe",
        "revolve",
        "linear_array",
        "polar_array",
        "mirror_horizontal",
        "mirror_vertical",
        "solid_model_operation",
        "chamfer",
        "fillet",
        "pipe",
        "loft",
        "clone",
    }
)

# Operations implemented in LeanQbe's zero-OCCT Dune 3D SolidModelVerified.
D3D_SUPPORTED_GROUPS = frozenset(
    {
        "reference",
        "sketch",
        "extrude",
        "lathe",
        "revolve",
        "linear_array",
        "polar_array",
        "mirror_horizontal",
        "mirror_vertical",
        "solid_model_operation",
        "chamfer",
        "fillet",
        "pipe",
        "loft",
    }
)

# ---- FreeCAD Part / PartDesign feature classification ----

FC_CSG_PRIMITIVES = frozenset(
    {
        "Part::Box",
        "Part::Cylinder",
        "Part::Sphere",
        "Part::Cone",
        "Part::Torus",
        "Part::Wedge",
    }
)

FC_CSG_BOOLEANS = frozenset(
    {
        "Part::Fuse",
        "Part::MultiFuse",
        "Part::Cut",
        "Part::Common",
        "Part::MultiCommon",
    }
)

FC_SOLID_PREFIXES = ("Part::", "PartDesign::", "Draft::")

# Non-solid helper/datum types inside Part / PartDesign namespaces.
FC_NON_SOLID_HELPERS = frozenset(
    {
        "Part::Datum",
        "Part::Line",
        "Part::Plane",
        "Part::Point",
        "Part::Vertex",
        "Part::Circle",
        "Part::Ellipse",
        "Part::Polygon",
        "Part::Helix",
        "Part::Spiral",
        "Part::Part2DObject",
        "Part::Part2DObjectPython",
        "PartDesign::Body",
        "PartDesign::CoordinateSystem",
        "PartDesign::Plane",
        "PartDesign::Line",
        "PartDesign::Point",
        "PartDesign::DatumPlane",
        "PartDesign::DatumLine",
        "PartDesign::DatumPoint",
        "PartDesign::ShapeBinder",
        "PartDesign::SubShapeBinder",
    }
)


def detect_app_from_path(path: str | Path) -> str:
    """Infer CAD application identifier from file suffix."""
    low = str(path).lower()
    if low.endswith(".slvs") or low.endswith(".slvs.txt"):
        return "solvespace"
    if low.endswith(".d3ddoc"):
        return "dune3d"
    if low.endswith(".fcstd"):
        return "freecad"
    raise ValueError(f"Unsupported CAD file extension: {path}")


def classify_tier(feature_count: int, size_bytes: int) -> str:
    """Classify model complexity into small / modest / medium / large."""
    if size_bytes > DEFAULT_MAX_BYTES or feature_count > 70:
        return "large"
    if feature_count >= 36:
        return "medium"
    if feature_count >= 8:
        return "modest"
    return "small"


def inspect_solvespace_bytes(raw: bytes) -> dict[str, Any]:
    """Parse SolveSpace `.slvs` bytes and return structured metrics."""
    # SolveSpace files optionally begin with 3-byte magic (\xb1\xb2\xb3) + "SolveSpaceREV..." header.
    body = raw[3:] if raw.startswith(b"\xb1\xb2\xb3") else raw
    text = body.decode("latin-1")
    first_line = ""
    for line in text.splitlines():
        if line.strip():
            first_line = line.strip()
            break
    if not first_line.startswith("SolveSpaceREV"):
        raise ValueError(
            f"Invalid SolveSpace file: missing 'SolveSpaceREV' header (got {first_line[:32]!r})"
        )

    groups: list[dict[str, str]] = []
    cur_group: dict[str, str] | None = None
    entity_types: Counter[str] = Counter()
    cur_entity_type: int | None = None
    n_entities = 0
    n_constraints = 0
    n_params = 0
    linked_files: list[str] = []

    for line in text.splitlines():
        if line == "AddGroup":
            if cur_group is not None:
                groups.append(cur_group)
            cur_group = None
        elif line == "AddEntity":
            n_entities += 1
            if cur_entity_type is not None:
                name = SLVS_ENTITY_TYPES.get(cur_entity_type, f"ENT_{cur_entity_type}")
                entity_types[name] += 1
            cur_entity_type = None
        elif line == "AddConstraint":
            n_constraints += 1
        elif line == "AddParam":
            n_params += 1
        elif line.startswith("Group."):
            if cur_group is None:
                cur_group = {}
            k, _, v = line.partition("=")
            cur_group[k] = v
            if k == "Group.impFileRel" and v.strip():
                linked_files.append(v.strip())
        elif line.startswith("Entity.type="):
            _, _, v = line.partition("=")
            try:
                cur_entity_type = int(v.strip())
            except ValueError:
                cur_entity_type = None

    op_hist: Counter[str] = Counter()
    combine_hist: Counter[str] = Counter()
    force_to_mesh_groups = 0
    suppressed_groups = 0
    for g in groups:
        try:
            gt_id = int(g.get("Group.type", "0"))
        except ValueError:
            gt_id = 0
        gt_name = SLVS_GROUP_TYPES.get(gt_id, f"GROUP_{gt_id}")
        op_hist[gt_name] += 1
        if gt_name in SLVS_SOLID_GROUP_TYPES:
            try:
                cb_id = int(g.get("Group.meshCombine", "0"))
            except ValueError:
                cb_id = 0
            combine_hist[SLVS_COMBINE_TYPES.get(cb_id, f"COMBINE_{cb_id}")] += 1
        if g.get("Group.forceToMesh", "0").strip() == "1":
            force_to_mesh_groups += 1
        if g.get("Group.suppress", "0").strip() == "1":
            suppressed_groups += 1

    solid_ops = sum(op_hist[k] for k in SLVS_SOLID_GROUP_TYPES if k in op_hist)
    sketch_count = op_hist.get("SKETCH", 0) + op_hist.get("DRAWING_3D", 0)
    unsupported: list[str] = []
    if op_hist.get("HELIX", 0) > 0:
        unsupported.append("HELIX(transcendental_fail_closed)")
    if op_hist.get("LINKED", 0) > 0:
        unsupported.append("LINKED(external_assembly_ref)")
    if entity_types.get("CUBIC", 0) > 0 or entity_types.get("CUBIC_PERIODIC", 0) > 0:
        unsupported.append("CUBIC_SPLINE_SKETCH")
    if entity_types.get("TTF_TEXT", 0) > 0:
        unsupported.append("TTF_TEXT_SKETCH")
    if force_to_mesh_groups > 0:
        unsupported.append("FORCE_TO_MESH")

    if op_hist.get("HELIX", 0) > 0:
        static_compat = "fail_closed_expected"
    elif op_hist.get("LINKED", 0) > 0:
        static_compat = "partial_external_ref"
    elif solid_ops == 0:
        static_compat = "sketch_only"
    elif unsupported:
        static_compat = "partial_fallback_expected"
    else:
        static_compat = "supported"

    return {
        "app": "solvespace",
        "size_bytes": len(raw),
        "group_count": len(groups),
        "feature_count": len(groups),
        "solid_op_count": solid_ops,
        "sketch_count": sketch_count,
        "entity_count": n_entities,
        "constraint_count": n_constraints,
        "param_count": n_params,
        "op_histogram": dict(sorted(op_hist.items())),
        "combine_histogram": dict(sorted(combine_hist.items())),
        "entity_histogram": dict(sorted(entity_types.items())),
        "has_external_refs": bool(linked_files) or op_hist.get("LINKED", 0) > 0,
        "external_refs": sorted(set(linked_files)),
        "suppressed_groups": suppressed_groups,
        "unsupported_ops": unsupported,
        "static_compat": static_compat,
        "complexity_tier": classify_tier(len(groups), len(raw)),
    }


def inspect_dune3d_bytes(raw: bytes) -> dict[str, Any]:
    """Parse Dune 3D `.d3ddoc` JSON bytes and return structured metrics."""
    try:
        doc = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError(f"Invalid Dune 3D JSON document: {exc}") from exc
    if not isinstance(doc, dict):
        raise ValueError("Invalid Dune 3D document: top-level JSON must be an object")
    groups = doc.get("groups")
    if not isinstance(groups, dict):
        raise ValueError("Invalid Dune 3D document: missing or non-object 'groups'")
    entities = doc.get("entities", {})
    constraints = doc.get("constraints", {})
    if not isinstance(entities, dict) or not isinstance(constraints, dict):
        raise ValueError("Invalid Dune 3D document: 'entities' and 'constraints' must be objects")

    op_hist: Counter[str] = Counter()
    bool_ops: Counter[str] = Counter()
    for g in groups.values():
        if not isinstance(g, dict):
            raise ValueError("Invalid Dune 3D document: group entry must be an object")
        gtype = str(g.get("type", "unknown"))
        op_hist[gtype] += 1
        if "operation" in g and gtype in D3D_SOLID_GROUP_TYPES:
            bool_ops[str(g["operation"])] += 1

    ent_hist: Counter[str] = Counter()
    step_refs: list[str] = []
    doc_refs: list[str] = []
    for e in entities.values():
        if not isinstance(e, dict):
            raise ValueError("Invalid Dune 3D document: entity entry must be an object")
        etype = str(e.get("type", "unknown"))
        ent_hist[etype] += 1
        if etype == "step" and isinstance(e.get("path"), str):
            step_refs.append(e["path"])
        elif etype == "document" and isinstance(e.get("path"), str):
            doc_refs.append(e["path"])

    solid_ops = sum(op_hist[k] for k in D3D_SOLID_GROUP_TYPES if k in op_hist)
    sketch_count = op_hist.get("sketch", 0) + op_hist.get("reference", 0)
    unsupported: list[str] = []
    for gtype in sorted(op_hist):
        if gtype not in D3D_SUPPORTED_GROUPS:
            unsupported.append(f"group:{gtype}")
    if ent_hist.get("step", 0) > 0:
        unsupported.append("entity:step(zero_occt_import_stub)")
    if ent_hist.get("document", 0) > 0:
        unsupported.append("entity:document(external_d3ddoc_ref)")
    if ent_hist.get("text", 0) > 0:
        unsupported.append("entity:text")

    if solid_ops == 0:
        static_compat = "sketch_only"
    elif any(u.startswith("group:") for u in unsupported) or ent_hist.get("document", 0) > 0:
        static_compat = "partial_unsupported_group"
    elif ent_hist.get("step", 0) > 0:
        static_compat = "partial_step_ref"
    else:
        static_compat = "supported"

    return {
        "app": "dune3d",
        "size_bytes": len(raw),
        "doc_version": doc.get("version"),
        "group_count": len(groups),
        "feature_count": len(groups),
        "solid_op_count": solid_ops,
        "sketch_count": sketch_count,
        "entity_count": len(entities),
        "constraint_count": len(constraints),
        "op_histogram": dict(sorted(op_hist.items())),
        "combine_histogram": dict(sorted(bool_ops.items())),
        "entity_histogram": dict(sorted(ent_hist.items())),
        "has_external_refs": bool(step_refs or doc_refs),
        "external_refs": sorted(set(step_refs + doc_refs)),
        "unsupported_ops": unsupported,
        "static_compat": static_compat,
        "complexity_tier": classify_tier(len(groups), len(raw)),
    }


def _parse_xml_safe(xml_bytes: bytes) -> ET.Element:
    """Parse XML while failing closed on DTD / ENTITY declarations (XXE / billion-laughs guard)."""
    if _XML_FORBIDDEN_DECL_RE.search(xml_bytes):
        raise ValueError("Unsafe XML: DOCTYPE / ENTITY declarations are forbidden")

    parser = expat.ParserCreate()

    def _forbid(*_args: Any, **_kwargs: Any) -> None:
        raise ValueError("Unsafe XML: DTD / entity declaration rejected by expat guard")

    parser.StartDoctypeDeclHandler = _forbid
    parser.EntityDeclHandler = _forbid
    parser.UnparsedEntityDeclHandler = _forbid
    parser.NotationDeclHandler = _forbid
    try:
        parser.Parse(xml_bytes, True)
    except expat.ExpatError as exc:
        raise ValueError(f"Malformed Document.xml: {exc}") from exc

    try:
        return ET.fromstring(xml_bytes)
    except ET.ParseError as exc:
        raise ValueError(f"Malformed Document.xml: {exc}") from exc


def inspect_freecad_bytes(raw: bytes, max_doc_xml_bytes: int = MAX_DOC_XML_BYTES) -> dict[str, Any]:
    """Parse FreeCAD `.FCStd` ZIP `Document.xml` bytes and return metrics."""
    try:
        zf_ctx = zipfile.ZipFile(io.BytesIO(raw), "r")
    except zipfile.BadZipFile as exc:
        raise ValueError(f"Invalid .FCStd ZIP archive: {exc}") from exc

    with zf_ctx as zf:
        names = zf.namelist()
        if "Document.xml" not in names:
            raise ValueError("Invalid .FCStd archive: missing Document.xml")
        info = zf.getinfo("Document.xml")
        if info.file_size > max_doc_xml_bytes:
            raise ValueError(
                f"Document.xml uncompressed size {info.file_size} B exceeds cap {max_doc_xml_bytes} B"
            )
        with zf.open("Document.xml", "r") as fp:
            xml_bytes = fp.read(max_doc_xml_bytes + 1)
        if len(xml_bytes) > max_doc_xml_bytes:
            raise ValueError(
                f"Document.xml stream exceeded cap {max_doc_xml_bytes} B (possible zip-bomb)"
            )
        brep_entries = [n for n in names if n.lower().endswith(".brp")]

    root = _parse_xml_safe(xml_bytes)
    objs = root.findall(".//Objects/Object")
    all_types: Counter[str] = Counter()
    op_hist: Counter[str] = Counter()
    solid_feature_count = 0
    csg_supported_count = 0
    part_design_count = 0
    ext_links = 0

    for obj in objs:
        otype = obj.attrib.get("type", "unknown")
        all_types[otype] += 1
        if otype == "App::Link":
            ext_links += 1
        if otype.startswith(FC_SOLID_PREFIXES):
            short = otype.split("::", 1)[-1]
            op_hist[short] += 1
            if otype not in FC_NON_SOLID_HELPERS:
                solid_feature_count += 1
                if otype in FC_CSG_PRIMITIVES or otype in FC_CSG_BOOLEANS:
                    csg_supported_count += 1
                if otype.startswith("PartDesign::"):
                    part_design_count += 1

    # Count sketch constraints if embedded in ObjectData
    n_constraints = 0
    for prop in root.findall(".//ObjectData/Object/Properties/Property"):
        if prop.attrib.get("name") == "Constraints":
            clist = prop.find("ConstraintList")
            if clist is not None and clist.attrib.get("count", "").isdigit():
                n_constraints += int(clist.attrib["count"])

    sketch_count = all_types.get("Sketcher::SketchObject", 0)
    total_part_objs = sum(
        cnt for t, cnt in all_types.items() if t.startswith(FC_SOLID_PREFIXES)
    )
    feature_count = solid_feature_count + sketch_count

    unsupported: list[str] = []
    for otype in sorted(all_types):
        if (
            otype.startswith(FC_SOLID_PREFIXES)
            and otype not in FC_NON_SOLID_HELPERS
            and otype not in FC_CSG_PRIMITIVES
            and otype not in FC_CSG_BOOLEANS
        ):
            unsupported.append(otype)

    if solid_feature_count == 0:
        static_compat = "sketch_only"
    elif not unsupported and csg_supported_count > 0:
        static_compat = "supported"
    elif csg_supported_count > 0:
        static_compat = "partial_csg_subgraph"
    else:
        static_compat = "occt_stock_only_adapter_gap"

    program_version = root.attrib.get("ProgramVersion", "")

    return {
        "app": "freecad",
        "size_bytes": len(raw),
        "program_version": program_version,
        "object_count": len(objs),
        "group_count": total_part_objs,
        "feature_count": feature_count,
        "solid_op_count": solid_feature_count,
        "csg_verified_op_count": csg_supported_count,
        "partdesign_op_count": part_design_count,
        "sketch_count": sketch_count,
        "entity_count": len(brep_entries),
        "constraint_count": n_constraints,
        "op_histogram": dict(sorted(op_hist.items())),
        "has_external_refs": ext_links > 0,
        "external_refs": [f"App::Link x{ext_links}"] if ext_links > 0 else [],
        "unsupported_ops": unsupported,
        "static_compat": static_compat,
        "complexity_tier": classify_tier(feature_count, len(raw)),
    }


def inspect_bytes(raw: bytes, app: str) -> dict[str, Any]:
    """Inspect CAD file bytes for the specified CAD application."""
    if app == "solvespace":
        res = inspect_solvespace_bytes(raw)
    elif app == "dune3d":
        res = inspect_dune3d_bytes(raw)
    elif app == "freecad":
        res = inspect_freecad_bytes(raw)
    else:
        raise ValueError(f"Unknown CAD app: {app}")
    res["sha256"] = hashlib.sha256(raw).hexdigest()
    return res


def inspect_file(
    path: str | Path,
    app: str | None = None,
    max_bytes: int = MAX_INSPECT_FILE_BYTES,
) -> dict[str, Any]:
    """Inspect a local CAD file on disk with upfront file-size cap."""
    p = Path(path)
    resolved_app = app or detect_app_from_path(p)
    st_size = p.stat().st_size
    if st_size > max_bytes:
        raise ValueError(
            f"CAD file {p} size {st_size} B exceeds inspect cap {max_bytes} B"
        )
    raw = p.read_bytes()
    if len(raw) > max_bytes:
        raise ValueError(
            f"CAD file {p} read size {len(raw)} B exceeds inspect cap {max_bytes} B"
        )
    res = inspect_bytes(raw, resolved_app)
    res["path"] = str(p)
    return res


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Static zero-dependency inspector for .slvs, .d3ddoc, and .FCStd CAD files."
    )
    ap.add_argument("files", nargs="+", help="One or more local CAD file paths")
    ap.add_argument(
        "--app",
        choices=["solvespace", "dune3d", "freecad"],
        default=None,
        help="Override CAD app detection",
    )
    ap.add_argument("--json", action="store_true", help="Emit full JSON output")
    args = ap.parse_args(argv)

    results = [inspect_file(f, app=args.app) for f in args.files]
    if args.json:
        print(json.dumps(results if len(results) > 1 else results[0], indent=2))
        return 0

    for r in results:
        print(f"File: {r['path']} ({r['app']})")
        print(
            f"  size={r['size_bytes']} B  tier={r['complexity_tier']}  "
            f"features={r['feature_count']}  solid_ops={r['solid_op_count']}  "
            f"sketches={r['sketch_count']}  entities={r['entity_count']}  "
            f"constraints={r['constraint_count']}"
        )
        print(f"  sha256={r['sha256']}")
        print(f"  ops={r['op_histogram']}")
        print(f"  static_compat={r['static_compat']}  external_refs={r['has_external_refs']}")
        if r["unsupported_ops"]:
            print(f"  adapter_gaps={r['unsupported_ops']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
