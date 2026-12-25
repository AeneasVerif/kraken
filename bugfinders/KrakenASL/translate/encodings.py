#!/usr/bin/env python3
"""Generate bugfinders/KrakenASL/Generated/Encodings.lean: each class's encodings, from Arm's instruction XML.

For every instruction class in `roots.txt` (a function `instr_<page>[_iclass_<class>]` of herdtools7's
bundler), reads the class's `<iclass>` in `<page>.xml` and writes, per encoding, its name and the
bits it fixes as a (mask, value) pair: the class's register diagram's constant bits, overlaid with
the encoding's own. A word belongs to an encoding when `word &&& mask = value` and the word is in
none of the encoding's exclusions. The bits are taken from the XML mechanically (a bit is fixed when
the diagram gives it as `0` or `1`; `(0)` and `(1)`, the "should be" bits, are fixed too, as the
spec's decode treats a word without them as CONSTRAINED UNPREDICTABLE, outside what KrakenASL
claims).

The exclusions are Arm's constraints on a field, kept as data (each a (mask, value) pair that the
word must not match), not folded into the pairs: a diagram cell `!= 11xxx` (in the class's or the
encoding's diagram), and the encoding index's `<decode_constraint>`s on the encoding's class
(`F != 'k'`, or `!(F == 'k' && ...)`; any other form is an error).

Usage: encodings.py ISA_DIR ROOTS OUT.lean   (run by prepare.py)
"""

import re
import sys
import xml.etree.ElementTree as ET
from pathlib import Path


def read_names(path):
    return [l.split("#")[0].strip() for l in Path(path).read_text().splitlines()
            if l.split("#")[0].strip()]


def fixed(boxes, strict=False):
    """The bits `boxes` fix, as (mask, value). With `strict`, the "should be" bits `(0)` and `(1)`
    are not counted as fixed."""
    mask = val = 0
    for b in boxes:
        hi, w = int(b.get("hibit")), int(b.get("width", "1"))
        cs = [c.text for c in b.findall("c")]
        if len(cs) != w:
            continue  # a field (one cell spanning it), or a constraint such as "!= 000"
        for k, t in enumerate(cs):
            t = t or ""
            if not strict:
                t = t.strip("()")
            if t in ("0", "1"):
                mask |= 1 << (hi - k)
                val |= int(t) << (hi - k)
    return mask, val


def excluded(boxes):
    """The diagram cells `!= pattern` of `boxes`, as (mask, value) pairs a word must not match."""
    out = []
    for b in boxes:
        hi, w = int(b.get("hibit")), int(b.get("width", "1"))
        for c in b.findall("c"):
            t = (c.text or "").strip()
            if not t.startswith("!="):
                continue
            pat = t[2:].strip()
            if len(pat) != w or set(pat) - set("01x"):
                sys.exit(f"encodings.py: unexpected constraint cell {t!r}")
            out.append(pattern(hi, pat))
    return out


def pattern(hi, pat):
    """The (mask, value) of the bit pattern `pat` (of `0`, `1`, `x`) with top bit `hi`."""
    m = v = 0
    for k, ch in enumerate(pat):
        if ch in "01":
            m |= 1 << (hi - k)
            v |= int(ch) << (hi - k)
    return m, v


def index_constraints(isa):
    """The encoding index's `<decode_constraint>`s, by encoding name: each a (mask, value) pair a
    word of the encoding must not match."""
    out = {}
    root = ET.parse(Path(isa, "encodingindex.xml")).getroot()
    for sect in root.iter("iclass_sect"):
        dcs = sect.find("decode_constraints")
        if dcs is None:
            continue
        fields = {b.get("name"): (int(b.get("hibit")), int(b.get("width", "1")))
                  for b in sect.find("regdiagram").findall("box") if b.get("name")}
        ex = []
        for dc in dcs.findall("decode_constraint"):
            c = dc.get("name")
            m = re.fullmatch(r"\s*(\w+)\s*!=\s*'([01x]+)'\s*", c)
            if m:
                terms = [m.groups()]
            else:
                m = re.fullmatch(r"\s*!\((.*)\)\s*", c)
                terms = [re.fullmatch(r"\s*(\w+)\s*==\s*'([01x]+)'\s*", t) for t in
                         (m.group(1).split("&&") if m else [])]
                if not m or not all(terms):
                    sys.exit(f"encodings.py: unexpected decode constraint {c!r}")
                terms = [t.groups() for t in terms]
            mask = val = 0
            for name, pat in terms:
                hi, w = fields[name]
                if len(pat) != w:
                    sys.exit(f"encodings.py: decode constraint {c!r}: width of {name}")
                pm, pv = pattern(hi, pat)
                mask, val = mask | pm, val | pv
            ex.append((mask, val))
        for tr in sect.iter("tr"):
            if tr.get("encname"):
                out.setdefault(tr.get("encname"), []).extend(ex)
    return out


def class_encodings(isa, fname, constraints):
    stem, _, rest = fname[len("instr_"):].partition("_iclass_")
    root = ET.parse(Path(isa, f"{stem}.xml")).getroot()
    ics = root.findall("./classes/iclass")
    if rest:
        ics = [ic for ic in ics if ic.get("id") == "iclass_" + rest]
    if len(ics) != 1:
        sys.exit(f"encodings.py: cannot find the class of {fname}")
    ic = ics[0]
    bm, bv = fixed(ic.find("regdiagram").findall("box"))
    bx = excluded(ic.find("regdiagram").findall("box"))
    out = []
    for e in ic.findall("encoding"):
        m, v = fixed(e.findall("box"))
        ex = bx + excluded(e.findall("box")) + constraints.get(e.get("name"), [])
        out.append((e.get("name"), bm | m, (bv & ~m) | v, ex))
    if not out:
        sys.exit(f"encodings.py: {fname} has no encodings")
    return out


def all_encodings(isa, constraints):
    """Every encoding of every instruction page (not alias pages) in the XML, with only its
    strictly fixed bits and its exclusions, so that each matches at least the words the spec
    decodes to it."""
    out = []
    for f in sorted(Path(isa).glob("*.xml")):
        root = ET.parse(f).getroot()
        if root.tag != "instructionsection" or root.get("type") != "instruction":
            continue
        for ic in root.findall("./classes/iclass"):
            bm, bv = fixed(ic.find("regdiagram").findall("box"), strict=True)
            bx = excluded(ic.find("regdiagram").findall("box"))
            for e in ic.findall("encoding"):
                m, v = fixed(e.findall("box"), strict=True)
                ex = bx + excluded(e.findall("box")) + constraints.get(e.get("name"), [])
                out.append((e.get("name"), bm | m, (bv & ~m) | v, ex))
    return out


def lean_enc(n, m, v, ex):
    """An `Encoding` literal."""
    xs = ", ".join(f"(0x{a:08x}#32, 0x{b:08x}#32)" for a, b in ex)
    return f'⟨"{n}", 0x{m:08x}#32, 0x{v:08x}#32, [{xs}]⟩'


def lean_id(s):
    return s if s.replace("_", "").isalnum() and s[0].isalpha() else f"«{s}»"


def main():
    isa, roots, outp = sys.argv[1:4]
    lines = [
        "module",
        "",
        "public import KrakenASL.Generated.Spec",
        "",
        "/-! Generated by bugfinders/KrakenASL/translate/encodings.py from Arm's instruction XML; do not edit. -/",
        "",
        "@[expose] public section",
        "",
        "namespace KrakenASL.Spec",
        "",
        "/-- An encoding of a class: its name in Arm's XML, the bits it fixes, and its exclusions:",
        "Arm's constraints on its fields (a diagram cell such as `!= 11xxx`, or a `<decode_constraint>`",
        "of the encoding index), each a (mask, value) pair that a word of the encoding does not match. -/",
        "structure Encoding where",
        "  name : String",
        "  mask : BitVec 32",
        "  value : BitVec 32",
        "  excl : List (BitVec 32 × BitVec 32)",
        "  deriving Repr, DecidableEq",
        "",
        "/-- Whether `w` is an instance of the encoding: it has the fixed bits and is in no exclusion. -/",
        "def Encoding.matches (e : Encoding) (w : BitVec 32) : Bool :=",
        "  w &&& e.mask == e.value && e.excl.all (fun x => w &&& x.1 != x.2)",
        "",
        "/-- The class's encodings. -/",
        "def Cls.encodings : Cls → List Encoding",
    ]
    constraints = index_constraints(isa)
    for f in read_names(roots):
        encs = ", ".join(lean_enc(*e) for e in class_encodings(isa, f, constraints))
        lines.append(f"  | .{lean_id(f)} => [{encs}]")
    lines += [
        "",
        "/-- Every A64 encoding in Arm's XML (instruction pages, not aliases), with only the bits it",
        "fixes strictly (not the \"should be\" bits) and its exclusions, so each matches every word",
        "the spec decodes to it, and possibly more. -/",
    ]
    # In parts, as one list literal of thousands of elements exceeds Lean's recursion limit.
    encs = all_encodings(isa, constraints)
    parts = [encs[i:i + 128] for i in range(0, len(encs), 128)]
    defs = []
    for k, part in enumerate(parts):
        defs += [f"def Encoding.all{k} : List Encoding := ["]
        defs += [f"  {lean_enc(*e)}," for e in part]
        defs[-1] = defs[-1].rstrip(",")
        defs += ["]", ""]
    lines[-5:-5] = []
    doc = lines[-4:]
    del lines[-4:]
    lines += defs + doc
    lines += ["def Encoding.all : List Encoding :=",
              "  " + " ++ ".join(f"Encoding.all{k}" for k in range(len(parts)))]
    lines += ["", "end KrakenASL.Spec", ""]
    Path(outp).write_text("\n".join(lines))


if __name__ == "__main__":
    main()
