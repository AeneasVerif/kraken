#!/usr/bin/env python3
"""Extract the 27-function verified C0 Field/PolyQ solver (`fieldModule`) to C99.

Extracts:
  1. The 9 verified pure-limb BigNum primitives (`bn_trim`, `bn_copy`, `bn_zero`,
     `bn_cmp_fixed`, `bn_cmp`, `bn_add`, `bn_sub`, `bn_mul`, `bn_divmod`) from
     `LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean`.
  2. The 18 verified Field/PolyQ C0 functions (`fieldLocal`) from
     `LeanQbe/T/Examples/GrindCheckers/Field/Program.lean`.
"""
from __future__ import annotations

import argparse
import pathlib
import re

BN_WANTED: tuple[str, ...] = (
    "bn_trim",
    "bn_copy",
    "bn_zero",
    "bn_cmp_fixed",
    "bn_cmp",
    "bn_add",
    "bn_sub",
    "bn_mul",
    "bn_divmod",
)

C0_BLOCK_RE = re.compile(
    r'(?:rt_r1_c0!|field_c0!)\s+([A-Za-z0-9_]+)\s+"((?:\\.|[^"\\])*)"',
    re.S,
)


def unescape_lean_str(raw: str) -> str:
    return (
        raw.replace('\\"', '"')
        .replace("\\n", "\n")
        .replace("\\t", "\t")
        .replace("\\\\", "\\")
    )


def extract_c_functions(src: str, wanted: set[str]) -> list[tuple[str, str]]:
    lines = src.splitlines()
    found: dict[str, str] = {}
    i, n = 0, len(lines)
    while i < n:
        s = lines[i].strip()
        if not s or s.startswith(("#", "extern ", "typedef ", "static ")):
            i += 1
            continue
        if "{" in s:
            chunk = [lines[i]]
            depth = lines[i].count("{") - lines[i].count("}")
            while depth > 0 and i + 1 < n:
                i += 1
                chunk.append(lines[i])
                depth += lines[i].count("{") - lines[i].count("}")
            text = "\n".join(chunk)
            sig = text[: text.index("{")].strip()
            m = re.match(r"^(?:u64|i64|void)\s+([A-Za-z_]\w*)\s*\(", sig)
            if m and m.group(1) in wanted:
                found[m.group(1)] = text
        i += 1
    missing = [fn for fn in BN_WANTED if fn not in found]
    if missing:
        raise RuntimeError(f"missing BigNum C0 functions: {missing}")
    return [(fn, found[fn]) for fn in BN_WANTED]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=pathlib.Path, required=True)
    ap.add_argument("--out", type=pathlib.Path, required=True)
    args = ap.parse_args()

    root = args.root.resolve()
    bn_txt = (root / "LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean").read_text(encoding="utf-8")
    m_bn = C0_BLOCK_RE.search(bn_txt)
    if not m_bn:
        raise RuntimeError("failed to find rt_r1_c0! block in LcnfC0BigNum.lean")
    bn_fns = extract_c_functions(unescape_lean_str(m_bn.group(2)), set(BN_WANTED))

    fld_txt = (
        root / "LeanQbe/T/Examples/GrindCheckers/Field/Program.lean"
    ).read_text(encoding="utf-8")
    m_fld = C0_BLOCK_RE.search(fld_txt)
    if not m_fld:
        raise RuntimeError("failed to find field_c0! block in Program.lean")
    fld_body = unescape_lean_str(m_fld.group(2))

    parts = ['#include "c0.h"\n', "/* === 9 LcnfC0BigNum pure-limb primitives === */\n"]
    for _, ftext in bn_fns:
        parts.append(ftext + "\n")
    parts.append("/* === 18 GrindCheckers.Field C0 functions === */\n")
    parts.append(fld_body + "\n")

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text("\n".join(parts), encoding="utf-8")


if __name__ == "__main__":
    main()
