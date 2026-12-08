#!/usr/bin/env python3
"""Unified verified-C0-to-C99 extractor for `GrindCheckers` benchmark drivers.

Supports:
  - `extract_cutsat_c0.py <out.c>` (legacy positional CLI; defaults to `--suite cutsat`)
  - `extract_cutsat_c0.py --suite {ac,cc,lfk_order,cutsat,field} [--root ROOT] --out <out.c>`
"""
from __future__ import annotations

import argparse
import pathlib
import re
import sys

DEFAULT_ROOT = pathlib.Path(__file__).resolve().parents[2]

C0_BLOCK_RE = re.compile(
    r'(?:grind_c0!|c0_module!|c0!|rt_r1_c0!|field_c0!|ac_c0!|cc_c0!|lfk_c0!|order_c0!|'
    r'lia_fast_c0!|lia_bn_c0!|crp_c0!|bvpoly_c0!)\s+[A-Za-z0-9_]+\s+"((?:\\.|[^"\\])*)"',
    re.S,
)

SUITE_CONFIG: dict[str, tuple[tuple[str, ...], tuple[str, ...]]] = {
    "ac": ((), ("LeanQbe/T/Examples/GrindCheckers/AC/Program.lean",)),
    "cc": ((), ("LeanQbe/T/Examples/GrindCheckers/CC/Program.lean",)),
    "lfk_order": (
        ("bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed", "bn_cmp", "bn_add", "bn_mul"),
        (
            "LeanQbe/T/Examples/GrindCheckers/Linarith/LfkProgram.lean",
            "LeanQbe/T/Examples/GrindCheckers/Linarith/OrderProgram.lean",
        ),
    ),
    "cutsat": (
        (
            "bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed", "bn_cmp",
            "bn_add", "bn_add_one", "bn_sub", "bn_mul", "bn_divmod",
        ),
        (
            "LeanQbe/T/Examples/GrindCheckers/Cutsat/ProgramFast.lean",
            "LeanQbe/T/Examples/GrindCheckers/Cutsat/ProgramBn.lean",
        ),
    ),
    "field": (
        (
            "bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed", "bn_cmp",
            "bn_add", "bn_sub", "bn_mul", "bn_divmod",
        ),
        ("LeanQbe/T/Examples/GrindCheckers/Field/Program.lean",),
    ),
}


def unescape(raw: str) -> str:
    return (
        raw.replace('\\"', '"')
        .replace("\\n", "\n")
        .replace("\\t", "\t")
        .replace("\\\\", "\\")
    )


def extract_c0_blocks(path: pathlib.Path) -> list[str]:
    txt = path.read_text(encoding="utf-8")
    blocks = [unescape(m.group(1)) for m in C0_BLOCK_RE.finditer(txt)]
    if not blocks:
        raise RuntimeError(f"no C0 block found in {path}")
    return blocks


def extract_named_fns(src: str, names: tuple[str, ...]) -> list[str]:
    out: list[str] = []
    for name in names:
        m = re.search(rf"^(?:u64|i64|void)\s+{re.escape(name)}\s*\([^{{]*\{{", src, re.M)
        if not m:
            raise RuntimeError(f"function {name} not found in LcnfC0BigNum.lean")
        depth = 0
        i = m.end() - 1
        while i < len(src):
            if src[i] == "{":
                depth += 1
            elif src[i] == "}":
                depth -= 1
                if depth == 0:
                    out.append(src[m.start() : i + 1])
                    break
            i += 1
    return out


def extract_suite_c0(root: pathlib.Path, suite: str) -> str:
    bn_names, rel_files = SUITE_CONFIG[suite]
    parts: list[str] = [
        '#include "c0.h"\n'
        "#if defined(__clang__) || defined(__GNUC__)\n"
        '#pragma GCC diagnostic ignored "-Wunused-parameter"\n'
        '#pragma GCC diagnostic ignored "-Wunused-variable"\n'
        '#pragma GCC diagnostic ignored "-Wint-to-pointer-cast"\n'
        '#pragma GCC diagnostic ignored "-Wpointer-to-int-cast"\n'
        "#endif"
    ]
    if bn_names:
        bn_src = "\n".join(extract_c0_blocks(root / "LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean"))
        parts.extend(extract_named_fns(bn_src, bn_names))
    for rel in rel_files:
        parts.extend(extract_c0_blocks(root / rel))
    return "\n\n".join(parts) + "\n"


def main(argv: list[str] | None = None) -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("legacy_out", nargs="?", type=pathlib.Path, default=None)
    ap.add_argument("--suite", choices=tuple(SUITE_CONFIG.keys()), default="cutsat")
    ap.add_argument("--root", type=pathlib.Path, default=DEFAULT_ROOT)
    ap.add_argument("--out", type=pathlib.Path, default=None)
    args = ap.parse_args(argv)
    out_path = args.out or args.legacy_out
    if out_path is None:
        ap.error("must specify output path via --out <out.c> or positional <out.c>")
    code = extract_suite_c0(args.root.resolve(), args.suite)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(code, encoding="utf-8")


if __name__ == "__main__":
    main(sys.argv[1:])
