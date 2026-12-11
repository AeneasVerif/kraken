#!/usr/bin/env python3
"""Unified verified-C0-to-C99 extractor for `GrindCheckers` benchmark drivers.

Supports:
  - `extract_cutsat_c0.py <out.c>` (legacy positional CLI; defaults to `--suite cutsat`)
  - `extract_cutsat_c0.py --suite {ac,cc,lfk_order,cutsat,field} [--root ROOT] --out <out.c>`
"""
from __future__ import annotations

import argparse
import pathlib
import sys

DEFAULT_ROOT = pathlib.Path(__file__).resolve().parents[2]
SCRIPTS_PERF_DIR = DEFAULT_ROOT / "scripts" / "perf"
if str(SCRIPTS_PERF_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_PERF_DIR))

import c0_extract_common as cec0  # noqa: E402

C0_BLOCK_RE = cec0.make_c0_block_re(
    ("grind_c0!", "c0_module!", "c0!", "rt_r1_c0!", "field_c0!", "ac_c0!", "cc_c0!", "lfk_c0!", "order_c0!", "lia_fast_c0!", "lia_bn_c0!", "crp_c0!", "bvpoly_c0!"),
    allow_parens=False,
)
_BN7 = ("bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed", "bn_cmp", "bn_add", "bn_mul")
_BN10 = (*_BN7[:6], "bn_add_one", "bn_sub", "bn_mul", "bn_divmod")
SUITE_CONFIG: dict[str, tuple[tuple[str, ...], tuple[str, ...]]] = {
    "ac": ((), ("LeanQbe/T/Examples/GrindCheckers/AC/Program.lean",)),
    "cc": ((), ("LeanQbe/T/Examples/GrindCheckers/CC/Program.lean",)),
    "lfk_order": (_BN7, ("LeanQbe/T/Examples/GrindCheckers/Linarith/LfkProgram.lean", "LeanQbe/T/Examples/GrindCheckers/Linarith/OrderProgram.lean")),
    "cutsat": (_BN10, ("LeanQbe/T/Examples/GrindCheckers/Cutsat/ProgramFast.lean", "LeanQbe/T/Examples/GrindCheckers/Cutsat/ProgramBn.lean")),
    "field": ((*(_BN7[:6]), "bn_sub", "bn_mul", "bn_divmod"), ("LeanQbe/T/Examples/GrindCheckers/Field/Program.lean",)),
}
unescape = cec0.unescape_lean_c0_str


def extract_c0_blocks(path: pathlib.Path) -> list[str]:
    blocks = [body for _, _, body in cec0.iter_c0_blocks(path.read_text(encoding="utf-8"), C0_BLOCK_RE)]
    if not blocks:
        raise RuntimeError(f"no C0 block found in {path}")
    return blocks


def extract_named_fns(src: str, names: tuple[str, ...]) -> list[str]:
    return cec0.extract_named_c_fns(src, names, ret_types="u64|i64|void", preserve_source_order=False, source_desc="LcnfC0BigNum.lean")


def extract_suite_c0(root: pathlib.Path, suite: str) -> str:
    bn_names, rel_files = SUITE_CONFIG[suite]
    parts = [f'#include "c0.h"\n{cec0.C0_DIAG_IGNORED_PRAGMAS}']
    if bn_names:
        parts.extend(cec0.extract_bn_c0(root, bn_names, dest=None, block_re=C0_BLOCK_RE, preserve_source_order=False))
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
