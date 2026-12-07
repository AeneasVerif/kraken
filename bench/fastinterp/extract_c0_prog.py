#!/usr/bin/env python3
"""Extract C0 source blocks for non-Kissat C0 benchmark suites into C99 TUs.

Supported targets:
  - arisca   -> <out_dir>/arisca_c0.c
  - bignum   -> <out_dir>/bignum_r0.c, <out_dir>/bignum_r1.c
  - bitblast -> <out_dir>/bitblast_c0.c
  - cec      -> <out_dir>/cec_c0.c
"""
from __future__ import annotations

import argparse
import pathlib
import re
import sys

C0_MACRO_RE = re.compile(
    r'(?:arisca_c0!|bitblast_c0!|cec_c0!|fastinterp_c0!|rt_r1_c0!)'
    r'(?:\s*\([^)]*\))?\s+([A-Za-z0-9_]+)\s+"((?:\\.|[^"\\])*)"',
    re.S,
)
WRAP5_FUEL_RE = re.compile(
    r'fastinterp_wrap5_fuel_c0!\s+([A-Za-z0-9_]+)\s+([A-Za-z0-9_]+)\s+([A-Za-z0-9_]+)'
)
WRAP6_RE = re.compile(
    r'fastinterp_wrap6_c0!\s+([A-Za-z0-9_]+)\s+([A-Za-z0-9_]+)\s+([A-Za-z0-9_]+)'
)
C0_HEADER_RE = re.compile(
    r'c0_header!\s+"([^"]+)"\s+"((?:\\.|[^"\\])*)"',
    re.S,
)
LEAN_STR_DEF_RE = re.compile(
    r'def\s+(lcnfC0LayoutSrc|lcnfC0RtSrc)\s*:\s*String\s*:=\s*'
    r'(?:lcnfC0LayoutSrc\s*\+\+\s*)?"((?:\\.|[^"\\])*)"',
    re.S,
)


def unescape_lean_str(raw: str) -> str:
    return (
        raw.replace('\\"', '"')
        .replace("\\n", "\n")
        .replace("\\t", "\t")
        .replace("\\\\", "\\")
    )


def strip_local_includes(src: str, hdr_names: set[str]) -> str:
    out: list[str] = []
    for ln in src.splitlines():
        m = re.match(r'^\s*#include\s+"([^"]+)"\s*$', ln)
        if m and m.group(1) in hdr_names:
            continue
        out.append(ln)
    return "\n".join(out)


def extract_bundle(
    root: pathlib.Path,
    rel_files: list[str],
    out_file: pathlib.Path,
    only_blocks: set[str] | None = None,
) -> None:
    headers: dict[str, str] = {}
    blocks: list[tuple[str, str]] = []
    for rel in rel_files:
        txt = (root / rel).read_text(encoding="utf-8")
        for hm in C0_HEADER_RE.finditer(txt):
            headers[hm.group(1)] = unescape_lean_str(hm.group(2))
        file_blocks: list[tuple[int, str, str]] = []
        for bm in C0_MACRO_RE.finditer(txt):
            file_blocks.append((bm.start(), bm.group(1), unescape_lean_str(bm.group(2))))
        for wm in WRAP5_FUEL_RE.finditer(txt):
            bname, entry, callee = wm.group(1), wm.group(2), wm.group(3)
            wsrc = (
                f"extern u64 {callee}(u64 a0, u64 a1, u64 work_ptr, u64 work_cap, u64 fuel);\n\n"
                f"u64 {entry}(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {{\n"
                "  (void)p2;\n"
                "  (void)len2;\n"
                "  if (len1 < 16ULL) { return 0ULL; }\n"
                "  u64 w = (po + 63ULL) & (~63ULL);\n"
                "  if (w - po > n) { return 0ULL; }\n"
                "  u64 fuel = 0ULL;\n"
                "  memcpy(&fuel, (const void *)(uintptr_t)p1, 8);\n"
                f"  return {callee}(p1 + 16ULL, len1 - 16ULL, w, n - (w - po), fuel);\n"
                "}\n"
            )
            file_blocks.append((wm.start(), bname, wsrc))
        for wm in WRAP6_RE.finditer(txt):
            bname, entry, callee = wm.group(1), wm.group(2), wm.group(3)
            wsrc = (
                f"extern u64 {callee}(u64 a0, u64 a1, u64 a2, u64 a3, u64 work_ptr, u64 work_cap);\n\n"
                f"u64 {entry}(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {{\n"
                "  if (len1 < 16ULL) { return 0ULL; }\n"
                "  u64 w = (po + 63ULL) & (~63ULL);\n"
                "  if (w - po > n) { return 0ULL; }\n"
                f"  return {callee}(p1 + 16ULL, len1 - 16ULL, p2, len2, w, n - (w - po));\n"
                "}\n"
            )
            file_blocks.append((wm.start(), bname, wsrc))
        for _, bname, bbody in sorted(file_blocks, key=lambda x: x[0]):
            if only_blocks is not None and bname not in only_blocks:
                continue
            blocks.append((bname, bbody))
    if not blocks:
        raise RuntimeError(f"no C0 blocks extracted for {out_file}")
    hdr_set = set(headers.keys())
    parts: list[str] = ['#include "c0.h"\n']
    for hname, hbody in headers.items():
        parts.append(f"/* === {hname} === */\n{hbody}\n")
    for bname, bbody in blocks:
        cleaned = strip_local_includes(bbody, hdr_set)
        parts.append(f"/* === block {bname} === */\n{cleaned}\n")
    out_file.write_text("\n".join(parts), encoding="utf-8")


BIGNUM_FI_C99 = r"""
/* Exact C99 translation of `bignumFiFn` (`BigNumFiPrepass.lean:133-209`). */
extern u64 bn_mul(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_add(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern void bn_divmod(u64 a, u64 na, u64 b, u64 nb, u64 q_out, u64 r_out);

void lcnf_panic(u64 rt, u64 code) {
  (void)rt;
  (void)code;
  __builtin_trap();
}

u64 bignum_fi(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {
  if (len1 < 16ULL) return 0ULL;
  u64 b1 = len1 - 16ULL;
  if ((b1 & 7ULL) != 0ULL) return 0ULL;
  if ((len2 & 7ULL) != 0ULL) return 0ULL;
  u64 w = (po + 63ULL) & ~63ULL;
  u64 pad = w - po;
  if (n < pad) return 0ULL;
  u64 cap = (n - pad) >> 3;
  u64 na = b1 >> 3;
  u64 nb = len2 >> 3;
  u64 a = p1 + 16ULL;
  u64 op = 0ULL;
  memcpy(&op, (const void *)(uintptr_t)p1, 8);
  if (op == 0ULL) {
    if (cap < na + nb) return 0ULL;
    return bn_mul(a, na, p2, nb, w);
  }
  if (op == 1ULL) {
    if (cap < na + 1ULL || cap < nb + 1ULL) return 0ULL;
    return bn_add(a, na, p2, nb, w);
  }
  if (op == 2ULL) {
    if (na == 0ULL || nb == 0ULL || cap < na + nb) return 0ULL;
    u64 top_b = 0ULL;
    memcpy(&top_b, (const void *)(uintptr_t)(p2 + ((nb - 1ULL) << 3)), 8);
    if (top_b == 0ULL) return 0ULL;
    bn_divmod(a, na, p2, nb, w, w + (na << 3));
    return 1ULL;
  }
  return 0ULL;
}
"""


def extract_bignum(root: pathlib.Path, out_dir: pathlib.Path) -> None:
    rt_txt = (root / "LeanQbe/T/LeanLCNF/LcnfC0Rt.lean").read_text(encoding="utf-8")
    defs = {m.group(1): unescape_lean_str(m.group(2)) for m in LEAN_STR_DEF_RE.finditer(rt_txt)}
    if "lcnfC0LayoutSrc" not in defs or "lcnfC0RtSrc" not in defs:
        raise RuntimeError("failed to extract lcnfC0LayoutSrc / lcnfC0RtSrc")
    r0_src = '#include "c0.h"\n' + defs["lcnfC0LayoutSrc"] + "\n" + defs["lcnfC0RtSrc"] + "\n"
    (out_dir / "bignum_r0.c").write_text(r0_src, encoding="utf-8")

    extract_bundle(
        root,
        ["LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean"],
        out_dir / "bignum_r1.c",
    )
    with (out_dir / "bignum_r1.c").open("a", encoding="utf-8") as f:
        f.write(BIGNUM_FI_C99)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=pathlib.Path, required=True)
    ap.add_argument("--out-dir", type=pathlib.Path, required=True)
    ap.add_argument(
        "--target",
        choices=["arisca", "bignum", "bitblast", "cec", "all"],
        default="all",
    )
    args = ap.parse_args()
    root = args.root.resolve()
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    tgts = ["arisca", "bignum", "bitblast", "cec"] if args.target == "all" else [args.target]

    if "arisca" in tgts:
        extract_bundle(
            root,
            [
                "LeanQbe/T/Examples/Arisca/Src/Header.lean",
                "LeanQbe/T/Examples/Arisca/Src/Parse.lean",
                "LeanQbe/T/Examples/Arisca/Src/Poly.lean",
                "LeanQbe/T/Examples/Arisca/Src/Driver.lean",
                "LeanQbe/T/Examples/FastInterp/AriscaFi.lean",
            ],
            out_dir / "arisca_c0.c",
        )
    if "bignum" in tgts:
        extract_bignum(root, out_dir)
    if "bitblast" in tgts:
        extract_bundle(
            root,
            [
                "LeanQbe/T/Examples/Bitblast/Src/Header.lean",
                "LeanQbe/T/Examples/Bitblast/Src/Validate.lean",
                "LeanQbe/T/Examples/Bitblast/Src/Aig.lean",
                "LeanQbe/T/Examples/Bitblast/Src/Tseitin.lean",
                "LeanQbe/T/Examples/Bitblast/Src/OpsCore.lean",
                "LeanQbe/T/Examples/Bitblast/Src/OpsShiftMul.lean",
                "LeanQbe/T/Examples/Bitblast/Src/OpsDivCpop.lean",
                "LeanQbe/T/Examples/Bitblast/Src/Driver.lean",
                "LeanQbe/T/Examples/FastInterp/BvFi.lean",
            ],
            out_dir / "bitblast_c0.c",
        )
    if "cec" in tgts:
        extract_bundle(
            root,
            [
                "LeanQbe/T/Examples/Cec/Src/Header.lean",
                "LeanQbe/T/Examples/Cec/Src/AigStrash.lean",
                "LeanQbe/T/Examples/Cec/Src/ConeSat.lean",
                "LeanQbe/T/Examples/Cec/Src/ConeSim.lean",
                "LeanQbe/T/Examples/Cec/Src/Driver.lean",
                "LeanQbe/T/Examples/FastInterp/CecFi.lean",
            ],
            out_dir / "cec_c0.c",
            only_blocks={
                "cec_hdr",
                "cec_strash",
                "cec_cone",
                "cec_sim",
                "cec_driver",
                "cecFi",
            },
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
