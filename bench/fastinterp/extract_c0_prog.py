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

SCRIPTS_PERF_DIR = pathlib.Path(__file__).resolve().parents[2] / "scripts" / "perf"
if str(SCRIPTS_PERF_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_PERF_DIR))

import c0_extract_common as cec0  # noqa: E402

C0_MACRO_RE = cec0.make_c0_block_re(("arisca_c0!", "bitblast_c0!", "cec_c0!", "fastinterp_c0!", "rt_r1_c0!"))
WRAP5_FUEL_RE = re.compile(r"fastinterp_wrap5_fuel_c0!\s+([A-Za-z0-9_]+)\s+([A-Za-z0-9_]+)\s+([A-Za-z0-9_]+)")
WRAP6_RE = re.compile(r"fastinterp_wrap6_c0!\s+([A-Za-z0-9_]+)\s+([A-Za-z0-9_]+)\s+([A-Za-z0-9_]+)")
C0_HEADER_RE = cec0.C0_HEADER_RE
LEAN_STR_DEF_RE = re.compile(r'def\s+(lcnfC0LayoutSrc|lcnfC0RtSrc)\s*:\s*String\s*:=\s*(?:lcnfC0LayoutSrc\s*\+\+\s*)?"((?:\\.|[^"\\])*)"', re.S)

unescape_lean_str, strip_local_includes = cec0.unescape_lean_c0_str, cec0.strip_local_includes


def _extract_wrap_blocks(txt: str) -> list[tuple[int, str, str]]:
    out: list[tuple[int, str, str]] = []
    specs = (
        (WRAP5_FUEL_RE, "u64 a0, u64 a1, u64 work_ptr, u64 work_cap, u64 fuel", "  (void)p2;\n  (void)len2;\n  if (len1 < 16ULL) { return 0ULL; }\n  u64 w = (po + 63ULL) & (~63ULL);\n  if (w - po > n) { return 0ULL; }\n  u64 fuel = 0ULL;\n  memcpy(&fuel, (const void *)(uintptr_t)p1, 8);\n", "p1 + 16ULL, len1 - 16ULL, w, n - (w - po), fuel"),
        (WRAP6_RE, "u64 a0, u64 a1, u64 a2, u64 a3, u64 work_ptr, u64 work_cap", "  if (len1 < 16ULL) { return 0ULL; }\n  u64 w = (po + 63ULL) & (~63ULL);\n  if (w - po > n) { return 0ULL; }\n", "p1 + 16ULL, len1 - 16ULL, p2, len2, w, n - (w - po)"),
    )
    for pat, ext_sig, body_pre, call_args in specs:
        for wm in pat.finditer(txt):
            bname, entry, callee = wm.group(1), wm.group(2), wm.group(3)
            out.append((wm.start(), bname, f"extern u64 {callee}({ext_sig});\n\nu64 {entry}(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {{\n{body_pre}  return {callee}({call_args});\n}}\n"))
    return out


def extract_bundle(root: pathlib.Path, rel_files: list[str], out_file: pathlib.Path, only_blocks: set[str] | None = None) -> None:
    cec0.extract_c0_bundle(root, rel_files, out_file, block_re=C0_MACRO_RE, extra_blocks_fn=_extract_wrap_blocks, only_blocks=only_blocks)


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


_BUNDLES: dict[str, tuple[str, list[str], set[str] | None]] = {
    "arisca": ("arisca_c0.c", [
        *[f"LeanQbe/T/Examples/Arisca/Src/{m}.lean" for m in ("Header", "Parse", "Poly", "Driver")],
        "LeanQbe/T/Examples/FastInterp/AriscaFi.lean",
    ], None),
    "bitblast": ("bitblast_c0.c", [
        "LeanQbe/T/Examples/Bitblast/Src/Header.lean",
        *cec0.BITBLAST_CORE_LEAN_FILES,
        "LeanQbe/T/Examples/FastInterp/BvFi.lean",
    ], None),
    "cec": ("cec_c0.c", [
        *[f"LeanQbe/T/Examples/Cec/Src/{m}.lean" for m in ("Header", "AigStrash", "ConeSat", "ConeSim", "Driver")],
        "LeanQbe/T/Examples/FastInterp/CecFi.lean",
    ], {"cec_hdr", "cec_strash", "cec_cone", "cec_sim", "cec_driver", "cecFi"}),
}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", type=pathlib.Path, required=True)
    ap.add_argument("--out-dir", type=pathlib.Path, required=True)
    ap.add_argument("--target", choices=[*_BUNDLES, "bignum", "all"], default="all")
    args = ap.parse_args()
    root, out_dir = args.root.resolve(), args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    tgts = [*_BUNDLES, "bignum"] if args.target == "all" else [args.target]
    for tgt in tgts:
        if tgt == "bignum":
            extract_bignum(root, out_dir)
        else:
            fname, rels, only = _BUNDLES[tgt]
            extract_bundle(root, rels, out_dir / fname, only_blocks=only)
    return 0


if __name__ == "__main__":
    sys.exit(main())
