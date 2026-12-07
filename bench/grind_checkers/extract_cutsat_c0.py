#!/usr/bin/env python3
"""Extract the 36 C0 functions of liaModule into a standalone C99 translation unit."""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
BN_PRIMS = [
    "bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed", "bn_cmp",
    "bn_add", "bn_add_one", "bn_sub", "bn_mul", "bn_divmod",
]

def unescape(raw: str) -> str:
    return raw.replace('\\"', '"').replace("\\n", "\n").replace("\\t", "\t").replace("\\\\", "\\")

def extract_c0_blocks(path: pathlib.Path):
    txt = path.read_text()
    blocks = []
    for m in re.finditer(r'(?:c0_module!|c0!|rt_r1_c0!)\s+[A-Za-z0-9_]+\s+"((?:\\.|[^"\\])*)"', txt, re.S):
        blocks.append(unescape(m.group(1)))
    return blocks

def extract_named_fns(src: str, names: list[str]) -> list[str]:
    out = []
    for name in names:
        m = re.search(rf'^(?:u64|i64|void)\s+{re.escape(name)}\s*\([^{{]*\{{', src, re.M)
        if not m:
            raise RuntimeError(f"function {name} not found in LcnfC0BigNum.lean")
        pos = m.end() - 1
        depth = 0
        i = pos
        while i < len(src):
            if src[i] == '{':
                depth += 1
            elif src[i] == '}':
                depth -= 1
                if depth == 0:
                    out.append(src[m.start():i + 1])
                    break
            i += 1
    return out

def main():
    out_path = pathlib.Path(sys.argv[1])
    bn_blocks_raw = extract_c0_blocks(ROOT / "LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean")
    bn_src = "\n".join(bn_blocks_raw)
    bn_fns = extract_named_fns(bn_src, BN_PRIMS)
    fast_blocks = extract_c0_blocks(ROOT / "LeanQbe/T/Examples/GrindCheckers/Cutsat/ProgramFast.lean")
    bn_lia_blocks = extract_c0_blocks(ROOT / "LeanQbe/T/Examples/GrindCheckers/Cutsat/ProgramBn.lean")

    all_code = '#include "c0.h"\n\n' + "\n\n".join(bn_fns + fast_blocks + bn_lia_blocks) + "\n"
    out_path.write_text(all_code)
    print(f"Extracted {len(bn_fns)} bn + {len(fast_blocks)} fast + {len(bn_lia_blocks)} bn_lia -> {out_path}", file=sys.stderr)

if __name__ == "__main__":
    main()
