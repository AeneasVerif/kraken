"""Harvest emitted assembly programs and unique instructions from leanqbe / leanqbe-arm64."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Dict, List, Optional, Tuple

if __package__:
    from . import common
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import common  # type: ignore[no-redef]

_X64_CTRL_MNEMS = {"call", "callq", "jmp", "jmpq", "ret", "retq"}
_ARM64_CTRL_MNEMS = {"b", "bl", "blr", "br", "ret", "cbz", "cbnz", "tbz", "tbnz", "adr", "adrp"}
MEM_WRITE_MNEMONICS = {"str", "stur", "stp", "strb", "sturb", "strh", "sturh"}

_X64_REG_RE = re.compile(
    r"%(?:r(?:1[0-5]|[89])[dwb]?|[re]?(?:[abcd]x|[sd]i|[sb]p)|[abcd][hl]|(?:si|di|sp|bp)l|[xyz]mm\d+)\b"
)
_ARM64_REG_RE = re.compile(r"\b([xw])(?:[12]\d|30|\d)\b|\b(sp|wzr|xzr)\b|\b([vqdbhs])(?:[12]\d|3[01]|\d)\b")


def leanqbe_bin(arch: str) -> Tuple[Path, Path]:
    name = "leanqbe" if arch == "x64" else "leanqbe-arm64"
    bin_root = common.resolve_bin_root(name)
    return bin_root / ".lake/build/bin" / name, bin_root


def list_programs(arch: str) -> List[str]:
    bin_path, cwd = leanqbe_bin(arch)
    out = subprocess.check_output([str(bin_path), "--list"], text=True, timeout=60, cwd=cwd)
    return [p.strip() for p in out.splitlines() if p.strip()]


def emit_program(arch: str, prog: str, out_dir: Optional[Path] = None) -> str:
    bin_path, cwd = leanqbe_bin(arch)
    out = subprocess.check_output([str(bin_path), prog], text=True, timeout=60, cwd=cwd)
    if out_dir is not None:
        progs_dir = out_dir / "progs"
        progs_dir.mkdir(parents=True, exist_ok=True)
        (progs_dir / f"{prog}.{arch}.s").write_text(out)
    return out


def harvest_programs(arch: str, out_dir: Optional[Path] = None) -> Dict[str, str]:
    """Emit every --list program for `arch` and return {prog: asm_text}."""
    return {prog: emit_program(arch, prog, out_dir=out_dir) for prog in list_programs(arch)}


def strip_comment(arch: str, line: str) -> str:
    if arch == "x64":
        return line.split("#", 1)[0].strip()
    return line.split("//", 1)[0].strip()


def extract_instructions(arch: str, asm_text: str) -> List[str]:
    """Extract non-directive, non-label instruction lines from assembly text."""
    insns: List[str] = []
    for raw in asm_text.splitlines():
        s = strip_comment(arch, raw)
        if not s:
            continue
        if s.startswith(".") or s.endswith(":"):
            continue
        insns.append(s)
    return insns


def is_branch_or_control(arch: str, line: str) -> bool:
    """Return True if instruction uses labels, jumps, calls, or RIP-relative symbols."""
    mnem = line.split()[0].lower()
    if arch == "x64":
        if mnem in _X64_CTRL_MNEMS or mnem.startswith(("j", "loop")):
            return True
        if "(%rip)" in line or "rip)" in line:
            return True
        return False
    if arch == "arm64":
        if mnem in _ARM64_CTRL_MNEMS or mnem.startswith("b."):
            return True
        return False
    raise ValueError(f"Unsupported arch {arch!r}")


def _x64_reg_class(reg_tok: str) -> str:
    r = reg_tok[1:]
    if r.startswith("xmm"):
        return "<xmm>"
    if r.startswith("ymm"):
        return "<ymm>"
    if r.startswith("zmm"):
        return "<zmm>"
    if r in ("rsp", "esp", "sp", "spl"):
        return f"<{r}>"
    if r.startswith("r"):
        if r.endswith("d"):
            return "<r32>"
        if r.endswith("w"):
            return "<r16>"
        if r.endswith("b"):
            return "<r8>"
        return "<r64>"
    if r.startswith("e"):
        return "<r32>"
    if r.endswith(("l", "h")):
        return "<r8>"
    return "<r16>"


def shape_abstract(arch: str, line: str) -> str:
    """Abstract registers and immediates/displacements while preserving width and operand shape."""
    if arch == "x64":
        s = re.sub(r"\$-?(?:0x[0-9a-fA-F]+|\d+)", "$IMM", line)
        s = re.sub(r"-?(?:0x[0-9a-fA-F]+|\d+)\(", "DISP(", s)
        s = _X64_REG_RE.sub(lambda m: _x64_reg_class(m.group(0)), s)
        return " ".join(s.split())
    if arch == "arm64":
        s = re.sub(r"#-?(?:0x[0-9a-fA-F]+|\d+)", "#IMM", line)
        s = _ARM64_REG_RE.sub(
            lambda m: (
                f"<{m.group(1)}>"
                if m.group(1)
                else (f"<{m.group(2)}>" if m.group(2) else f"<{m.group(3)}>")
            ),
            s,
        )
        return " ".join(s.split())
    raise ValueError(f"Unsupported arch {arch!r}")


def harvest_lines(arch: str, out_dir: Optional[Path] = None) -> Dict[str, Any]:
    """Emit all programs and deduplicate straight-line vs control-flow lines and shapes."""
    programs = harvest_programs(arch, out_dir=out_dir)
    straight_seen: set[str] = set()
    branch_seen: set[str] = set()
    straight_lines: List[str] = []
    branch_lines: List[str] = []
    line_sources: Dict[str, List[str]] = {}
    shapes: Dict[str, List[str]] = {}
    total_insns = 0

    for prog, text in programs.items():
        for line in extract_instructions(arch, text):
            total_insns += 1
            line_sources.setdefault(line, [])
            if prog not in line_sources[line]:
                line_sources[line].append(prog)
            if is_branch_or_control(arch, line):
                if line not in branch_seen:
                    branch_seen.add(line)
                    branch_lines.append(line)
            else:
                if line not in straight_seen:
                    straight_seen.add(line)
                    straight_lines.append(line)
                    sh = shape_abstract(arch, line)
                    shapes.setdefault(sh, []).append(line)

    return {
        "arch": arch,
        "programs": programs,
        "total_insn_lines": total_insns,
        "straight_lines": straight_lines,
        "branch_lines": branch_lines,
        "shapes": shapes,
        "line_sources": line_sources,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Harvest LeanQbe-emitted assembly programs and shapes.")
    ap.add_argument("--arch", choices=("x64", "arm64"), required=True)
    ap.add_argument("--out", help="Output directory (defaults to a temp dir cleaned on exit)")
    ap.add_argument("--summary", action="store_true", help="Print JSON summary")
    args = ap.parse_args()

    out_dir, cleanup = common.make_out_dir(args.out, prefix=f"kisa_harvest_{args.arch}.")
    try:
        res = harvest_lines(args.arch, out_dir=out_dir)
        summary = {
            "arch": args.arch,
            "num_programs": len(res["programs"]),
            "total_insn_lines": res["total_insn_lines"],
            "unique_straight_lines": len(res["straight_lines"]),
            "unique_branch_lines": len(res["branch_lines"]),
            "unique_straight_shapes": len(res["shapes"]),
        }
        if args.out:
            (out_dir / f"harvest_{args.arch}.json").write_text(json.dumps(summary, indent=2) + "\n")
        if args.summary:
            print(json.dumps(summary, indent=2))
        else:
            print(
                f"harvest {args.arch}: {summary['num_programs']} progs, "
                f"{summary['unique_straight_lines']} straight-line ({summary['unique_straight_shapes']} shapes), "
                f"{summary['unique_branch_lines']} branch/ctrl"
            )
    finally:
        if cleanup:
            import shutil
            shutil.rmtree(out_dir, ignore_errors=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
