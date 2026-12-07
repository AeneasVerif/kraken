#!/usr/bin/env python3
"""Assembly Function Splitter, NASM->AT&T Normalizer & Mnemonic Census.

Splits x86-64 (GNU AT&T `.s` or NASM `.asm`) and AArch64 (`.s`) files into
per-function assembly snippets ready for `Kraken.{X64,AArch64}.Parser.parse`
and `tools/roundtrip_audit/Roundtrip{X64,Arm64}.lean`.
"""

from __future__ import annotations

import argparse
import collections
from dataclasses import dataclass
import json
import os
import re
from typing import Any

from score_roundtrip import detect_arch, is_nasm_style

_X64_REG64 = {
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
}
_X64_REG32 = {
    "eax", "ebx", "ecx", "edx", "esi", "edi", "esp", "ebp",
    "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
}
_X64_REG16 = {
    "ax", "bx", "cx", "dx", "si", "di", "sp", "bp",
    "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w",
}
_X64_REG8 = {
    "al", "bl", "cl", "dl", "sil", "dil", "spl", "bpl",
    "ah", "bh", "ch", "dh",
    "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b",
}
_X64_ALL_REGS = _X64_REG64 | _X64_REG32 | _X64_REG16 | _X64_REG8


@dataclass
class SplitFunction:
    """Single extracted assembly function with raw + optional crypto-ext AT&T text."""

    name: str
    arch: str
    raw_asm: str
    ext_asm: str
    mnemonics: dict[str, int]
    insn_lines: int


def _reg_width_suffix(tok: str) -> str:
    t = tok.lstrip("%").lower()
    if t in _X64_REG64:
        return "q"
    if t in _X64_REG32:
        return "l"
    if t in _X64_REG16:
        return "w"
    if t in _X64_REG8:
        return "b"
    return ""


def _split_intel_operands(ops_str: str) -> list[str]:
    out: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in ops_str:
        if ch == "[":
            depth += 1
            cur.append(ch)
        elif ch == "]":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "," and depth == 0:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        out.append(tail)
    return out


def _intel_mem_to_att(mem_op: str) -> tuple[str, str]:
    """Convert `[base + scale*idx +/- disp]` (with optional `byte/word/dword/qword [ptr]`)
    into `(att_mem_str, explicit_width_suffix)`.
    """
    s = mem_op.strip()
    width_sfx = ""
    m_pfx = re.match(r"^(byte|word|dword|qword)(?:\s+ptr)?\s*\[(.*)\]$", s, re.I)
    if m_pfx:
        kw = m_pfx.group(1).lower()
        width_sfx = {"byte": "b", "word": "w", "dword": "l", "qword": "q"}[kw]
        inner = m_pfx.group(2).strip()
    else:
        assert s.startswith("[") and s.endswith("]"), f"expected [...] memory operand: {mem_op}"
        inner = s[1:-1].strip()

    # Tokenize signed additive terms inside `[...]`.
    norm = re.sub(r"\s+", "", inner)
    terms = re.findall(r"[+-]?[^+-]+", norm)
    base: str | None = None
    idx: str | None = None
    scale: int = 1
    disp: int = 0

    for term in terms:
        sign = -1 if term.startswith("-") else 1
        body = term.lstrip("+-")
        if "*" in body:
            p1, p2 = body.split("*", 1)
            if p1.lower() in _X64_ALL_REGS:
                idx = p1.lower()
                scale = int(p2, 0)
            else:
                scale = int(p1, 0)
                idx = p2.lower()
        elif body.lower() in _X64_ALL_REGS:
            reg_l = body.lower()
            if base is None:
                base = reg_l
            elif idx is None:
                idx = reg_l
                scale = 1
            else:
                raise ValueError(f"Too many registers in memory operand: {mem_op}")
        else:
            disp += sign * int(body, 0)

    disp_str = "" if disp == 0 else str(disp)
    if base is not None and idx is None:
        return f"{disp_str}(%{base})", width_sfx
    if base is not None and idx is not None:
        return f"{disp_str}(%{base}, %{idx}, {scale})", width_sfx
    if base is None and idx is not None:
        return f"{disp_str}(, %{idx}, {scale})", width_sfx
    return f"{disp}", width_sfx


def _intel_operand_to_att(op: str) -> tuple[str, str]:
    s = op.strip()
    low = s.lower()
    if low in _X64_ALL_REGS:
        return f"%{low}", _reg_width_suffix(low)
    if "[" in s and s.endswith("]"):
        return _intel_mem_to_att(s)
    if re.match(r"^-?(?:0x[0-9a-fA-F]+|\d+)$", s):
        val = int(s, 0)
        return f"${val}", ""
    return s, ""


def convert_nasm_line_to_att(raw_line: str, allow_crypto_ext: bool) -> str | None:
    """Convert one NASM Intel x86-64 line to GNU AT&T syntax accepted by Kraken.X64."""
    s = raw_line.split(";", 1)[0].strip()
    if not s:
        return None
    if re.match(r"^(SECTION|GLOBAL|BITS|DEFAULT)\b", s, re.I):
        return None
    if s.endswith(":"):
        return s

    parts = s.split(None, 1)
    mnem = parts[0].lower()
    ops_raw = parts[1].strip() if len(parts) > 1 else ""
    ops = _split_intel_operands(ops_raw) if ops_raw else []

    if mnem == "clc":
        return "__LQBE_EXT_CLC__" if allow_crypto_ext else "clc"
    if mnem == "bzhi" and len(ops) == 3:
        if allow_crypto_ext and all(o.lower() in _X64_REG64 for o in ops):
            return f"__LQBE_EXT_BZHI__ {ops[0].lower()} {ops[1].lower()} {ops[2].lower()}"
        a0, _ = _intel_operand_to_att(ops[0])
        a1, _ = _intel_operand_to_att(ops[1])
        a2, _ = _intel_operand_to_att(ops[2])
        return f"bzhi {a2}, {a1}, {a0}"
    if mnem in ("ret", "retq"):
        return "retq"

    conv = [_intel_operand_to_att(o) for o in ops]
    att_ops = [c[0] for c in conv]
    widths = [c[1] for c in conv if c[1]]
    sfx = widths[0] if widths else "q"

    if mnem == "movzx" and len(att_ops) == 2:
        # `Kraken.X64`: register-source `movzx %r8b, %r14`; memory-source `movzbq mem, %r14`.
        src_att, dst_att = att_ops[1], att_ops[0]
        if "(" in src_att:
            src_w = conv[1][1] or "b"
            dst_w = conv[0][1] or "q"
            return f"movz{src_w}{dst_w} {src_att}, {dst_att}"
        return f"movzx {src_att}, {dst_att}"

    if mnem == "movsx" and len(att_ops) == 2:
        src_att, dst_att = att_ops[1], att_ops[0]
        if "(" in src_att:
            src_w = conv[1][1] or "b"
            dst_w = conv[0][1] or "q"
            return f"movs{src_w}{dst_w} {src_att}, {dst_att}"
        return f"movsx {src_att}, {dst_att}"

    if mnem.startswith("set") and len(att_ops) == 1:
        return f"{mnem} {att_ops[0]}"

    if mnem.startswith("cmov") and len(att_ops) == 2:
        return f"{mnem} {att_ops[1]}, {att_ops[0]}"

    if mnem in ("mulx", "adcx", "adox", "shlx", "shrx", "sarx", "rorx", "lea"):
        rev = ", ".join(reversed(att_ops))
        return f"{mnem}{sfx} {rev}"

    if mnem in ("shrd", "shld") and len(att_ops) == 3:
        return f"{mnem}{sfx} {att_ops[2]}, {att_ops[1]}, {att_ops[0]}"

    if len(att_ops) == 0:
        return mnem
    rev = ", ".join(reversed(att_ops))
    if mnem in ("jmp", "call") or mnem.startswith("j"):
        return f"{mnem} {rev}"
    return f"{mnem}{sfx} {rev}"


def extract_mnemonics(asm_text: str, arch: str) -> tuple[dict[str, int], int]:
    """Count instruction mnemonics in a single-function assembly snippet."""
    counts: collections.Counter[str] = collections.Counter()
    total = 0
    for raw in asm_text.splitlines():
        if arch == "aarch64":
            line = raw.split("//", 1)[0].strip()
        else:
            line = raw.split("#", 1)[0].split(";", 1)[0].strip()
        if not line:
            continue
        if line == "__LQBE_EXT_CLC__":
            counts["clc"] += 1
            total += 1
            continue
        if line.startswith("__LQBE_EXT_BZHI__"):
            counts["bzhi"] += 1
            total += 1
            continue
        if line.startswith(".") or line.endswith(":"):
            continue
        # Handle inline label prefix `foo: mov ...`
        if ":" in line and not line.startswith(("ldr", "adr", "add", "mov")):
            lhs, rhs = line.split(":", 1)
            if re.match(r"^[A-Za-z_.][A-Za-z0-9_.]*$", lhs.strip()):
                line = rhs.strip()
                if not line:
                    continue
        mnem = line.split()[0].lower()
        counts[mnem] += 1
        total += 1
    return dict(counts.most_common()), total


def _clean_gas_line_for_kraken(raw_line: str, arch: str) -> str | None:
    """Normalize minor `clang -O3 -S` formatting quirks (tabs, trailing DWARF end labels)."""
    expanded = raw_line.replace("\t", "  ")
    if arch == "aarch64":
        no_cmt = expanded.split("//", 1)[0].rstrip()
    else:
        no_cmt = expanded.split("#", 1)[0].rstrip()
    s = no_cmt.strip()
    if not s:
        return None
    # Skip DWARF end-of-function / debug marker labels that are never branch targets.
    if re.match(r"^\.L(?:func_end|tmp|cfi|debug)\w*:$", s):
        return None
    # Skip non-label assembler directives (`.cfi_*`, `.loc`, `.size`, `.type`, `.p2align`, etc.).
    if s.startswith(".") and not s.endswith(":"):
        return None
    return no_cmt


def split_asm_text(
    text: str,
    arch: str = "auto",
    filename: str = "",
    allow_crypto_ext: bool = False,
) -> list[SplitFunction]:
    """Split an assembly file (`.s` or `.asm`) into `SplitFunction` records."""
    resolved_arch = detect_arch(text, filename) if arch == "auto" else arch

    if resolved_arch == "x86_64" and is_nasm_style(text):
        fn_name = os.path.basename(filename).split("__")[0].rsplit(".", 1)[0] or "nasm_fn"
        for raw in text.splitlines():
            line = raw.split(";", 1)[0].strip()
            m = re.match(r"^GLOBAL\s+(\S+)", line, re.I)
            if m:
                fn_name = m.group(1).lstrip("_")
                break
        raw_lines: list[str] = []
        ext_lines: list[str] = []
        for raw in text.splitlines():
            r_ln = convert_nasm_line_to_att(raw, allow_crypto_ext=False)
            e_ln = convert_nasm_line_to_att(raw, allow_crypto_ext=allow_crypto_ext)
            if r_ln is not None:
                raw_lines.append(r_ln)
            if e_ln is not None:
                ext_lines.append(e_ln)
        raw_asm = "\n".join(raw_lines) + "\n"
        ext_asm = "\n".join(ext_lines) + "\n"
        mnems, n_insns = extract_mnemonics(raw_asm, resolved_arch)
        return [
            SplitFunction(
                name=fn_name,
                arch=resolved_arch,
                raw_asm=raw_asm,
                ext_asm=ext_asm,
                mnemonics=mnems,
                insn_lines=n_insns,
            )
        ]

    # Standard GNU/Clang `.s` splitter (tracks `.text` vs data sections and non-local labels).
    in_text = True
    declared_funcs: set[str] = set()
    for raw in text.splitlines():
        s = raw.strip()
        m_ty = re.match(r"^\.type\s+([A-Za-z_][A-Za-z0-9_.$]*)\s*,\s*[@%]function", s)
        if m_ty:
            declared_funcs.add(m_ty.group(1))
        m_gl = re.match(r"^\.(?:globl|global)\s+([A-Za-z_][A-Za-z0-9_.$]*)", s)
        if m_gl:
            declared_funcs.add(m_gl.group(1))

    funcs: list[tuple[str, list[str]]] = []
    cur_name: str | None = None
    cur_lines: list[str] = []

    def flush_cur() -> None:
        nonlocal cur_name, cur_lines
        if cur_name is not None and cur_lines:
            funcs.append((cur_name, cur_lines))
        cur_name = None
        cur_lines = []

    for raw in text.splitlines():
        s = raw.strip()
        if not s:
            continue
        if s.startswith(".section"):
            in_text = (".text" in s) or ('"ax"' in s) or ("'ax'" in s)
            if not in_text:
                flush_cur()
            continue
        if s in (".data", ".rodata", ".bss") or s.startswith((".data ", ".rodata", ".bss ")):
            in_text = False
            flush_cur()
            continue
        if s == ".text" or s.startswith(".text "):
            in_text = True
            continue
        if not in_text:
            continue

        # Detect end-of-function `.size fn, .-fn` / `.Lfunc_end` so trailing constants don't merge.
        if s.startswith(".size "):
            flush_cur()
            continue

        m_lbl = re.match(r"^([A-Za-z_.][A-Za-z0-9_.$]*):(?:\s*(?:#|//).*)?$", s)
        if m_lbl:
            lbl = m_lbl.group(1)
            is_local = lbl.startswith(".") or lbl.startswith("LBB") or lbl.startswith("Lfunc")
            if not is_local and (not declared_funcs or lbl in declared_funcs or cur_name is None):
                flush_cur()
                cur_name = lbl
                cur_lines = [f"{lbl}:"]
                continue

        cleaned = _clean_gas_line_for_kraken(raw, resolved_arch)
        if cleaned is not None:
            if cur_name is None:
                cur_name = os.path.basename(filename).rsplit(".", 1)[0] or "anon_fn"
                cur_lines = [f"{cur_name}:"]
            cur_lines.append(cleaned)

    flush_cur()

    out: list[SplitFunction] = []
    for name, lines in funcs:
        raw_asm = "\n".join(lines) + "\n"
        mnems, n_insns = extract_mnemonics(raw_asm, resolved_arch)
        if n_insns == 0:
            continue
        ext_asm = raw_asm
        if resolved_arch == "x86_64" and allow_crypto_ext:
            ext_out: list[str] = []
            for ln in lines:
                st = ln.strip()
                if st == "clc":
                    ext_out.append("__LQBE_EXT_CLC__")
                else:
                    m_bz = re.match(
                        r"^bzhiq?\s+%([a-z0-9]+)\s*,\s*%([a-z0-9]+)\s*,\s*%([a-z0-9]+)$",
                        st,
                        re.I,
                    )
                    if m_bz and all(m_bz.group(i).lower() in _X64_REG64 for i in (1, 2, 3)):
                        cnt, src, dst = (
                            m_bz.group(1).lower(),
                            m_bz.group(2).lower(),
                            m_bz.group(3).lower(),
                        )
                        ext_out.append(f"__LQBE_EXT_BZHI__ {dst} {src} {cnt}")
                    else:
                        ext_out.append(ln)
            ext_asm = "\n".join(ext_out) + "\n"
        out.append(
            SplitFunction(
                name=name,
                arch=resolved_arch,
                raw_asm=raw_asm,
                ext_asm=ext_asm,
                mnemonics=mnems,
                insn_lines=n_insns,
            )
        )
    return out


def split_asm_file(
    path: str, arch: str = "auto", allow_crypto_ext: bool = False
) -> list[SplitFunction]:
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    return split_asm_text(text, arch=arch, filename=path, allow_crypto_ext=allow_crypto_ext)


def main() -> None:
    ap = argparse.ArgumentParser(description="Split .s / .asm files into per-function AT&T/Arm64 files")
    ap.add_argument("inputs", nargs="+", help="Input .s or .asm files")
    ap.add_argument("--out-dir", required=True, help="Directory for split per-function .s files")
    ap.add_argument("--arch", choices=["auto", "x86_64", "aarch64"], default="auto")
    ap.add_argument("--allow-crypto-ext", action="store_true", help="Emit clc/bzhi extension markers")
    ap.add_argument("--abi", default="auto", help="Default ABI spec (e.g. 'auto' or '3:0')")
    args = ap.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)
    manifest_rows: list[str] = []
    summary: list[dict[str, Any]] = []

    for inp in args.inputs:
        fns = split_asm_file(inp, arch=args.arch, allow_crypto_ext=args.allow_crypto_ext)
        for fn in fns:
            safe = re.sub(r"[^A-Za-z0-9_.-]", "_", fn.name)
            raw_p = os.path.join(args.out_dir, f"{safe}.raw.s")
            ext_p = os.path.join(args.out_dir, f"{safe}.ext.s")
            with open(raw_p, "w", encoding="utf-8") as fh:
                fh.write(fn.raw_asm)
            with open(ext_p, "w", encoding="utf-8") as fh:
                fh.write(fn.ext_asm)
            manifest_rows.append(f"{fn.name}\t{raw_p}\t{ext_p}\t{args.abi}")
            summary.append(
                {
                    "name": fn.name,
                    "arch": fn.arch,
                    "insn_lines": fn.insn_lines,
                    "raw_path": raw_p,
                    "ext_path": ext_p,
                    "mnemonics": fn.mnemonics,
                }
            )

    manifest_p = os.path.join(args.out_dir, "manifest.tsv")
    with open(manifest_p, "w", encoding="utf-8") as fh:
        fh.write("\n".join(manifest_rows) + ("\n" if manifest_rows else ""))
    with open(os.path.join(args.out_dir, "split_summary.json"), "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)
    print(f"Split {len(summary)} function(s) -> {manifest_p}")


if __name__ == "__main__":
    main()
