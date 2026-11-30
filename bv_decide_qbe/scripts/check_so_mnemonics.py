#!/usr/bin/env python3
"""Verify 1:1 instruction count and mnemonic parity between emitted .s and disassembled .so."""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

SYM_HDR_RE = re.compile(r"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$")
INSN_RE = re.compile(
    r"^\s*([0-9a-fA-F]+):\s+"
    r"([0-9a-fA-F]{2}(?:\s+[0-9a-fA-F]{2})*|[0-9a-fA-F]{8})\s*\t(.+)$"
)

X64_CC = {
    "o", "no", "b", "c", "nae", "ae", "nb", "nc", "e", "z", "ne", "nz",
    "be", "na", "a", "nbe", "s", "ns", "p", "pe", "np", "po",
    "l", "nge", "ge", "nl", "le", "ng", "g", "nle",
}

X64_ALIASES: dict[str, set[str]] = {
    "call": {"call", "callq"},
    "ret": {"ret", "retq"},
    "jmp": {"jmp", "jmpq"},
    "movq": {"movq", "movabsq"},
    "movzx": {"movzx", "movzbl", "movzwl", "movzbq", "movzwq"},
    "movsx": {"movsx", "movsbl", "movswl", "movsbq", "movswq", "movslq"},
    "lea": {"lea", "leal", "leaq"},
    "shlx": {"shlx", "shlxl", "shlxq"},
    "shrx": {"shrx", "shrxl", "shrxq"},
    "sarx": {"sarx", "sarxl", "sarxq"},
    "cwtl": {"cwtl", "cwde"},
    "cltq": {"cltq", "cdqe"},
    "cltd": {"cltd", "cdq"},
    "cqto": {"cqto", "cqo"},
    "cwtd": {"cwtd", "cwd"},
}
for _cc in X64_CC:
    X64_ALIASES[f"cmov{_cc}"] = {f"cmov{_cc}", f"cmov{_cc}w", f"cmov{_cc}l", f"cmov{_cc}q"}

ARM64_ALIASES: dict[str, set[str]] = {
    "add": {"add", "mov"},
    "adds": {"adds", "cmn"},
    "sub": {"sub", "neg"},
    "subs": {"subs", "cmp", "negs"},
    "ands": {"ands", "tst"},
    "orr": {"orr", "mov"},
    "orn": {"orn", "mvn"},
    "movz": {"movz", "mov"},
    "movn": {"movn", "mov"},
    "csinc": {"csinc", "cinc", "cset"},
    "csinv": {"csinv", "cinv", "csetm"},
    "csneg": {"csneg", "cneg"},
    "madd": {"madd", "mul"},
    "msub": {"msub", "mneg"},
    "smaddl": {"smaddl", "smull"},
    "smsubl": {"smsubl", "smnegl"},
    "umaddl": {"umaddl", "umull"},
    "umsubl": {"umsubl", "umnegl"},
    "lslv": {"lslv", "lsl"},
    "lsrv": {"lsrv", "lsr"},
    "asrv": {"asrv", "asr"},
    "rorv": {"rorv", "ror"},
    "extr": {"extr", "ror"},
    "ubfm": {"ubfm", "lsl", "lsr", "ubfiz", "ubfx", "uxtb", "uxth"},
    "sbfm": {"sbfm", "asr", "sbfiz", "sbfx", "sxtb", "sxth", "sxtw"},
    "bfm": {"bfm", "bfi", "bfxil", "bfc"},
    "b.cc": {"b.cc", "b.lo"},
    "b.cs": {"b.cs", "b.hs"},
}


def mnemonics_match(arch: str, asm_mn: str, obj_mn: str) -> bool:
    """Return True if an emitted assembly mnemonic matches a disassembled mnemonic."""
    a = asm_mn.lower()
    o = obj_mn.lower()
    if a == o:
        return True
    aliases = X64_ALIASES if arch == "x64" else ARM64_ALIASES
    if o in aliases.get(a, ()):
        return True
    if a in aliases.get(o, ()):
        return True
    return False


def is_padding_insn(arch: str, obj_mn: str, bytes_hex: str) -> bool:
    """Return True for assembler alignment padding instructions (x64 nop/int3, arm64 nop)."""
    m = obj_mn.lower()
    h = bytes_hex.lower()
    if arch == "x64":
        return (
            m in {"nop", "nopl", "nopw", "nopq", "int3"}
            or h in {"90", "cc", "6690"}
            or h.startswith(("0f1f", "660f1f", "662e0f1f", "6666"))
        )
    return m == "nop" or h == "1f2003d5"


def is_data_mapping_sym(sym: str) -> bool:
    """Return True for ELF AArch64 data mapping symbols ($d, $d.*)."""
    return sym == "$d" or sym.startswith("$d.")


def parse_asm_functions(asm_text: str) -> list[tuple[str, list[tuple[str, str]]]]:
    """Parse emitted .s into [(fn_name, [(mnemonic, full_line), ...]), ...]."""
    funcs: list[tuple[str, list[tuple[str, str]]]] = []
    cur_name: str | None = None
    cur_insns: list[tuple[str, str]] = []
    for raw in asm_text.splitlines():
        s = raw.strip()
        if not s:
            continue
        if s.endswith(":"):
            lbl = s[:-1].strip()
            if not lbl.startswith("."):
                if cur_name is not None:
                    funcs.append((cur_name, cur_insns))
                cur_name = lbl
                cur_insns = []
            continue
        if s.startswith("."):
            continue
        if cur_name is None:
            raise ValueError(f"instruction before any top-level function label: {s!r}")
        mn = s.split()[0].lower()
        cur_insns.append((mn, s))
    if cur_name is not None:
        funcs.append((cur_name, cur_insns))
    if not funcs:
        raise ValueError("no top-level functions found in assembly input")
    return funcs


def parse_objdump_functions(
    arch: str,
    objdump_text: str,
    asm_fn_names: list[str],
) -> tuple[dict[str, list[tuple[int, str, str, str]]], int]:
    """Parse llvm-objdump output for [first_fn, last_fn_end), stripping padding."""
    fn_set = set(asm_fn_names)
    first_fn = asm_fn_names[0]
    last_fn = asm_fn_names[-1]
    obj_by_fn: dict[str, list[tuple[int, str, str, str]]] = {}
    cur_fn: str | None = None
    in_range = False
    in_data = False
    seen_last = False
    pad_count = 0
    trailing_zero_words: list[tuple[str, int, str]] = []

    for line in objdump_text.splitlines():
        t = line.strip()
        if t == "...":
            raise ValueError("unexpected '...' ellipsis in objdump output")
        m_sym = SYM_HDR_RE.match(line)
        if m_sym:
            sym = m_sym.group(1)
            if sym == first_fn and not in_range:
                in_range = True
            if not in_range:
                continue
            if is_data_mapping_sym(sym):
                in_data = True
                if seen_last and trailing_zero_words:
                    trailing_zero_words.clear()
                if seen_last:
                    break
                continue
            if sym.startswith("$"):
                in_data = False
                continue
            in_data = False
            if sym in fn_set:
                if sym in obj_by_fn:
                    raise ValueError(f"duplicate symbol '{sym}' in objdump output")
                cur_fn = sym
                obj_by_fn[cur_fn] = []
                if sym == last_fn:
                    seen_last = True
            elif sym.startswith(".") or (cur_fn is not None and sym.startswith(cur_fn + ".")):
                continue
            else:
                if seen_last:
                    break
                raise ValueError(
                    f"unexpected foreign symbol '{sym}' between '{first_fn}' and '{last_fn}'"
                )
            continue

        if not in_range or in_data or not t or cur_fn is None:
            continue

        m_insn = INSN_RE.match(line)
        if not m_insn:
            if re.match(r"^\s*[0-9a-fA-F]+:", line):
                raise ValueError(f"failed to parse objdump instruction line: {line!r}")
            continue
        addr = int(m_insn.group(1), 16)
        bytes_hex = "".join(m_insn.group(2).split()).lower()
        rest = m_insn.group(3).strip()
        mn = rest.split()[0].lower()

        if is_padding_insn(arch, mn, bytes_hex):
            pad_count += 1
            continue
        if arch == "arm64" and seen_last and bytes_hex == "00000000":
            trailing_zero_words.append((cur_fn, addr, rest))
            continue
        if trailing_zero_words:
            for fn_z, addr_z, rest_z in trailing_zero_words:
                obj_by_fn[fn_z].append((addr_z, "udf", "00000000", rest_z))
            trailing_zero_words.clear()
        obj_by_fn[cur_fn].append((addr, mn, bytes_hex, rest))

    if trailing_zero_words and arch == "arm64":
        # Reached EOF after last_fn without a $d mapping symbol: keep as real udf instruction so mismatch fails.
        for fn_z, addr_z, rest_z in trailing_zero_words:
            obj_by_fn[fn_z].append((addr_z, "udf", "00000000", rest_z))

    return obj_by_fn, pad_count


def check_mnemonic_parity(
    arch: str,
    asm_text: str,
    objdump_text: str,
) -> tuple[int, int, int]:
    """Verify per-function and total instruction count and mnemonic parity.

    Returns (num_functions, total_insns, padding_stripped). Raises ValueError on mismatch.
    """
    if arch not in ("x64", "arm64"):
        raise ValueError(f"unsupported arch: {arch}")
    asm_funcs = parse_asm_functions(asm_text)
    fn_names = [fn for fn, _ in asm_funcs]
    obj_by_fn, pad_count = parse_objdump_functions(arch, objdump_text, fn_names)

    missing = [fn for fn in fn_names if fn not in obj_by_fn]
    if missing:
        raise ValueError(f"missing function symbol(s) in .so disassembly: {missing[:10]}")

    total_asm = 0
    total_obj = 0
    for fn, a_insns in asm_funcs:
        o_insns = obj_by_fn[fn]
        total_asm += len(a_insns)
        total_obj += len(o_insns)
        if len(a_insns) != len(o_insns):
            first_diff = ""
            for idx, ((am, al), (addr, om, _bh, ol)) in enumerate(zip(a_insns, o_insns)):
                if not mnemonics_match(arch, am, om):
                    first_diff = (
                        f" (first diff at idx {idx} @ 0x{addr:x}: asm={al!r} vs obj={ol!r})"
                    )
                    break
            raise ValueError(
                f"instruction count mismatch in '{fn}': "
                f"asm={len(a_insns)} vs obj={len(o_insns)}{first_diff}"
            )
        for idx, ((am, al), (addr, om, _bh, ol)) in enumerate(zip(a_insns, o_insns)):
            if not mnemonics_match(arch, am, om):
                raise ValueError(
                    f"mnemonic mismatch in '{fn}'[{idx}] @ 0x{addr:x}: "
                    f"asm='{am}' ({al!r}) vs obj='{om}' ({ol!r})"
                )

    if total_asm != total_obj:
        raise ValueError(f"total instruction count mismatch: asm={total_asm} vs obj={total_obj}")
    return len(asm_funcs), total_asm, pad_count


def run_objdump(objdump_bin: str, section: str, so_path: Path) -> str:
    """Invoke llvm-objdump on so_path for the given section."""
    proc = subprocess.run(
        [objdump_bin, "-d", "--disassemble-zeroes", "--show-all-symbols", "-j", section, str(so_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"{objdump_bin} failed on '{so_path}' (rc={proc.returncode}): {proc.stderr.strip()}"
        )
    return proc.stdout


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arch", required=True, choices=["x64", "arm64"])
    parser.add_argument("--asm", required=True, type=Path)
    parser.add_argument("--so", required=True, type=Path)
    parser.add_argument("--section", default=".text")
    parser.add_argument("--objdump", default="llvm-objdump")
    args = parser.parse_args(argv)

    asm_text = args.asm.read_text(encoding="utf-8")
    objdump_text = run_objdump(args.objdump, args.section, args.so)
    try:
        n_fns, n_insns, n_pad = check_mnemonic_parity(args.arch, asm_text, objdump_text)
    except ValueError as exc:
        print(f"ERROR: mnemonic parity check failed: {exc}", file=sys.stderr)
        return 1
    print(
        f"mnemonic parity OK (arch={args.arch}, fns={n_fns}, "
        f"insns={n_insns}, padding_stripped={n_pad})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
