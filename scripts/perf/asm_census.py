#!/usr/bin/env python3
"""Dual-ISA (x86-64 & AArch64) static assembly census parser and comparator.

Parses `llvm-objdump -d` or GNU `objdump -d` output from `.o`, `.s`, or raw
disassembly files for `clang -O3` vs `leanqbe` / `leanqbe-arm64`, and reports
per-function and suite-wide instruction/byte breakdowns across both ISAs:
  - `.text` bytes, code bytes, active insns, alignment NOPs, literal-pool bytes
  - Stack frame spills/reloads (`(%rsp` / `[sp,`), callee-save `push`/`pop`
  - Register-to-register `mov` overhead, immediate moves, zero/sign extensions
  - Predicated ops (`cmov`/`setcc` vs `csel`/`csinc`/`cset`/`ccmp`)
  - Scratch `x16`/`x17` (`add x16`) and literal-pool loads (`(%rip)` vs PC-rel `ldr`/`adrp`)
  - AArch64 pair ratio (`stp`/`ldp` vs single `str`/`ldr`)
  - ISA idioms (`lea`/`adc`/`sbb` vs `madd`/`ubfx`/`cinc`/shifted-ALU/indexed-mem)
  - SIMD vector (`xmm`/`ymm`/`zmm` vs NEON `v`/`q`) and scalar FP (`ss`/`sd` vs `s`/`d`)
  - Branches (`uncond_br`, `indirect_br`, `cond_br`, `calls`, `rets`)

Pure Python 3 stdlib only (no third-party dependencies).
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

sys.dont_write_bytecode = True

DEFAULT_LLVM_OBJDUMP = (
    "/google/src/head/depot/google3/third_party/crosstool/"
    "v18/stable/installs/llvm/bin/llvm-objdump"
)

# Regexes for objdump disassembly lines (both llvm-objdump and GNU objdump).
_SECTION_RE = re.compile(r"^Disassembly of section\s+([^\s:]+):")
_FILE_FMT_RE = re.compile(r"file format\s+(\S+)")
_FUNC_HDR_RE = re.compile(r"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$")
_MAPPING_SYM_RE = re.compile(r"^\$[xdta](?:\.\d+)?$")
_INSN_LINE_RE = re.compile(r"^\s*([0-9a-fA-F]+):(?:\s+|\t)(.+?)\s*$")
_HEX_ONLY_RE = re.compile(r"^(?:[0-9a-fA-F]{2}(?:\s+[0-9a-fA-F]{2})*|[0-9a-fA-F]{8})$")
_HEX_SPLIT_RE = re.compile(r"^((?:[0-9a-fA-F]{2}\s+)+|[0-9a-fA-F]{8}\s+)\s*(.*)$")

# Data words inside `.text` (e.g. AArch64 literal pools in llvm-objdump / objdump).
_DATA_MNEMONICS = frozenset({".word", ".short", ".byte", ".quad", ".long", ".hword", ".inst"})

# x86-64 classification helpers
_X64_JCC = frozenset({
    "ja", "jae", "jb", "jbe", "jc", "jcxz", "jecxz", "jrcxz", "je", "jg", "jge",
    "jl", "jle", "jna", "jnae", "jnb", "jnbe", "jnc", "jne", "jng", "jnge", "jnl",
    "jnle", "jno", "jnp", "jns", "jnz", "jo", "jp", "jpe", "jpo", "js", "jz",
    "loop", "loope", "loopne", "loopnz", "loopz",
})
_X64_REG_MOV = frozenset({"mov", "movb", "movw", "movl", "movq", "movabs", "movabsq"})
_X64_EXT_MOV = frozenset({
    "movzb", "movzbl", "movzbq", "movzw", "movzwl", "movzwq",
    "movsb", "movsbl", "movsbq", "movsw", "movswl", "movswq",
    "movslq", "movsxd", "cltq", "cdqe", "cwtl", "cqto", "cdq", "cwde",
})
_X64_BIT_OPS = frozenset({
    "bswap", "bswapl", "bswapq",
    "popcnt", "popcntw", "popcntl", "popcntq",
    "lzcnt", "lzcntw", "lzcntl", "lzcntq",
    "tzcnt", "tzcntw", "tzcntl", "tzcntq",
    "bsf", "bsfl", "bsfq", "bsr", "bsrl", "bsrq",
    "shld", "shldw", "shldl", "shldq", "shrd", "shrdw", "shrdl", "shrdq",
    "rorx", "sarx", "shlx", "shrx", "bextr", "bzhi", "pext", "pdep",
})
_X64_ADC_SBB = frozenset({
    "adc", "adcb", "adcw", "adcl", "adcq", "adcx", "adox",
    "sbb", "sbbb", "sbbw", "sbbl", "sbbq",
})
_X64_SCALAR_FP_RE = re.compile(
    r"^(?:v?(?:add|sub|mul|div|min|max|sqrt|mov|cmp|comi|ucomi|cvt\w*2|round|fmadd\w*|fmsub\w*)"
    r"(?:ss|sd)|cvtt?(?:ss|sd)2si|cvtsi2(?:ss|sd)q?)$"
)
_X64_VEC_REG_RE = re.compile(r"%[xyz]mm\d+\b")
_X64_RSP_MEM_RE = re.compile(r"\((?:[^)]*,)?%rsp(?:,[^)]*)?\)")

# AArch64 classification helpers
_A64_COND_BR = frozenset({"cbz", "cbnz", "tbz", "tbnz"})
_A64_CSEL = frozenset({"csel", "csinc", "csinv", "csneg"})
_A64_CINC_CSET = frozenset({"cset", "csetm", "cinc", "cinv", "cneg"})
_A64_CCMP = frozenset({"ccmp", "ccmn"})
_A64_MADD = frozenset({"madd", "msub", "mneg", "smaddl", "smsubl", "smnegl", "umaddl", "umsubl", "umnegl"})
_A64_BITFIELD = frozenset({
    "ubfx", "sbfx", "ubfm", "sbfm", "ubfiz", "sbfiz", "bfm", "bfi", "bfxil", "bfc", "extr",
})
_A64_EXT = frozenset({"uxtb", "uxth", "uxtw", "sxtb", "sxth", "sxtw"})
_A64_STR_MEM = frozenset({"str", "stur", "strb", "strh", "sturb", "sturh", "sttr", "stlr", "stlrb", "stlrh"})
_A64_LDR_MEM = frozenset({
    "ldr", "ldur", "ldrb", "ldrh", "ldrsb", "ldrsh", "ldrsw",
    "ldurb", "ldurh", "ldursb", "ldursh", "ldursw", "ldtr", "ldar", "ldarb", "ldarh",
})
_A64_SIMD_MNEM = frozenset({
    "ld1", "ld2", "ld3", "ld4", "st1", "st2", "st3", "st4",
    "ld1r", "ld2r", "ld3r", "ld4r",
    "dup", "ins", "umov", "smov", "ext", "tbl", "tbx",
    "zip1", "zip2", "uzp1", "uzp2", "trn1", "trn2",
    "movi", "mvni", "fmov", "cmeq", "cmgt", "cmhi", "cmhs", "cmge", "cmlt", "cmle",
    "ushr", "sshr", "shl", "xtn", "uxtl", "sxtl", "addv", "uaddlv", "umaxv", "uminv",
})
_A64_FP_SCALAR_MNEM = frozenset({
    "fadd", "fsub", "fmul", "fdiv", "fneg", "fabs", "fsqrt", "fmin", "fmax",
    "fcmp", "fcmpe", "fccmp", "fccmpe", "fcsel", "fcvt", "fcvtzs", "fcvtzu",
    "scvtf", "ucvtf", "fmadd", "fmsub", "fnmadd", "fnmsub", "frintn", "frintz",
})
_A64_VEC_LANE_RE = re.compile(r"\bv(?:[12]?\d|3[01])\.(?:16b|8b|8h|4h|4s|2s|2d|1d|b|h|s|d)\b")
_A64_Q_REG_RE = re.compile(r"(?<![A-Za-z0-9_.#])q(?:[12]?\d|3[01])\b")
_A64_SCALAR_FP_REG_RE = re.compile(r"(?<![A-Za-z0-9_.#])[dsh](?:[12]?\d|3[01])\b")
_A64_X16_RE = re.compile(r"(?<![A-Za-z0-9_])[xw]16\b")
_A64_X17_RE = re.compile(r"(?<![A-Za-z0-9_])[xw]17\b")
_A64_SP_BASE_RE = re.compile(r"\[\s*sp\b")
_A64_CALLEE_REG_RE = re.compile(r"(?<![A-Za-z0-9_])[xw](?:19|2[0-9]|30)\b")
_A64_SHIFT_EXT_RE = re.compile(r",\s*(?:lsl|lsr|asr|ror|uxtb|uxth|uxtw|uxtx|sxtb|sxth|sxtw|sxtx)\b")
_A64_IDX_MEM_RE = re.compile(r"\[[^,\]]+,\s*[xw](?:[12]?\d|30|zr)\b|\]!|\],\s*#")


@dataclass
class InsnRecord:
    """Single decoded instruction or literal-pool word from `objdump -d`."""

    addr: int
    size: int
    mnemonic: str
    operands: str
    is_data: bool = False
    is_nop: bool = False


@dataclass
class FuncCensus:
    """Per-function static instruction and byte census."""

    name: str
    arch: str
    text_bytes: int = 0
    code_bytes: int = 0
    insns: int = 0
    raw_insns: int = 0
    nop_insns: int = 0
    nop_bytes: int = 0
    lit_pool_words: int = 0
    lit_pool_bytes: int = 0
    spills: int = 0
    reloads: int = 0
    push_pop: int = 0
    callee_sp_ops: int = 0
    reg_mov: int = 0
    imm_mov: int = 0
    zero_idiom: int = 0
    ext_mov: int = 0
    cond_ops: int = 0
    cmov: int = 0
    setcc: int = 0
    csel_family: int = 0
    cinc_cset: int = 0
    ccmp_ccmn: int = 0
    lit_pool_loads: int = 0
    pc_lit_ldr: int = 0
    adrp_adr: int = 0
    x16_insns: int = 0
    x17_insns: int = 0
    add_x16: int = 0
    stp_count: int = 0
    ldp_count: int = 0
    str_mem_count: int = 0
    ldr_mem_count: int = 0
    gp_stp: int = 0
    gp_ldp: int = 0
    vec_stp: int = 0
    vec_ldp: int = 0
    lea: int = 0
    adc_sbb: int = 0
    bit_ops: int = 0
    madd_msub: int = 0
    ubfx_sbfx: int = 0
    shifted_alu: int = 0
    indexed_mem: int = 0
    simd_vec: int = 0
    fp_scalar: int = 0
    uncond_br: int = 0
    indirect_br: int = 0
    cond_br: int = 0
    calls: int = 0
    rets: int = 0

    @property
    def stack_mem_ops(self) -> int:
        return self.spills + self.reloads

    @property
    def non_callee_sp_ops(self) -> int:
        if self.arch == "aarch64":
            return max(0, (self.spills + self.reloads) - self.callee_sp_ops)
        return self.spills + self.reloads

    @property
    def simd_total(self) -> int:
        return self.simd_vec + self.fp_scalar

    @property
    def pair_insn_ratio(self) -> float:
        paired = self.stp_count + self.ldp_count
        single = self.str_mem_count + self.ldr_mem_count
        denom = paired + single
        return (paired / denom) if denom > 0 else 0.0

    @property
    def pair_slot_ratio(self) -> float:
        paired_slots = 2 * (self.stp_count + self.ldp_count)
        single = self.str_mem_count + self.ldr_mem_count
        denom = paired_slots + single
        return (paired_slots / denom) if denom > 0 else 0.0

    def add_from(self, other: FuncCensus) -> None:
        """Accumulate counts from another `FuncCensus` into `self`."""
        for fname in (
            "text_bytes", "code_bytes", "insns", "raw_insns", "nop_insns", "nop_bytes",
            "lit_pool_words", "lit_pool_bytes", "spills", "reloads", "push_pop",
            "callee_sp_ops", "reg_mov", "imm_mov", "zero_idiom", "ext_mov",
            "cond_ops", "cmov", "setcc", "csel_family", "cinc_cset", "ccmp_ccmn",
            "lit_pool_loads", "pc_lit_ldr", "adrp_adr", "x16_insns", "x17_insns",
            "add_x16", "stp_count", "ldp_count", "str_mem_count", "ldr_mem_count",
            "gp_stp", "gp_ldp", "vec_stp", "vec_ldp", "lea", "adc_sbb", "bit_ops",
            "madd_msub", "ubfx_sbfx", "shifted_alu", "indexed_mem", "simd_vec",
            "fp_scalar", "uncond_br", "indirect_br", "cond_br", "calls", "rets",
        ):
            setattr(self, fname, getattr(self, fname) + getattr(other, fname))

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["stack_mem_ops"] = self.stack_mem_ops
        d["non_callee_sp_ops"] = self.non_callee_sp_ops
        d["simd_total"] = self.simd_total
        d["pair_insn_ratio"] = round(self.pair_insn_ratio, 4)
        d["pair_slot_ratio"] = round(self.pair_slot_ratio, 4)
        return d


@dataclass
class CensusReport:
    """Complete census over one input set (1 or more object/asm files)."""

    arch: str
    sources: list[str]
    functions: dict[str, FuncCensus] = field(default_factory=dict)

    def total(self, filter_names: set[str] | None = None) -> FuncCensus:
        agg = FuncCensus(name="TOTAL", arch=self.arch)
        for fn_name, fc in self.functions.items():
            if filter_names is not None and fn_name not in filter_names:
                continue
            agg.add_from(fc)
        return agg

    def to_dict(self, filter_names: set[str] | None = None) -> dict[str, Any]:
        fns = {
            k: v.to_dict()
            for k, v in self.functions.items()
            if filter_names is None or k in filter_names
        }
        return {
            "arch": self.arch,
            "sources": self.sources,
            "fn_count": len(fns),
            "total": self.total(filter_names).to_dict(),
            "functions": fns,
        }


def normalize_arch(raw: str) -> str:
    low = raw.strip().lower()
    if low in ("x86_64", "x86-64", "x64", "amd64"):
        return "x86_64"
    if low in ("aarch64", "arm64"):
        return "aarch64"
    if low == "auto":
        return "auto"
    raise ValueError(f"Unsupported arch '{raw}' (expected auto|x86_64|aarch64)")


def find_objdump(arch: str = "auto") -> str:
    """Locate an `objdump` binary capable of disassembling `arch`."""
    env_bin = os.environ.get("LLVM_OBJDUMP")
    if env_bin and os.access(env_bin, os.X_OK):
        return env_bin
    for cand in (shutil.which("llvm-objdump"), DEFAULT_LLVM_OBJDUMP):
        if cand and os.access(cand, os.X_OK):
            return cand
    if arch == "aarch64":
        for cand in (shutil.which("aarch64-linux-gnu-objdump"),):
            if cand and os.access(cand, os.X_OK):
                return cand
    fallback = shutil.which("objdump")
    if fallback:
        return fallback
    raise FileNotFoundError("Could not find llvm-objdump or objdump in PATH")


def find_cc(arch: str) -> str:
    """Locate a C/asm compiler for assembling `.s` inputs to `.o`."""
    if arch == "aarch64":
        for env_k in ("AARCH64_CC",):
            v = os.environ.get(env_k)
            if v:
                return v
        for cand in ("aarch64-clang", "aarch64-linux-gnu-gcc"):
            hit = shutil.which(cand)
            if hit:
                return hit
        raise FileNotFoundError("Could not find aarch64-clang or aarch64-linux-gnu-gcc")
    v = os.environ.get("CC")
    if v:
        return v
    for cand in ("clang", "gcc"):
        hit = shutil.which(cand)
        if hit:
            return hit
    raise FileNotFoundError("Could not find clang or gcc")


def detect_arch_from_elf(path: pathlib.Path) -> str:
    """Inspect ELF64 e_machine header to return `x86_64` or `aarch64`."""
    data = path.read_bytes()[:24]
    if len(data) < 20 or data[:4] != b"\x7fELF":
        raise ValueError(f"{path}: not an ELF file")
    e_machine = int.from_bytes(data[18:20], "little")
    if e_machine == 0x3E:
        return "x86_64"
    if e_machine == 0xB7:
        return "aarch64"
    raise ValueError(f"{path}: unsupported ELF e_machine=0x{e_machine:x}")


def detect_arch_from_asm(text: str) -> str:
    """Heuristically detect x86-64 vs AArch64 from `.s` assembly text."""
    if re.search(r"%(?:r[abcd]x|r[sd]i|rsp|rbp|r\d+[dwb]?|e[abcd]x|[xyz]mm\d+)\b", text):
        return "x86_64"
    if re.search(r"(?m)^\s*(?:retq|movq|cmpq|leaq|pushq|popq)\b", text):
        return "x86_64"
    if re.search(r"(?m)^\s*(?:\.p2align\s+2|ldp\b|stp\b|cbz\b|cbnz\b|tbz\b|tbnz\b|subs\b|csinc\b|b\.(?:eq|ne|lt|le|gt|ge|hi|hs|lo|ls))", text):
        return "aarch64"
    if re.search(r"\b(?:x(?:[0-9]|[12]\d|30|zr)|w(?:[0-9]|[12]\d|30|zr))\b", text):
        return "aarch64"
    return "x86_64"


def detect_arch_from_disasm(text: str) -> str:
    """Detect architecture from `objdump -d` / `llvm-objdump -d` output."""
    m = _FILE_FMT_RE.search(text)
    if m:
        fmt = m.group(1).lower()
        if "x86-64" in fmt or "x86_64" in fmt:
            return "x86_64"
        if "aarch64" in fmt or "arm64" in fmt:
            return "aarch64"
    if re.search(r"%(?:r[abcd]x|r[sd]i|rsp|rbp|e[abcd]x)\b", text) or "\tretq" in text:
        return "x86_64"
    if re.search(r":\s+[0-9a-fA-F]{8}\s+\t", text) or re.search(r"\b(?:d65f03c0|x30|wzr|xzr|b\.eq)\b", text):
        return "aarch64"
    return "x86_64"


def _hex_byte_count(hex_part: str) -> int:
    toks = hex_part.strip().split()
    total = 0
    for t in toks:
        if len(t) == 8:
            total += 4
        elif len(t) == 2:
            total += 1
        elif len(t) > 0 and len(t) % 2 == 0:
            total += len(t) // 2
    return total


def _split_x64_operands(ops: str) -> list[str]:
    """Split AT&T x86-64 operands on top-level commas (outside `(...)`)."""
    out: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in ops:
        if ch == "(":
            depth += 1
            cur.append(ch)
        elif ch == ")":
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


def _strip_disasm_annotations(asm: str, arch: str = "auto") -> tuple[str, str]:
    """Extract `(mnemonic, operands)` from objdump instruction text."""
    # Strip trailing `// comment` (AArch64 objdump constant annotations) and `# addr` comments.
    cleaned = re.sub(r"\s+//.*$", "", asm).strip()
    # Strip branch target symbol annotation `<foo+0x10>` at end of line, preserving `*` if indirect.
    cleaned = re.sub(r"\s+<[^>]+>\s*$", "", cleaned).strip()
    # Strip GNU objdump `# <addr>` PC-rel comment on x86-64 (requires whitespace AFTER `#`, so AArch64 `#0x1` is preserved).
    if arch != "aarch64":
        cleaned = re.sub(r"\s+#\s+[0-9a-fA-F]+.*$", "", cleaned).strip()
    if not cleaned:
        return ("", "")
    # Handle GNU objdump prefixes like `data16 data16 cs nopw 0x0(%rax,%rax,1)` or `lock ...`
    parts = cleaned.split(None, 1)
    mnem = parts[0].lower()
    ops = parts[1].strip() if len(parts) > 1 else ""
    while mnem in ("data16", "cs", "ds", "es", "fs", "gs", "ss", "rep", "repz", "repe", "repne", "lock", "bnd", "notrack"):
        if mnem in ("rep", "repz", "repe", "repne") and ops == "":
            break
        if mnem in ("rep", "repz", "repe", "repne") and ops.startswith(("movs", "stos", "scas", "cmps")):
            break
        if not ops:
            break
        sub = ops.split(None, 1)
        mnem = sub[0].lower()
        ops = sub[1].strip() if len(sub) > 1 else ""
    return mnem, ops


def _is_x64_gpr(op: str) -> bool:
    return op.startswith("%") and not op.startswith(("%xmm", "%ymm", "%zmm", "%st", "%cr", "%dr"))


def _classify_x86_64(fc: FuncCensus, insn: InsnRecord) -> None:
    m = insn.mnemonic
    ops = insn.operands
    fc.text_bytes += insn.size
    if insn.is_data or m in _DATA_MNEMONICS:
        fc.lit_pool_words += 1
        fc.lit_pool_bytes += insn.size
        return
    if m in ("nop", "nopw", "nopl", "nopq") or (m in ("xchg", "xchgw") and ops in ("%ax, %ax", "%ax,%ax")):
        fc.raw_insns += 1
        fc.nop_insns += 1
        fc.nop_bytes += insn.size
        return

    fc.raw_insns += 1
    fc.insns += 1
    fc.code_bytes += insn.size

    if m == "int3":
        return

    if m in ("push", "pushq", "pushl", "pop", "popq", "popl"):
        fc.push_pop += 1
        return

    op_list = _split_x64_operands(ops) if ops else []

    # Stack frame spills & reloads via (%rsp...) excluding LEA and RSP adjustments.
    if m not in ("lea", "leal", "leaq") and _X64_RSP_MEM_RE.search(ops):
        if len(op_list) >= 2 and _X64_RSP_MEM_RE.search(op_list[-1]):
            fc.spills += 1
        else:
            fc.reloads += 1

    # RIP-relative loads/stores (.rodata constant pool, jump tables)
    if "(%rip)" in ops:
        fc.lit_pool_loads += 1

    # Move / extension / zero-idiom classification
    if m in _X64_REG_MOV:
        if len(op_list) == 2 and _is_x64_gpr(op_list[0]) and _is_x64_gpr(op_list[1]):
            fc.reg_mov += 1
        elif len(op_list) == 2 and op_list[0].startswith("$") and _is_x64_gpr(op_list[1]):
            fc.imm_mov += 1
    elif m in _X64_EXT_MOV:
        fc.ext_mov += 1
    elif m in ("xor", "xorl", "xorq", "pxor", "vpxor"):
        if len(op_list) >= 2 and op_list[0] == op_list[-1]:
            fc.zero_idiom += 1

    # Predicated / flag ops
    if m.startswith("cmov"):
        fc.cmov += 1
        fc.cond_ops += 1
    elif m.startswith("set"):
        fc.setcc += 1
        fc.cond_ops += 1

    # Idioms
    if m in ("lea", "leal", "leaq"):
        fc.lea += 1
    elif m in _X64_ADC_SBB:
        fc.adc_sbb += 1
    elif m in _X64_BIT_OPS:
        fc.bit_ops += 1

    # SIMD / scalar FP
    if _X64_VEC_REG_RE.search(ops):
        if _X64_SCALAR_FP_RE.match(m):
            fc.fp_scalar += 1
        else:
            fc.simd_vec += 1

    # Control flow
    if m in ("jmp", "jmpq"):
        if ops.startswith("*"):
            fc.indirect_br += 1
        else:
            fc.uncond_br += 1
    elif m in _X64_JCC:
        fc.cond_br += 1
    elif m in ("call", "callq"):
        if ops.startswith("*"):
            fc.indirect_br += 1
        else:
            fc.calls += 1
    elif m in ("ret", "retq"):
        fc.rets += 1


def _classify_aarch64(fc: FuncCensus, insn: InsnRecord) -> None:
    m = insn.mnemonic
    ops = insn.operands
    fc.text_bytes += insn.size
    if insn.is_data or m in _DATA_MNEMONICS:
        fc.lit_pool_words += 1
        fc.lit_pool_bytes += insn.size
        return
    if m == "nop":
        fc.raw_insns += 1
        fc.nop_insns += 1
        fc.nop_bytes += insn.size
        return

    fc.raw_insns += 1
    fc.insns += 1
    fc.code_bytes += insn.size

    ops_l = ops.lower()
    parts = [p.strip() for p in ops_l.split(",")] if ops_l else []

    has_x16 = bool(_A64_X16_RE.search(ops_l))
    has_x17 = bool(_A64_X17_RE.search(ops_l))
    if has_x16:
        fc.x16_insns += 1
        if m in ("add", "adds", "sub", "subs"):
            fc.add_x16 += 1
    if has_x17:
        fc.x17_insns += 1

    is_mem_bracket = "[" in ops_l
    is_sp_mem = bool(_A64_SP_BASE_RE.search(ops_l))

    # STP / LDP / STR / LDR memory & pairing metrics
    if m == "stp":
        fc.stp_count += 1
        is_vec = bool(_A64_Q_REG_RE.search(ops_l) or _A64_SCALAR_FP_REG_RE.search(ops_l))
        if is_vec:
            fc.vec_stp += 1
        else:
            fc.gp_stp += 1
        if is_sp_mem:
            fc.spills += 1
            if _A64_CALLEE_REG_RE.search(ops_l):
                fc.callee_sp_ops += 1
    elif m == "ldp":
        fc.ldp_count += 1
        is_vec = bool(_A64_Q_REG_RE.search(ops_l) or _A64_SCALAR_FP_REG_RE.search(ops_l))
        if is_vec:
            fc.vec_ldp += 1
        else:
            fc.gp_ldp += 1
        if is_sp_mem:
            fc.reloads += 1
            if _A64_CALLEE_REG_RE.search(ops_l):
                fc.callee_sp_ops += 1
    elif m in _A64_STR_MEM:
        fc.str_mem_count += 1
        if is_sp_mem:
            fc.spills += 1
            if _A64_CALLEE_REG_RE.search(ops_l):
                fc.callee_sp_ops += 1
        if _A64_IDX_MEM_RE.search(ops_l) and not is_sp_mem:
            fc.indexed_mem += 1
    elif m in _A64_LDR_MEM:
        if is_mem_bracket:
            fc.ldr_mem_count += 1
            if is_sp_mem:
                fc.reloads += 1
                if _A64_CALLEE_REG_RE.search(ops_l):
                    fc.callee_sp_ops += 1
            elif _A64_IDX_MEM_RE.search(ops_l):
                fc.indexed_mem += 1
        else:
            # PC-relative literal pool load `ldr xN, 0x...`
            fc.pc_lit_ldr += 1
            fc.lit_pool_loads += 1
    elif m in ("adrp", "adr"):
        fc.adrp_adr += 1
        fc.lit_pool_loads += 1

    # Move / immediate / zero / ext
    if m == "mov":
        if len(parts) >= 2 and parts[1].startswith("#"):
            fc.imm_mov += 1
            if parts[1] in ("#0", "#0x0"):
                fc.zero_idiom += 1
        elif len(parts) >= 2 and parts[1] in ("wzr", "xzr"):
            fc.zero_idiom += 1
        elif len(parts) >= 2 and not (
            _A64_VEC_LANE_RE.search(ops_l)
            or _A64_Q_REG_RE.search(ops_l)
            or _A64_SCALAR_FP_REG_RE.search(ops_l)
        ):
            fc.reg_mov += 1
    elif m in ("movz", "movn", "movk"):
        fc.imm_mov += 1
        if m == "movz" and len(parts) >= 2 and parts[1] in ("#0", "#0x0"):
            fc.zero_idiom += 1
    elif m == "orr" and len(parts) == 3 and parts[1] in ("xzr", "wzr"):
        fc.reg_mov += 1
    elif m in ("add", "sub") and len(parts) == 3 and parts[2] in ("#0", "#0x0"):
        fc.reg_mov += 1
    elif m in _A64_EXT:
        fc.ext_mov += 1

    # Predicated / conditional
    if m in _A64_CSEL:
        fc.csel_family += 1
        fc.cond_ops += 1
    elif m in _A64_CINC_CSET:
        fc.cinc_cset += 1
        fc.cond_ops += 1
    elif m in _A64_CCMP:
        fc.ccmp_ccmn += 1
        fc.cond_ops += 1

    # Idioms
    if m in _A64_MADD:
        fc.madd_msub += 1
    elif m in _A64_BITFIELD:
        fc.ubfx_sbfx += 1
    if m in ("add", "adds", "sub", "subs", "cmp", "cmn", "and", "ands", "tst", "orr", "orn", "eor", "eon", "bic", "bics") and _A64_SHIFT_EXT_RE.search(ops_l):
        fc.shifted_alu += 1
    if m in ("adc", "adcs", "sbc", "sbcs"):
        fc.adc_sbb += 1
    if m in ("clz", "cls", "rbit", "rev", "rev16", "rev32"):
        fc.bit_ops += 1

    # SIMD / scalar FP
    if _A64_VEC_LANE_RE.search(ops_l) or _A64_Q_REG_RE.search(ops_l) or m in _A64_SIMD_MNEM:
        if m == "fmov" and not (_A64_VEC_LANE_RE.search(ops_l) or _A64_Q_REG_RE.search(ops_l)):
            fc.fp_scalar += 1
        else:
            fc.simd_vec += 1
    elif m in _A64_FP_SCALAR_MNEM or _A64_SCALAR_FP_REG_RE.search(ops_l):
        fc.fp_scalar += 1

    # Branches / calls / returns
    if m == "b":
        fc.uncond_br += 1
    elif m.startswith("b.") or m in _A64_COND_BR:
        fc.cond_br += 1
    elif m in ("br", "blr"):
        fc.indirect_br += 1
    elif m == "bl":
        fc.calls += 1
    elif m == "ret":
        if ops_l and ops_l not in ("x30", "lr"):
            fc.indirect_br += 1
        else:
            fc.rets += 1


def parse_disassembly(
    text: str,
    arch: str = "auto",
    source_name: str = "<disasm>",
    include_fns: set[str] | None = None,
    exclude_fns: set[str] | None = None,
    alias_map: dict[str, str] | None = None,
) -> CensusReport:
    """Parse `objdump -d` / `llvm-objdump -d` text into per-function `FuncCensus`."""
    resolved_arch = detect_arch_from_disasm(text) if arch == "auto" else normalize_arch(arch)
    report = CensusReport(arch=resolved_arch, sources=[source_name])
    in_text = True
    saw_section = False
    cur_fn: str | None = None
    in_data_map = False
    last_insn: InsnRecord | None = None

    def apply_insn(fn_name: str, insn: InsnRecord) -> None:
        if include_fns is not None and fn_name not in include_fns:
            return
        if exclude_fns is not None and fn_name in exclude_fns:
            return
        fc = report.functions.get(fn_name)
        if fc is None:
            fc = FuncCensus(name=fn_name, arch=resolved_arch)
            report.functions[fn_name] = fc
        if resolved_arch == "x86_64":
            _classify_x86_64(fc, insn)
        else:
            _classify_aarch64(fc, insn)

    for raw_line in text.splitlines():
        line = raw_line.rstrip("\r\n")
        msec = _SECTION_RE.match(line)
        if msec:
            sec = msec.group(1)
            saw_section = True
            in_text = (sec == ".text" or sec.startswith(".text."))
            cur_fn = None
            in_data_map = False
            last_insn = None
            continue
        if saw_section and not in_text:
            continue

        mf = _FUNC_HDR_RE.match(line)
        if mf:
            sym = mf.group(1)
            if _MAPPING_SYM_RE.match(sym):
                in_data_map = sym.startswith("$d")
                last_insn = None
                continue
            in_data_map = False
            if alias_map and sym in alias_map:
                sym = alias_map[sym]
            cur_fn = sym
            last_insn = None
            # Ensure even empty/stub functions appear if in filter
            if (include_fns is None or sym in include_fns) and (exclude_fns is None or sym not in exclude_fns):
                report.functions.setdefault(sym, FuncCensus(name=sym, arch=resolved_arch))
            continue

        mins = _INSN_LINE_RE.match(line)
        if not mins or cur_fn is None:
            continue

        addr = int(mins.group(1), 16)
        rest = mins.group(2)

        # GNU objdump wrapped continuation line (`8b:\t00 00 00 00 00`)
        if _HEX_ONLY_RE.match(rest) and last_insn is not None:
            extra_bytes = _hex_byte_count(rest)
            last_insn.size += extra_bytes
            if include_fns is None or cur_fn in include_fns:
                if exclude_fns is None or cur_fn not in exclude_fns:
                    fc = report.functions.get(cur_fn)
                    if fc is not None:
                        fc.text_bytes += extra_bytes
                        if last_insn.is_data:
                            fc.lit_pool_bytes += extra_bytes
                        elif last_insn.is_nop:
                            fc.nop_bytes += extra_bytes
                        else:
                            fc.code_bytes += extra_bytes
            continue

        if "\t" in rest:
            hex_part, asm_part = rest.split("\t", 1)
        else:
            mh = _HEX_SPLIT_RE.match(rest)
            if not mh:
                continue
            hex_part, asm_part = mh.group(1), mh.group(2)

        sz = _hex_byte_count(hex_part)
        if sz == 0:
            continue
        mnem, ops = _strip_disasm_annotations(asm_part, arch=resolved_arch)
        is_data = in_data_map or (mnem in _DATA_MNEMONICS)
        is_nop = (not is_data) and (
            mnem in ("nop", "nopw", "nopl", "nopq")
            or (resolved_arch == "x86_64" and mnem in ("xchg", "xchgw") and ops in ("%ax, %ax", "%ax,%ax"))
        )
        insn = InsnRecord(addr=addr, size=sz, mnemonic=mnem, operands=ops, is_data=is_data, is_nop=is_nop)
        apply_insn(cur_fn, insn)
        last_insn = insn

    return report


def disassemble_file(path: pathlib.Path, arch: str = "auto", objdump_bin: str | None = None) -> tuple[str, str]:
    """Return `(resolved_arch, objdump_text)` for a `.o`, `.s`, or `.dump` file."""
    suf = path.suffix.lower()
    if suf in (".dump", ".dis", ".objdump", ".txt"):
        txt = path.read_text(encoding="utf-8", errors="replace")
        resolved = detect_arch_from_disasm(txt) if arch == "auto" else normalize_arch(arch)
        return resolved, txt

    if suf in (".s", ".asm"):
        txt = path.read_text(encoding="utf-8", errors="replace")
        resolved = detect_arch_from_asm(txt) if arch == "auto" else normalize_arch(arch)
        cc_bin = find_cc(resolved)
        with tempfile.TemporaryDirectory(prefix="asm_census_") as td:
            obj_p = pathlib.Path(td) / (path.stem + ".o")
            cmd = [cc_bin]
            if "clang" in pathlib.Path(cc_bin).name:
                cmd.append("-Wno-unused-command-line-argument")
            cmd.extend(["-c", str(path), "-o", str(obj_p)])
            res = subprocess.run(cmd, capture_output=True, text=True, check=False)
            if res.returncode != 0:
                raise RuntimeError(f"Failed assembling {path}: {res.stderr or res.stdout}")
            od_bin = objdump_bin or find_objdump(resolved)
            out = subprocess.check_output([od_bin, "-d", str(obj_p)], text=True)
            return resolved, out

    resolved = detect_arch_from_elf(path) if arch == "auto" else normalize_arch(arch)
    od_bin = objdump_bin or find_objdump(resolved)
    cmd = [od_bin, "-d"]
    if pathlib.Path(od_bin).name == "objdump":
        cmd.append("--insn-width=16")
    cmd.append(str(path))
    out = subprocess.check_output(cmd, text=True)
    return resolved, out


def census_files(
    paths: list[pathlib.Path],
    arch: str = "auto",
    include_fns: set[str] | None = None,
    exclude_fns: set[str] | None = None,
    alias_map: dict[str, str] | None = None,
    objdump_bin: str | None = None,
) -> CensusReport:
    """Aggregate disassembly census across one or more `.o`/`.s`/`.dump` files."""
    if not paths:
        raise ValueError("No input files provided")
    merged: CensusReport | None = None
    for p in paths:
        res_arch, disasm = disassemble_file(p, arch=arch, objdump_bin=objdump_bin)
        part = parse_disassembly(
            disasm,
            arch=res_arch,
            source_name=str(p),
            include_fns=include_fns,
            exclude_fns=exclude_fns,
            alias_map=alias_map,
        )
        if merged is None:
            merged = part
        else:
            if merged.arch != part.arch:
                raise ValueError(f"Mixed architectures across files: {merged.arch} vs {part.arch}")
            merged.sources.extend(part.sources)
            for fn_name, fc in part.functions.items():
                if fn_name in merged.functions:
                    merged.functions[fn_name].add_from(fc)
                else:
                    merged.functions[fn_name] = fc
    assert merged is not None
    return merged


def _ratio_str(num: float, den: float, fmt: str = ".3f") -> str:
    if den <= 0:
        return "n/a"
    return f"{num / den:{fmt}}x"


def format_single_markdown(report: CensusReport, top_n: int = 15, per_fn: bool = False) -> str:
    """Format a single `CensusReport` as concise Markdown."""
    tot = report.total()
    lines = [
        f"### Assembly Census ({report.arch}, {len(report.functions)} functions)",
        "",
        "| Metric | Value |",
        "|---|---:|",
        f"| `.text` bytes | {tot.text_bytes:,} |",
        f"| Active code bytes | {tot.code_bytes:,} |",
        f"| Alignment NOP bytes (insns) | {tot.nop_bytes:,} ({tot.nop_insns:,}) |",
        f"| Literal-pool bytes (words) | {tot.lit_pool_bytes:,} ({tot.lit_pool_words:,}) |",
        f"| Active insns (raw incl. NOPs) | {tot.insns:,} ({tot.raw_insns:,}) |",
        f"| Stack spills / reloads (`[rsp`/`[sp`) | {tot.spills:,} / {tot.reloads:,} (sum {tot.stack_mem_ops:,}) |",
        f"| `push`/`pop` (x64) / callee-SP ops (A64) | {tot.push_pop:,} / {tot.callee_sp_ops:,} |",
        f"| `reg_mov` / `imm_mov` / `zero_idiom` / `ext_mov` | {tot.reg_mov:,} / {tot.imm_mov:,} / {tot.zero_idiom:,} / {tot.ext_mov:,} |",
        f"| Predicated (`cmov`/`setcc`/`csel`/`cinc`/`ccmp`) | {tot.cond_ops:,} (cmov={tot.cmov:,}, setcc={tot.setcc:,}, csel={tot.csel_family:,}, cinc={tot.cinc_cset:,}, ccmp={tot.ccmp_ccmn:,}) |",
        f"| Literal-pool loads (`(%rip)` / `ldr =c` / `adrp`) | {tot.lit_pool_loads:,} (pc_ldr={tot.pc_lit_ldr:,}, adrp={tot.adrp_adr:,}) |",
        f"| Scratch `x16` (`add x16`) / `x17` (A64) | {tot.x16_insns:,} ({tot.add_x16:,}) / {tot.x17_insns:,} |",
        f"| A64 `stp`/`ldp` vs `str`/`ldr` (slot pair ratio) | {tot.stp_count:,}/{tot.ldp_count:,} vs {tot.str_mem_count:,}/{tot.ldr_mem_count:,} ({tot.pair_slot_ratio * 100:.1f}%) |",
        f"| Idioms (`lea`/`madd`/`ubfx`/`shifted`/`idx`) | lea={tot.lea:,}, madd={tot.madd_msub:,}, ubfx={tot.ubfx_sbfx:,}, sh_alu={tot.shifted_alu:,}, idx={tot.indexed_mem:,} |",
        f"| SIMD vec / scalar FP | {tot.simd_vec:,} / {tot.fp_scalar:,} |",
        f"| Branches (`uncond` / `indir` / `cond` / `call` / `ret`) | {tot.uncond_br:,} / {tot.indirect_br:,} / {tot.cond_br:,} / {tot.calls:,} / {tot.rets:,} |",
    ]
    if per_fn and report.functions:
        ranked = sorted(report.functions.values(), key=lambda f: f.text_bytes, reverse=True)[:top_n]
        lines.extend([
            "",
            f"#### Top {len(ranked)} Functions by `.text` Bytes",
            "",
            "| Function | `.text` B | Insns | NOP B | Spills+Reloads | reg_mov | cond | lit_ldr | stp+ldp / str+ldr | SIMD | uncond_br |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|",
        ])
        for f in ranked:
            pair_col = (
                f"{f.stp_count + f.ldp_count}/{f.str_mem_count + f.ldr_mem_count} ({f.pair_slot_ratio * 100:.0f}%)"
                if report.arch == "aarch64"
                else "-"
            )
            lines.append(
                f"| `{f.name}` | {f.text_bytes:,} | {f.insns:,} | {f.nop_bytes:,} | "
                f"{f.stack_mem_ops:,} | {f.reg_mov:,} | {f.cond_ops:,} | {f.lit_pool_loads:,} | "
                f"{pair_col} | {f.simd_vec:,} | {f.uncond_br:,} |"
            )
    return "\n".join(lines)


def compare_reports(
    clang_rep: CensusReport,
    qbe_rep: CensusReport,
    matched_only: bool = True,
) -> dict[str, Any]:
    """Compare `clang -O3` baseline vs `LeanQbe` candidate."""
    common_names = set(clang_rep.functions) & set(qbe_rep.functions)
    filt = common_names if (matched_only and common_names) else None
    c_tot = clang_rep.total(filt)
    q_tot = qbe_rep.total(filt)

    per_fn: list[dict[str, Any]] = []
    for name in sorted(common_names):
        cf = clang_rep.functions[name]
        qf = qbe_rep.functions[name]
        per_fn.append({
            "name": name,
            "clang_text_bytes": cf.text_bytes,
            "leanqbe_text_bytes": qf.text_bytes,
            "text_ratio": round(qf.text_bytes / cf.text_bytes, 4) if cf.text_bytes > 0 else None,
            "text_delta_bytes": qf.text_bytes - cf.text_bytes,
            "clang_insns": cf.insns,
            "leanqbe_insns": qf.insns,
            "insn_ratio": round(qf.insns / cf.insns, 4) if cf.insns > 0 else None,
            "insn_delta": qf.insns - cf.insns,
            "clang": cf.to_dict(),
            "leanqbe": qf.to_dict(),
        })
    per_fn.sort(key=lambda r: abs(r["text_delta_bytes"]), reverse=True)

    return {
        "arch": qbe_rep.arch,
        "matched_only": bool(filt),
        "clang_fn_count": len(clang_rep.functions),
        "leanqbe_fn_count": len(qbe_rep.functions),
        "common_fn_count": len(common_names),
        "clang_total": c_tot.to_dict(),
        "leanqbe_total": q_tot.to_dict(),
        "text_ratio": round(q_tot.text_bytes / c_tot.text_bytes, 4) if c_tot.text_bytes > 0 else None,
        "code_ratio": round(q_tot.code_bytes / c_tot.code_bytes, 4) if c_tot.code_bytes > 0 else None,
        "insn_ratio": round(q_tot.insns / c_tot.insns, 4) if c_tot.insns > 0 else None,
        "per_function": per_fn,
    }


def format_compare_markdown(cmp_doc: dict[str, Any], top_n: int = 15, per_fn: bool = True) -> str:
    """Render side-by-side `clang -O3` vs `LeanQbe` comparison Markdown."""
    c = cmp_doc["clang_total"]
    q = cmp_doc["leanqbe_total"]
    arch = cmp_doc["arch"]
    lines = [
        f"### Clang -O3 vs LeanQbe Static Assembly Census ({arch})",
        "",
        f"- Functions: clang={cmp_doc['clang_fn_count']}, leanqbe={cmp_doc['leanqbe_fn_count']}, matched={cmp_doc['common_fn_count']} (scope={'matched' if cmp_doc['matched_only'] else 'all'})",
        "",
        "| Metric | clang -O3 | LeanQbe | LeanQbe / clang | Delta |",
        "|---|---:|---:|---:|---:|",
    ]
    rows = [
        (".text bytes", "text_bytes"),
        ("Active code bytes", "code_bytes"),
        ("Active insns", "insns"),
        ("Alignment NOP bytes", "nop_bytes"),
        ("Literal-pool bytes", "lit_pool_bytes"),
        ("Stack spills (`[rsp`/`[sp`)", "spills"),
        ("Stack reloads (`[rsp`/`[sp`)", "reloads"),
        ("Callee `push`/`pop` (x64)", "push_pop"),
        ("`reg_mov` copies", "reg_mov"),
        ("`imm_mov` loads", "imm_mov"),
        ("`ext_mov` zext/sext", "ext_mov"),
        ("Predicated (`cmov`/`csel`/`cinc`/`ccmp`)", "cond_ops"),
        ("Lit-pool loads (`(%rip)` / `ldr =c` / `adrp`)", "lit_pool_loads"),
        ("Scratch `x16` (`add x16`) insns", "x16_insns"),
        ("`add x16` insns", "add_x16"),
        ("A64 `stp` / `ldp`", None),
        ("A64 `str` / `ldr` (mem)", None),
        ("A64 pair slot ratio", None),
        ("`lea` (x64)", "lea"),
        ("`madd`/`msub` (A64)", "madd_msub"),
        ("`ubfx`/`sbfx` (A64)", "ubfx_sbfx"),
        ("`cinc`/`cset` (A64)", "cinc_cset"),
        ("SIMD vector insns", "simd_vec"),
        ("Uncond `jmp`/`b`", "uncond_br"),
        ("Indirect `jmp*`/`br`/`blr`", "indirect_br"),
        ("Cond branches", "cond_br"),
        ("Direct calls", "calls"),
    ]
    for label, key in rows:
        if arch == "x86_64" and key in ("x16_insns", "add_x16", "madd_msub", "ubfx_sbfx", "cinc_cset"):
            continue
        if arch == "x86_64" and label.startswith("A64 "):
            continue
        if arch == "aarch64" and key in ("push_pop", "lea"):
            continue
        if label == "A64 `stp` / `ldp`":
            cv = c["stp_count"] + c["ldp_count"]
            qv = q["stp_count"] + q["ldp_count"]
            lines.append(
                f"| {label} | {c['stp_count']:,}/{c['ldp_count']:,} | "
                f"{q['stp_count']:,}/{q['ldp_count']:,} | {_ratio_str(qv, cv)} | {qv - cv:+,} |"
            )
            continue
        if label == "A64 `str` / `ldr` (mem)":
            cv = c["str_mem_count"] + c["ldr_mem_count"]
            qv = q["str_mem_count"] + q["ldr_mem_count"]
            lines.append(
                f"| {label} | {c['str_mem_count']:,}/{c['ldr_mem_count']:,} | "
                f"{q['str_mem_count']:,}/{q['ldr_mem_count']:,} | {_ratio_str(qv, cv)} | {qv - cv:+,} |"
            )
            continue
        if label == "A64 pair slot ratio":
            cp = c["pair_slot_ratio"] * 100.0
            qp = q["pair_slot_ratio"] * 100.0
            lines.append(f"| {label} | {cp:.1f}% | {qp:.1f}% | - | {qp - cp:+.1f} pp |")
            continue
        assert key is not None
        cv = c[key]
        qv = q[key]
        lines.append(f"| {label} | {cv:,} | {qv:,} | {_ratio_str(qv, cv)} | {qv - cv:+,} |")

    if per_fn and cmp_doc["per_function"]:
        top = cmp_doc["per_function"][:top_n]
        lines.extend([
            "",
            f"#### Top {len(top)} Functions by |`.text` Byte Delta|",
            "",
            "| Function | clang B | LeanQbe B | B Ratio | Delta B | clang Insns | LeanQbe Insns | Insns Ratio | QBE Spills+Rel | QBE reg_mov |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for r in top:
            br = f"{r['text_ratio']:.3f}x" if r["text_ratio"] is not None else "n/a"
            ir = f"{r['insn_ratio']:.3f}x" if r["insn_ratio"] is not None else "n/a"
            qsp = r["leanqbe"]["stack_mem_ops"]
            qmv = r["leanqbe"]["reg_mov"]
            lines.append(
                f"| `{r['name']}` | {r['clang_text_bytes']:,} | {r['leanqbe_text_bytes']:,} | "
                f"{br} | {r['text_delta_bytes']:+,} | {r['clang_insns']:,} | {r['leanqbe_insns']:,} | "
                f"{ir} | {qsp:,} | {qmv:,} |"
            )
    return "\n".join(lines)


def _parse_symbol_list(raw: str | None) -> set[str] | None:
    if not raw:
        return None
    out = {tok.strip() for tok in raw.split(",") if tok.strip()}
    return out or None


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Parse x86-64 / AArch64 objdump output and compare clang -O3 vs LeanQbe."
    )
    ap.add_argument("inputs", nargs="*", type=pathlib.Path, help="Object/asm/disasm files (single mode)")
    ap.add_argument("--clang", nargs="+", type=pathlib.Path, default=None, help="clang -O3 .o/.s/.dump files")
    ap.add_argument("--leanqbe", nargs="+", type=pathlib.Path, default=None, help="LeanQbe .o/.s/.dump files")
    ap.add_argument("--arch", default="auto", help="Architecture: auto|x86_64|aarch64")
    ap.add_argument("--include-fns", default=None, help="Comma-separated function allowlist")
    ap.add_argument("--exclude-fns", default=None, help="Comma-separated function denylist")
    ap.add_argument("--all-fns", action="store_true", help="Compare all functions instead of matched intersection")
    ap.add_argument("--per-fn", action="store_true", help="Include per-function table in Markdown")
    ap.add_argument("--top", type=int, default=15, help="Max functions in per-function table")
    ap.add_argument("--format", choices=["md", "json"], default="md", help="Stdout format")
    ap.add_argument("--out-json", type=pathlib.Path, default=None, help="Optional JSON output path")
    args = ap.parse_args(argv)

    inc = _parse_symbol_list(args.include_fns)
    exc = _parse_symbol_list(args.exclude_fns)
    arch = normalize_arch(args.arch)

    if args.clang and args.leanqbe:
        c_rep = census_files(args.clang, arch=arch, include_fns=inc, exclude_fns=exc)
        q_rep = census_files(args.leanqbe, arch=arch, include_fns=inc, exclude_fns=exc)
        doc = compare_reports(c_rep, q_rep, matched_only=not args.all_fns)
        if args.out_json:
            args.out_json.parent.mkdir(parents=True, exist_ok=True)
            args.out_json.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
        if args.format == "json":
            print(json.dumps(doc, indent=2))
        else:
            print(format_compare_markdown(doc, top_n=args.top, per_fn=args.per_fn))
        return 0

    if not args.inputs:
        ap.error("Provide positional input files or both --clang and --leanqbe")

    rep = census_files(args.inputs, arch=arch, include_fns=inc, exclude_fns=exc)
    doc = rep.to_dict()
    if args.out_json:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    if args.format == "json":
        print(json.dumps(doc, indent=2))
    else:
        print(format_single_markdown(rep, top_n=args.top, per_fn=args.per_fn))
    return 0


if __name__ == "__main__":
    sys.exit(main())
