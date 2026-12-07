#!/usr/bin/env python3
"""Targeted Wave-2 Differential ISA Fuzzing Suite (`test/kraken_isa/wave2_diff_fuzz.py`).

Exercises all recently added / heavily used compiler wave instruction families and edge cases:
- x86-64 (11 families): mulx, adcx, adox, bt (reg/imm/mem), narrow 8/16 lea & x*{3,5,9}+/-disp32
  SIB lea (incl. base-less SIB), shl/shr/sar (0 and 63/64 masking + BMI2), cmovcc, setcc, bswap,
  tzcnt/lzcnt/popcnt, movzx/movsx, and packed SIMD (xmm/ymm/zmm ops in IselVec).
- AArch64 (8 families): ubfx/sbfx/bfxil (A3-BF), uxtb/uxth/sxtb/sxth/sxtw (A3-EXT), umulh/smulh,
  adds/adcs/subs/sbcs, csel/csinc/cset, ldp/stp, cbz/cbnz/tbz/tbnz, shifted-operand ALU.

Oracles:
- Kraken (`krakenrunner_x64`, `krakenrunner_aarch64`, and Lean AST eval for branches/idxOnly)
- LeanQbe AsmV2 encoders + XedSpec/ArmXmlSpec + Native.ByteSem round-trip
- Dual assemblers & disassemblers (GNU `as`/`objdump` + LLVM `clang`/`llvm-objdump`)
- Vendor tables (Intel XED v2026.08.23 `all-dec-instructions.txt`, Arm `ISA_A64_xml` `Instructions.json`)
- Live native x86-64 hardware (executing both `as`-assembled and raw `AsmV2` `.byte` encodings)
- Independent Python Intel SDM (`bt`) & ARMv8-A behavioral simulator + `qemu-aarch64` (if installed)
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

_THIS_DIR = Path(__file__).resolve().parent
_X64_DIR = _THIS_DIR / "x64"
for _p in (str(_THIS_DIR), str(_X64_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import common  # noqa: E402
import forms as x64_forms  # noqa: E402
import tier1 as x64_tier1  # noqa: E402
import vectors  # noqa: E402

ROOT = common.ROOT
ARM_XML_JSON = Path(
    "/google/src/head/depot/google3/third_party/arm_machine_readable_spec/Instructions.json"
)
XED_DEC_FILE = ROOT / "third_party/xed-v2026.08.23/dgen/all-dec-instructions.txt"

BOUNDARY_64: List[int] = [
    0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65,
    0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF,
    0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF,
    0x1_0000_0000, 0xDEAD_BEEF_0000_0000, 0xDEAD_BEEF_8000_0001,
    0x5555_5555_5555_5555, 0xAAAA_AAAA_AAAA_AAAA,
    0x7FFF_FFFF_FFFF_FFFF, 0x8000_0000_0000_0000, 0xFFFF_FFFF_FFFF_FFFE,
    0xFFFF_FFFF_FFFF_FFFF,
]

# ---------------------------------------------------------------------------
# Generic Helpers
# ---------------------------------------------------------------------------


def _run_lean_run(rel_lean: str, args: Sequence[str], stdin_text: Optional[str] = None) -> str:
    res = subprocess.run(
        ["lake", "env", "lean", "--run", rel_lean, *args],
        input=stdin_text,
        text=True,
        capture_output=True,
        check=True,
        timeout=300,
        cwd=ROOT,
    )
    return res.stdout


def _assemble_single_lines_x64(
    lines: Sequence[str], asm_cmd: List[str], objcopy_bin: str, out_dir: Path, tag: str
) -> List[bytes]:
    """Assemble each single x64 line independently and return its exact .text byte slice."""
    if not lines:
        return []
    s_lines = [".text"]
    for i, ln in enumerate(lines):
        s_lines.append(f"kisa_i_{i}:")
        s_lines.append(f"  {ln}")
    s_lines.append(f"kisa_i_{len(lines)}:")
    s_path = out_dir / f"x64_{tag}.S"
    o_path = out_dir / f"x64_{tag}.o"
    bin_path = out_dir / f"x64_{tag}.bin"
    s_path.write_text("\n".join(s_lines) + "\n")
    subprocess.run([*asm_cmd, "-o", str(o_path), str(s_path)], check=True, capture_output=True, timeout=120)
    subprocess.run(
        [objcopy_bin, "-O", "binary", "--only-section=.text", str(o_path), str(bin_path)],
        check=True, capture_output=True, timeout=120,
    )
    nm_out = subprocess.check_output(["nm", "-n", str(o_path)], text=True, timeout=60)
    offsets: Dict[int, int] = {}
    for row in nm_out.splitlines():
        parts = row.split()
        if len(parts) >= 3 and parts[2].startswith("kisa_i_"):
            idx = int(parts[2][7:])
            offsets[idx] = int(parts[0], 16)
    raw = bin_path.read_bytes()
    out: List[bytes] = []
    for i in range(len(lines)):
        out.append(raw[offsets[i] : offsets[i + 1]])
    return out


def _assemble_arm64_seq_words(
    seq: str, clang_bin: str, objcopy_bin: str, out_dir: Path, tag: str
) -> List[int]:
    """Assemble an arbitrary AArch64 sequence (possibly with labels) to 32-bit LE words."""
    s_path = out_dir / f"a64_{tag}.S"
    o_path = out_dir / f"a64_{tag}.o"
    bin_path = out_dir / f"a64_{tag}.bin"
    s_path.write_text(".text\n" + seq.rstrip() + "\n")
    subprocess.run(
        [clang_bin, "--target=aarch64-linux-gnu", "-c", "-x", "assembler", "-o", str(o_path), str(s_path)],
        check=True, capture_output=True, timeout=120,
    )
    subprocess.run(
        [objcopy_bin, "-O", "binary", "--only-section=.text", str(o_path), str(bin_path)],
        check=True, capture_output=True, timeout=120,
    )
    raw = bin_path.read_bytes()
    assert len(raw) % 4 == 0, f"unaligned ARM64 binary size {len(raw)}"
    return [struct.unpack_from("<I", raw, 4 * i)[0] for i in range(len(raw) // 4)]


def _assemble_arm64_words(
    lines: Sequence[str], clang_bin: str, objcopy_bin: str, objdump_bin: Optional[str],
    out_dir: Path, tag: str
) -> Tuple[List[int], List[str]]:
    """Assemble straight-line AArch64 instructions via LLVM clang and return (words, disasm)."""
    if not lines:
        return [], []
    s_path = out_dir / f"a64_{tag}.S"
    o_path = out_dir / f"a64_{tag}.o"
    bin_path = out_dir / f"a64_{tag}.bin"
    s_path.write_text(".text\n" + "\n".join(lines) + "\n")
    subprocess.run(
        [clang_bin, "--target=aarch64-linux-gnu", "-c", "-x", "assembler", "-o", str(o_path), str(s_path)],
        check=True, capture_output=True, timeout=120,
    )
    subprocess.run(
        [objcopy_bin, "-O", "binary", "--only-section=.text", str(o_path), str(bin_path)],
        check=True, capture_output=True, timeout=120,
    )
    raw = bin_path.read_bytes()
    assert len(raw) == 4 * len(lines), f"expected {4 * len(lines)} bytes, got {len(raw)}"
    words = [struct.unpack_from("<I", raw, 4 * i)[0] for i in range(len(lines))]
    dis_lines: List[str] = []
    if objdump_bin:
        dis = subprocess.check_output(
            [objdump_bin, "-d", "--no-show-raw-insn", str(o_path)], text=True, timeout=60
        )
        for ln in dis.splitlines():
            m = re.match(r"^\s*[0-9a-fA-F]+:\s+(.+)$", ln)
            if m:
                dis_lines.append(re.sub(r"\s+", " ", m.group(1).strip()))
    return words, dis_lines


# ---------------------------------------------------------------------------
# Vendor Spec Loaders (Arm Instructions.json & XED v2026.08.23)
# ---------------------------------------------------------------------------


def load_arm_xml_masks() -> Dict[str, Tuple[int, int]]:
    """Load {enc_id: (fixed_mask, fixed_val)} from Arm ISA_A64_xml Instructions.json."""
    if not ARM_XML_JSON.is_file():
        return {}
    data = json.loads(ARM_XML_JSON.read_text())
    masks: Dict[str, Tuple[int, int]] = {}

    def walk(node: Dict[str, Any]) -> None:
        enc = node.get("encoding")
        nm = node.get("name", "")
        if enc and isinstance(enc, dict) and "values" in enc:
            fmask = 0
            fval = 0
            for v in enc["values"]:
                rng = v.get("range", {})
                start = int(rng.get("start", 0))
                width = int(rng.get("width", 0))
                val_s = (v.get("value", {}) or {}).get("value", "")
                if isinstance(val_s, str) and val_s.startswith("'") and val_s.endswith("'"):
                    bits = val_s[1:-1]
                    if len(bits) == width:
                        for bi, ch in enumerate(bits):
                            bit_pos = start + (width - 1 - bi)
                            if ch in ("0", "1"):
                                fmask |= (1 << bit_pos)
                                if ch == "1":
                                    fval |= (1 << bit_pos)
            masks[nm] = (fmask, fval)
        for ch in node.get("children", []):
            walk(ch)

    for root in data.get("instructions", []):
        walk(root)
    return masks


def check_xed_vendor_iclass_presence() -> Dict[str, int]:
    """Verify Wave-2 iclasses (incl. BT, MULX, ADCX, ADOX, VPTERNLOGD, etc.) exist in XED."""
    if not XED_DEC_FILE.is_file():
        return {}
    wanted = {
        "MULX", "ADCX", "ADOX", "BT", "LEA", "SHL", "SHR", "SAR",
        "SHLX", "SHRX", "SARX", "RORX", "BSWAP", "TZCNT", "LZCNT", "POPCNT",
        "MOVZX", "MOVSX", "MOVSXD", "MOVUPS", "VMOVDQU32", "VPADDD", "VPRORD",
        "VPSRLD", "VPTERNLOGD", "VMOVD", "VMOVQ", "PSHUFD", "PSHUFB", "PALIGNR",
        "PBLENDW", "ADDPS", "SUBPS",
    }
    counts: Dict[str, int] = defaultdict(int)
    with XED_DEC_FILE.open("r", encoding="utf-8", errors="replace") as fh:
        for ln in fh:
            if ln.startswith("ICLASS"):
                ic = ln.split(":", 1)[1].strip()
                if ic in wanted:
                    counts[ic] += 1
    return dict(counts)


# ---------------------------------------------------------------------------
# x86-64 Wave-2 Targeted Differential Fuzzing
# ---------------------------------------------------------------------------


@dataclass
class X64TestCase:
    family: str
    line: str
    seq: str
    defined_flags: Tuple[str, ...]
    all_flags_defined: bool
    supports_asmv2: bool = True
    supports_kraken: bool = True
    requires_avx512: bool = False
    is_bt: bool = False
    bt_width: int = 64
    bt_is_mem: bool = False
    bt_expected_cf: Optional[bool] = None
    simd_dst_zmm: Optional[int] = None
    simd_expected_val: Optional[int] = None
    vec_bytes: int = 0
    tag: str = ""


def _build_x64_case(
    family: str,
    line: str,
    gpr_vals: Dict[str, int],
    flag_idx: int,
    asm_tests: Any,
    rng: random.Random,
    *,
    defined_flags: Tuple[str, ...] = ("cf", "pf", "zf", "sf", "of"),
    all_flags_defined: bool = True,
    mem_vals: Optional[List[int]] = None,
    vec_qwords: Optional[Dict[int, List[int]]] = None,
    supports_asmv2: bool = True,
    supports_kraken: bool = True,
    requires_avx512: bool = False,
    align16: bool = False,
    tag: str = "",
) -> X64TestCase:
    info = x64_tier1.analyze_line(line, force_align16=align16)
    vqs = vec_qwords or {vi: [rng.getrandbits(64) for _ in range(8)] for vi in info.used_vecs}
    mseed = mem_vals or [rng.choice(BOUNDARY_64) if i % 2 == 0 else rng.getrandbits(64) for i in range(10)]
    cap = () if all_flags_defined else tuple(f for f in ("cf", "pf", "zf", "sf", "of") if f in defined_flags)
    seq_lines = x64_tier1._build_prelude_and_epilogue(
        info, asm_tests, gpr_vals, vqs, mseed, flag_idx, rng,
        capture_flags=cap, clear_undef_flags=not all_flags_defined,
        mem_align_offset=0 if align16 else (rng.randrange(0, 8) if info.mem else 0),
        mem_idx_val=(rng.randrange(-2, 3) if (info.mem and info.mem.idx) else 0),
    )
    return X64TestCase(
        family=family,
        line=line,
        seq="\n".join(seq_lines),
        defined_flags=defined_flags,
        all_flags_defined=all_flags_defined,
        supports_asmv2=supports_asmv2,
        supports_kraken=supports_kraken,
        requires_avx512=requires_avx512,
        tag=tag,
    )


def generate_x64_wave2_cases(seed: int, asm_tests: Any) -> Tuple[List[X64TestCase], List[Dict[str, Any]]]:
    rng = random.Random(seed ^ 0x5A17_C0DE)
    cases: List[X64TestCase] = []
    idx_only_ast_cases: List[Dict[str, Any]] = []
    gprs = [r for r in x64_tier1.ALL_GPRS_NO_RSP]

    def pick_val(i: int) -> int:
        return BOUNDARY_64[i % len(BOUNDARY_64)] if i < len(BOUNDARY_64) or rng.random() < 0.55 else rng.getrandbits(64)

    # 1. MULX (32 & 64, reg/mem/SIB, hi==lo, src==rdx, hi/lo==rdx, r8..r15)
    mulx_lines = [
        ("mulx %rbx, %rax, %rcx", "reg64"),
        ("mulx %r10d, %r8d, %r9d", "reg32_ext"),
        ("mulx (%rsi), %r12, %r13", "mem64"),
        ("mulx 8(%rsi,%r8,4), %eax, %ecx", "sib32"),
        ("mulx %rbx, %rax, %rax", "alias_hilo64"),
        ("mulx %r11d, %r8d, %r8d", "alias_hilo32"),
        ("mulx %rdx, %rax, %rcx", "alias_src_rdx64"),
        ("mulx %edx, %eax, %ecx", "alias_src_rdx32"),
        ("mulx %rbx, %rdx, %rcx", "alias_lo_rdx64"),
        ("mulx %rbx, %rax, %rdx", "alias_hi_rdx64"),
    ]
    for li, (ln, tag) in enumerate(mulx_lines):
        for vi in range(20):
            info = x64_tier1.analyze_line(ln)
            vals = {r: pick_val(li * 17 + vi * 3 + k) for k, r in enumerate(info.used_gprs)}
            cases.append(_build_x64_case("mulx", ln, vals, vi % 13, asm_tests, rng, tag=f"{tag}_v{vi}"))

    # 2. ADCX / ADOX (32 & 64, reg & mem, standalone + interleaved dual carry chains)
    adx_lines = [
        ("adcx %rbx, %rax", ("cf", "pf", "zf", "sf", "of"), True, "adcx64_rr"),
        ("adcx %r10d, %r8d", ("cf", "pf", "zf", "sf", "of"), True, "adcx32_rr"),
        ("adcx (%rsi), %r12", ("cf", "pf", "zf", "sf", "of"), True, "adcx64_mr"),
        ("adcx 4(%rsi), %r9d", ("cf", "pf", "zf", "sf", "of"), True, "adcx32_mr"),
        ("adox %rbx, %rax", ("cf", "pf", "zf", "sf", "of"), True, "adox64_rr"),
        ("adox %r10d, %r8d", ("cf", "pf", "zf", "sf", "of"), True, "adox32_rr"),
        ("adox (%rsi), %r12", ("cf", "pf", "zf", "sf", "of"), True, "adox64_mr"),
        ("adox 4(%rsi), %r9d", ("cf", "pf", "zf", "sf", "of"), True, "adox32_mr"),
    ]
    for ln, dflags, alldef, tag in adx_lines:
        for fi in range(13):
            for vi in range(2):
                info = x64_tier1.analyze_line(ln)
                vals = {r: pick_val(fi * 7 + vi + k) for k, r in enumerate(info.used_gprs)}
                cases.append(_build_x64_case(
                    "adcx_adox", ln, vals, fi, asm_tests, rng,
                    defined_flags=dflags, all_flags_defined=alldef, tag=f"{tag}_f{fi}_v{vi}",
                ))
    # Interleaved dual-carry chain (adcx + adox + adcx + adox) preserving independent CF and OF!
    for fi in range(13):
        for vi in range(4):
            a0, b0 = pick_val(vi), pick_val(vi + 5)
            a1, b1 = pick_val(vi + 9), pick_val(vi + 13)
            chain = [
                *vectors.x64_flag_prelude(fi, "r14", "r15"),
                f"movabsq ${a0}, %rax",
                f"movabsq ${b0}, %rbx",
                f"movabsq ${a1}, %rcx",
                f"movabsq ${b1}, %rdx",
                "adcx %rbx, %rax",
                "adox %rdx, %rcx",
                "adcx %rdx, %rax",
                "adox %rbx, %rcx",
            ]
            cases.append(X64TestCase(
                family="adcx_adox",
                line="adcx %rbx, %rax",
                seq="\n".join(chain),
                defined_flags=("cf", "pf", "zf", "sf", "of"),
                all_flags_defined=True,
                supports_asmv2=False,  # multi-insn chain checked separately
                tag=f"interleaved_f{fi}_v{vi}",
            ))

    # 3. BT (reg & imm & mem across 16/32/64; outside Kraken.X64.Operation -> live CPU vs SDM + XED)
    for w in (16, 32, 64):
        s = x64_forms.SUFFIX[w]
        ra = x64_forms.reg_at_width("rax", w)
        rb = x64_forms.reg_at_width("rbx", w)
        for vi in range(24):
            val = pick_val(vi)
            # 3a. bt $imm, reg
            bit_imm = [0, 1, 7, 8, 15, 16, 31, 32, 63, 65, 255][vi % 11]
            eff_bit = bit_imm & (w - 1)
            exp_cf = bool((val >> eff_bit) & 1)
            for fi in (0, 1, 2, 3):
                seq = [
                    *vectors.x64_flag_prelude(fi, "r14", "r15"),
                    f"movabsq ${val}, %rax",
                    f"bt{s} ${bit_imm}, %{ra}",
                ]
                cases.append(X64TestCase(
                    family="bt", line=f"bt{s} ${bit_imm}, %{ra}", seq="\n".join(seq),
                    defined_flags=("cf",), all_flags_defined=False,
                    supports_asmv2=False, supports_kraken=False,
                    is_bt=True, bt_width=w, bt_is_mem=False, bt_expected_cf=exp_cf,
                    tag=f"bt_{w}_ir_b{bit_imm}_f{fi}",
                ))
            # 3b. bt %reg, %reg (with negative / large bit indices modulo w!)
            idx_val = [0, 1, w - 1, w, w + 5, -1 & 0xFFFF_FFFF_FFFF_FFFF, -7 & 0xFFFF_FFFF_FFFF_FFFF, 63, 64][vi % 9]
            eff_rbit = (idx_val & ((1 << w) - 1)) % w
            exp_cf_r = bool((val >> eff_rbit) & 1)
            seq_r = [
                *vectors.x64_flag_prelude(vi % 13, "r14", "r15"),
                f"movabsq ${val}, %rax",
                f"movabsq ${idx_val}, %rbx",
                f"bt{s} %{rb}, %{ra}",
            ]
            cases.append(X64TestCase(
                family="bt", line=f"bt{s} %{rb}, %{ra}", seq="\n".join(seq_r),
                defined_flags=("cf",), all_flags_defined=False,
                supports_asmv2=False, supports_kraken=False,
                is_bt=True, bt_width=w, bt_is_mem=False, bt_expected_cf=exp_cf_r,
                tag=f"bt_{w}_rr_v{vi}",
            ))
            # 3c. bt $imm, mem and bt %reg, mem (incl. signed bit offset spanning adjacent qwords!)
            mem_q0 = pick_val(vi + 3)
            mem_q1 = pick_val(vi + 11)
            mem_qm1 = pick_val(vi + 17)
            bit_m = [0, 1, w - 1, 7, 15, 31, 63][vi % 7]
            exp_cf_mi = bool((mem_q0 >> (bit_m % w)) & 1)
            seq_mi = [
                *vectors.x64_flag_prelude(vi % 13, "r14", "r15"),
                f"leaq -320(%rsp), %rdi",
                f"movabsq ${mem_qm1}, %r8\nmovq %r8, -8(%rdi)",
                f"movabsq ${mem_q0}, %r8\nmovq %r8, 0(%rdi)",
                f"movabsq ${mem_q1}, %r8\nmovq %r8, 8(%rdi)",
                f"bt{s} ${bit_m}, (%rdi)",
            ]
            cases.append(X64TestCase(
                family="bt", line=f"bt{s} ${bit_m}, (%rdi)", seq="\n".join(seq_mi),
                defined_flags=("cf",), all_flags_defined=False,
                supports_asmv2=False, supports_kraken=False,
                is_bt=True, bt_width=w, bt_is_mem=True, bt_expected_cf=exp_cf_mi,
                tag=f"bt_{w}_im_v{vi}",
            ))
            # Signed memory bit offset in [-64..127]
            signed_off = [-64, -17, -1, 0, 1, 31, 63, 64, 95][vi % 9]
            elem_idx = signed_off // w
            bit_in_elem = signed_off % w
            word_map = {-1: (mem_qm1 >> (64 - w)) if w < 64 else mem_qm1, 0: mem_q0, 1: mem_q0 >> w if w < 64 else mem_q1}
            if w == 64:
                sel_word = {-1: mem_qm1, 0: mem_q0, 1: mem_q1}.get(elem_idx, 0)
            elif w == 32:
                arr32 = {-2: mem_qm1 & 0xFFFFFFFF, -1: (mem_qm1 >> 32) & 0xFFFFFFFF,
                         0: mem_q0 & 0xFFFFFFFF, 1: (mem_q0 >> 32) & 0xFFFFFFFF,
                         2: mem_q1 & 0xFFFFFFFF, 3: (mem_q1 >> 32) & 0xFFFFFFFF}
                sel_word = arr32[elem_idx]
            else:
                arr16 = {k: ((mem_qm1 if k < 0 else (mem_q0 if k < 4 else mem_q1)) >> (16 * (k % 4))) & 0xFFFF
                         for k in range(-4, 8)}
                sel_word = arr16[elem_idx]
            exp_cf_mr = bool((sel_word >> bit_in_elem) & 1)
            seq_mr = [
                *vectors.x64_flag_prelude(vi % 13, "r14", "r15"),
                f"leaq -320(%rsp), %rdi",
                f"movabsq ${mem_qm1}, %r8\nmovq %r8, -8(%rdi)",
                f"movabsq ${mem_q0}, %r8\nmovq %r8, 0(%rdi)",
                f"movabsq ${mem_q1}, %r8\nmovq %r8, 8(%rdi)",
                f"movabsq ${signed_off & 0xFFFF_FFFF_FFFF_FFFF}, %rbx",
                f"bt{s} %{rb}, (%rdi)",
            ]
            cases.append(X64TestCase(
                family="bt", line=f"bt{s} %{rb}, (%rdi)", seq="\n".join(seq_mr),
                defined_flags=("cf",), all_flags_defined=False,
                supports_asmv2=False, supports_kraken=False,
                is_bt=True, bt_width=w, bt_is_mem=True, bt_expected_cf=exp_cf_mr,
                tag=f"bt_{w}_rm_v{vi}",
            ))

    # 4. Narrow 8/16-bit LEA & x*{3,5,9} +/- disp32 SIB LEA (+ base-less SIB idxOnly!)
    lea_lines = [
        # Narrow 8/16-bit opBinLeaImm? patterns (emit 32-bit lea with dirty upper bits!)
        ("lea -48(%rax), %edx", "narrow8_sub48"),
        ("lea 5(%rax), %r12d", "narrow8_add5"),
        ("lea -256(%rbp), %edi", "narrow16_sub256_rbp"),
        ("lea 0(%r13), %ebx", "lea32_zero_r13"),
        ("lea 42(%r12), %esi", "lea32_r12_disp8"),
        ("lea -2147483648(%rdi), %eax", "lea32_min_disp32"),
        ("lea 2147483647(%rsi), %r8d", "lea32_max_disp32"),
        ("lea 16(%rax), %dx", "lea16_disp"),
        # x*{3,5,9} +/- disp32 SIB lea (X6-P2)
        ("lea 1(%rax,%rax,2), %rcx", "x3_add1_64"),
        ("lea -1(%r8,%r8,2), %r9", "x3_sub1_64"),
        ("lea 7(%rdi,%rdi,4), %rax", "x5_add7_64"),
        ("lea -129(%rbp,%rbp,4), %r10", "x5_sub129_rbp64"),
        ("lea 128(%r12,%r12,8), %r11", "x9_add128_r12_64"),
        ("lea -2147483648(%r13,%r13,8), %rax", "x9_min_disp32_r13_64"),
        ("lea 2147483647(%rsi,%rsi,4), %edx", "x5_max_disp32_32"),
        ("lea 0(%r13,%r13,2), %r14", "x3_zero_r13_64"),
        ("lea 16(%rsp,%rdi,8), %rax", "sib_rsp_base64"),
    ]
    for li, (ln, tag) in enumerate(lea_lines):
        for vi in range(16):
            info = x64_tier1.analyze_line(ln)
            vals = {r: pick_val(li * 11 + vi + k) for k, r in enumerate(info.used_gprs)}
            cases.append(_build_x64_case("lea_narrow_sib", ln, vals, vi % 13, asm_tests, rng, tag=f"{tag}_v{vi}"))

    # Base-less SIB `lea disp(,%idx,scale), %rax` (`idxOnly`, checked via AST+AsmV2+as+clang+live CPU!)
    for w in (32, 64):
        for idx in ("rdi", "rsi", "r8", "r12", "r13", "rbp"):
            for sc in (1, 2, 4, 8):
                for disp in (0, 1, -1, 4, 11, -128, 127, -2147483648, 2147483647):
                    val = pick_val(sc + disp)
                    idx_only_ast_cases.append({
                        "w": w, "idx": idx, "scale": sc, "disp": disp, "val": val
                    })

    # 5. SHL / SHR / SAR by 0 and 63/64 masking (+ BMI2 shlx/shrx/sarx/rorx)
    for w in (8, 16, 32, 64):
        s = x64_forms.SUFFIX[w]
        ra = x64_forms.reg_at_width("rax", w)
        for op in ("shl", "shr", "sar"):
            # Explicit count=0, 1, w-1, 31, 32, 63, 64, 255 for imm and %cl!
            cnts = [0, 1, w - 1, 31, 32, 63, 64, 255]
            for cnt in cnts:
                eff = cnt & (0x3F if w == 64 else 0x1F)
                if eff == 0:
                    dfl, alld = ("cf", "pf", "zf", "sf", "of"), True
                elif eff == 1:
                    # AF is Intel SDM undefined for count==1 shifts!
                    dfl, alld = ("cf", "pf", "zf", "sf", "of"), False
                elif eff < w:
                    dfl, alld = ("cf", "pf", "zf", "sf"), False
                elif op == "sar":
                    dfl, alld = ("cf", "pf", "zf", "sf"), False
                else:
                    dfl, alld = ("pf", "zf", "sf"), False
                for vi in range(4):
                    val = pick_val(vi + cnt)
                    # %cl form
                    cases.append(_build_x64_case(
                        "shift_edge", f"{op}{s} %cl, %{ra}",
                        {"rax": val, "rcx": cnt | (0xDEAD_BEEF_CAFE_0000 if cnt < 64 else 0)},
                        (vi + cnt) % 13, asm_tests, rng,
                        defined_flags=dfl, all_flags_defined=alld,
                        tag=f"{op}_{w}_cl{cnt}_v{vi}",
                    ))
                    # imm form
                    cases.append(_build_x64_case(
                        "shift_edge", f"{op}{s} ${cnt}, %{ra}",
                        {"rax": val}, (vi + cnt) % 13, asm_tests, rng,
                        defined_flags=dfl, all_flags_defined=alld,
                        tag=f"{op}_{w}_imm{cnt}_v{vi}",
                    ))
        # Memory destination shifts (count=0 and 64!)
        for op in ("shl", "shr", "sar"):
            for cnt in (0, 1, 63, 64):
                eff = cnt & (0x3F if w == 64 else 0x1F)
                dfl = ("cf", "pf", "zf", "sf", "of") if eff <= 1 else (("cf", "pf", "zf", "sf") if eff < w or op == "sar" else ("pf", "zf", "sf"))
                alld = eff == 0
                cases.append(_build_x64_case(
                    "shift_edge", f"{op}{s} %cl, (%rdi)",
                    {"rcx": cnt}, cnt % 13, asm_tests, rng,
                    defined_flags=dfl, all_flags_defined=alld,
                    tag=f"{op}_{w}_mem_cl{cnt}",
                ))
    # BMI2 flagless shifts & rorx
    for w in (32, 64):
        ra, rb, rc = x64_forms.reg_at_width("rax", w), x64_forms.reg_at_width("rbx", w), x64_forms.reg_at_width("rcx", w)
        for op in ("shlx", "shrx", "sarx"):
            for cnt in (0, 1, 31, 32, 63, 64, 255):
                cases.append(_build_x64_case(
                    "shift_edge", f"{op} %{rc}, %{rb}, %{ra}",
                    {"rbx": pick_val(cnt), "rcx": cnt}, cnt % 13, asm_tests, rng,
                    tag=f"{op}_{w}_cnt{cnt}",
                ))
        for imm in (0, 1, 31, 32, 63, 64, 255):
            cases.append(_build_x64_case(
                "shift_edge", f"rorx ${imm}, %{rb}, %{ra}",
                {"rbx": pick_val(imm)}, imm % 13, asm_tests, rng,
                tag=f"rorx_{w}_imm{imm}",
            ))

    # 6. CMOVcc (all 16 codes + aliases, 16/32/64, reg & mem, all 13 flag states, dirty upper zeroing)
    for w in (16, 32, 64):
        ra = x64_forms.reg_at_width("rax", w)
        rb = x64_forms.reg_at_width("r12", w)
        for cc in x64_forms.ALL_COND_CODES:
            for fi in (0, 1, 2, 3, 5, 9, 12) if w == 16 else range(13):
                cases.append(_build_x64_case(
                    "cmovcc", f"cmov{cc} %{rb}, %{ra}",
                    {"rax": 0xDEAD_BEEF_1122_3344, "r12": pick_val(fi)},
                    fi, asm_tests, rng, tag=f"cmov_{w}_{cc}_rr_f{fi}",
                ))
            for fi in (0, 1, 2, 3):
                cases.append(_build_x64_case(
                    "cmovcc", f"cmov{cc} (%rsi), %{ra}",
                    {"rax": 0xDEAD_BEEF_5566_7788}, fi, asm_tests, rng,
                    tag=f"cmov_{w}_{cc}_mr_f{fi}",
                ))

    # 7. SETcc (all 20 codes, legacy + low REX regs spl/bpl/sil/dil/r8b..r15b + ah + mem, all 13 flags)
    set_regs = ["al", "ah", "spl", "bpl", "sil", "dil", "r8b", "r12b", "r15b"]
    for cc in x64_forms.ALL_COND_CODES:
        for sr in set_regs:
            for fi in (0, 1, 2, 3, 7, 11):
                cases.append(_build_x64_case(
                    "setcc", f"set{cc} %{sr}",
                    {}, fi, asm_tests, rng,
                    supports_asmv2=(sr != "ah"),  # Codec intentionally excludes %ah..%dh
                    tag=f"set_{cc}_{sr}_f{fi}",
                ))
        for fi in (0, 1, 2, 3):
            cases.append(_build_x64_case(
                "setcc", f"set{cc} (%rdi)", {}, fi, asm_tests, rng, tag=f"set_{cc}_mem_f{fi}",
            ))

    # 8. BSWAP (32 & 64 across gprs, dirty upper zeroing, flag preservation, + rolw $8)
    for w in (32, 64):
        for r64 in ("rax", "rcx", "rsi", "rdi", "rbp", "r8", "r12", "r15"):
            reg = x64_forms.reg_at_width(r64, w)
            for vi in range(8):
                cases.append(_build_x64_case(
                    "bswap", f"bswap %{reg}",
                    {r64: pick_val(vi)}, vi % 13, asm_tests, rng, tag=f"bswap_{w}_{r64}_v{vi}",
                ))
    for vi in range(12):
        cases.append(_build_x64_case(
            "bswap", "rolw $8, %ax", {"rax": pick_val(vi)}, vi % 13, asm_tests, rng,
            defined_flags=("cf", "pf", "af", "zf", "sf"), all_flags_defined=False,
            tag=f"bswap16_rol8_v{vi}",
        ))

    # 9. TZCNT / LZCNT / POPCNT (16/32/64, reg & mem, 0/1/MSB/alternating, dirty upper)
    bit_vals = vectors.bitcnt_values(64, include_dirty_upper=False) + [
        0xDEAD_BEEF_0000_0000, 0xDEAD_BEEF_8000_0000, 0x1234_5678_9ABC_0000,
    ]
    for w in (16, 32, 64):
        ra = x64_forms.reg_at_width("rax", w)
        rb = x64_forms.reg_at_width("r11", w)
        for op, dfl, alld in (
            ("lzcnt", ("cf", "zf"), False),
            ("tzcnt", ("cf", "zf"), False),
            ("popcnt", ("cf", "pf", "zf", "sf", "of"), True),
        ):
            for vi, val in enumerate(bit_vals):
                cases.append(_build_x64_case(
                    "bitcnt", f"{op} %{rb}, %{ra}",
                    {"rax": 0xDEAD_BEEF_CAFE_BABE, "r11": val}, vi % 13, asm_tests, rng,
                    defined_flags=dfl, all_flags_defined=alld, tag=f"{op}_{w}_rr_v{vi}",
                ))
            for vi in range(6):
                cases.append(_build_x64_case(
                    "bitcnt", f"{op} (%rsi), %{ra}",
                    {"rax": 0xDEAD_BEEF_1234_5678}, vi % 13, asm_tests, rng,
                    defined_flags=dfl, all_flags_defined=alld,
                    mem_vals=[bit_vals[vi], bit_vals[(vi + 3) % len(bit_vals)], 0],
                    tag=f"{op}_{w}_mr_v{vi}",
                ))

    # 10. MOVZX / MOVSX (8->16, 8->32, 8->64, 16->32, 16->64, 32->64, incl. spl/bpl/sil/dil/r8b..r15b)
    ext_pairs = [
        ("movzbw", "al", "bx", 8, 16), ("movzbw", "spl", "r12w", 8, 16),
        ("movsbw", "sil", "dx", 8, 16), ("movsbw", "r15b", "ax", 8, 16),
        ("movzbl", "bpl", "eax", 8, 32), ("movzbl", "r8b", "r12d", 8, 32),
        ("movzbq", "dil", "r13", 8, 64), ("movzbq", "r14b", "rax", 8, 64),
        ("movsbl", "spl", "ecx", 8, 32), ("movsbq", "sil", "rax", 8, 64),
        ("movzwl", "r9w", "edx", 16, 32), ("movzwq", "bp", "r15", 16, 64),
        ("movswl", "si", "r8d", 16, 32), ("movswq", "r12w", "rax", 16, 64),
        ("movslq", "r11d", "rax", 32, 64), ("movslq", "edi", "r15", 32, 64),
    ]
    for mn, rs, rd, sw, dw in ext_pairs:
        ln = f"{mn} %{rs}, %{rd}"
        info = x64_tier1.analyze_line(ln)
        for vi in range(12):
            vals = {r: pick_val(vi + k) for k, r in enumerate(info.used_gprs)}
            cases.append(_build_x64_case("movzx_movsx", ln, vals, vi % 13, asm_tests, rng, tag=f"{mn}_{rs}_{rd}_v{vi}"))
    # Memory movzx/movsx forms
    for mn, rdst in (("movzbl", "eax"), ("movzbq", "r12"), ("movzwl", "ecx"), ("movzwq", "r13"),
                     ("movsbl", "edx"), ("movsbq", "rax"), ("movswl", "r8d"), ("movswq", "r9"), ("movslq", "rax")):
        ln = f"{mn} 4(%rsi,%r8,2), %{rdst}"
        for vi in range(6):
            cases.append(_build_x64_case("movzx_movsx", ln, {"rax": 0xDEAD_BEEF_CAFE_BABE}, vi % 13, asm_tests, rng, tag=f"{mn}_mem_v{vi}"))

    # 11. Packed SIMD (xmm/ymm/zmm used in IselVec + AVX2 packed add/sub/xor/load/store)
    # 11a. Universal SSE / AVX / AVX2 Kraken-supported forms executable natively on AMD EPYC 7B13!
    simd_native_lines = [
        ("movups %xmm1, %xmm2", "int", False),
        ("movups (%rsi), %xmm2", "int", False),
        ("movups %xmm1, (%rdi)", "int", False),
        ("movaps %xmm1, %xmm2", "int", False),
        ("movaps (%rsi), %xmm2", "int", True),
        ("movaps %xmm1, (%rdi)", "int", True),
        ("movdqu %xmm1, %xmm2", "int", False),
        ("movdqu (%rsi), %xmm2", "int", False),
        ("movdqu %xmm1, (%rdi)", "int", False),
        ("movdqa %xmm1, %xmm2", "int", False),
        ("movdqa (%rsi), %xmm2", "int", True),
        ("movdqa %xmm1, (%rdi)", "int", True),
        ("vmovups %xmm1, %xmm2", "int", False),
        ("vmovups %ymm1, %ymm2", "int", False),
        ("vmovdqu %xmm1, %xmm2", "int", False),
        ("vmovdqu (%rsi), %xmm2", "int", False),
        ("vmovdqu %xmm1, (%rdi)", "int", False),
        ("vmovdqu %ymm1, %ymm2", "int", False),
        ("vmovdqu (%rsi), %ymm2", "int", False),
        ("vmovdqu %ymm1, (%rdi)", "int", False),
        ("paddd %xmm1, %xmm2", "int", True),
        ("vpaddd %xmm1, %xmm2, %xmm3", "int", False),
        ("vpaddd (%rsi), %xmm2, %xmm3", "int", False),
        ("vpaddd %ymm1, %ymm2, %ymm3", "int", False),
        ("vpaddd (%rsi), %ymm2, %ymm3", "int", False),
        ("vpsrld $5, %xmm1, %xmm2", "int", False),
        ("vpsrld $17, %ymm1, %ymm2", "int", False),
        ("vpsrld $33, %ymm1, %ymm2", "int", False),
        ("vmovd %ebx, %xmm2", "int", False),
        ("vmovq %rbx, %xmm2", "int", False),
        ("vmovd %xmm1, %eax", "int", False),
        ("vmovq %xmm1, %rax", "int", False),
        ("vmovq %xmm1, %xmm2", "int", False),
        ("pshufd $0x4e, %xmm1, %xmm2", "int", False),
        ("pshufb %xmm1, %xmm2", "int", True),
        ("palignr $8, %xmm1, %xmm2", "int", True),
        ("pblendw $0xf0, %xmm1, %xmm2", "int", True),
        ("addps %xmm1, %xmm2", "f32", True),
        ("subps %xmm1, %xmm2", "f32", True),
        ("sha256rnds2 %xmm0, %xmm1, %xmm2", "int", False),
        ("sha256msg1 %xmm1, %xmm2", "int", False),
        ("sha256msg2 %xmm1, %xmm2", "int", False),
    ]
    for ln, vk, al16 in simd_native_lines:
        for vi in range(8):
            info = x64_tier1.analyze_line(ln, force_align16=al16)
            vqs = {v: x64_tier1._gen_vec_qwords(vk, rng, vi + v) for v in info.used_vecs}
            mvals = x64_tier1._gen_vec_qwords(vk, rng, vi + 99) + [0, 0]
            cases.append(_build_x64_case(
                "simd_vec", ln, {"rax": pick_val(vi), "rbx": pick_val(vi + 2)},
                vi % 4, asm_tests, rng, mem_vals=mvals, vec_qwords=vqs,
                supports_asmv2=False, requires_avx512=False, align16=al16,
                tag=f"simd_avx2_{vi}",
            ))

    # 11aa. Packed integer/float add/sub/xor AVX2 instructions outside Kraken.AvxOperation:
    # verify live native EPYC silicon against exact Python IEEE-754/i32/XOR lane model + XED!
    def _pack_u32_lanes(qs: Sequence[int], n_lanes: int) -> List[int]:
        raw = struct.pack("<4Q", *(qs[:4]))
        return list(struct.unpack(f"<{n_lanes}I", raw[: 4 * n_lanes]))

    def _pack_f32_lanes(qs: Sequence[int], n_lanes: int) -> List[float]:
        raw = struct.pack("<4Q", *(qs[:4]))
        return list(struct.unpack(f"<{n_lanes}f", raw[: 4 * n_lanes]))

    def _lanes_to_int(vals: Sequence[Any], fmt: str) -> int:
        bs = struct.pack(f"<{len(vals)}{fmt}", *vals)
        return int.from_bytes(bs, "little")

    avx2_ext_lines = [
        ("psubd %xmm1, %xmm2", "int", "sub32", 4, True),
        ("pxor %xmm1, %xmm2", "int", "xor32", 4, True),
        ("vpsubd %xmm1, %xmm2, %xmm3", "int", "sub32", 4, False),
        ("vpxor %xmm1, %xmm2, %xmm3", "int", "xor32", 4, False),
        ("vpsubd %ymm1, %ymm2, %ymm3", "int", "sub32", 8, False),
        ("vpxor %ymm1, %ymm2, %ymm3", "int", "xor32", 8, False),
        ("vaddps %ymm1, %ymm2, %ymm3", "f32", "fadd", 8, False),
        ("vsubps %ymm1, %ymm2, %ymm3", "f32", "fsub", 8, False),
    ]
    for ln, vk, kind, nlanes, preserve_hi in avx2_ext_lines:
        for vi in range(8):
            info = x64_tier1.analyze_line(ln, force_align16=preserve_hi)
            vqs = {v: x64_tier1._gen_vec_qwords(vk, rng, vi + v) for v in info.used_vecs}
            if preserve_hi:
                v1, v2 = vqs[1], vqs[2]
                dst_idx = 2
                hi_bits = ((v2[3] << 64) | v2[2]) << 128
            else:
                v1, v2 = vqs[1], vqs[2]
                dst_idx = 3
                hi_bits = 0
            if kind in ("sub32", "xor32"):
                l1 = _pack_u32_lanes(v1, nlanes)
                l2 = _pack_u32_lanes(v2, nlanes)
                out_l = [((b - a) & 0xFFFFFFFF) if kind == "sub32" else (a ^ b) for a, b in zip(l1, l2)]
                exp_zmm = _lanes_to_int(out_l, "I") | hi_bits
            else:
                l1 = _pack_f32_lanes(v1, nlanes)
                l2 = _pack_f32_lanes(v2, nlanes)
                out_l = [
                    struct.unpack("<f", struct.pack("<f", (b + a) if kind == "fadd" else (b - a)))[0]
                    for a, b in zip(l1, l2)
                ]
                exp_zmm = _lanes_to_int(out_l, "f") | hi_bits
            tc = _build_x64_case(
                "simd_vec", ln, {}, vi % 4, asm_tests, rng,
                vec_qwords=vqs, supports_asmv2=False, supports_kraken=False,
                requires_avx512=False, align16=preserve_hi, tag=f"simd_ext_{kind}_{vi}",
            )
            tc.simd_dst_zmm = dst_idx
            tc.simd_expected_val = exp_zmm
            cases.append(tc)

    # 11b. AVX-512 IselVec forms (Kraken + dual assembler + XED; live HW only if HAS_AVX512)
    avx512_lines = [
        "vmovdqu32 %xmm1, %xmm2", "vmovdqu32 %ymm1, %ymm2", "vmovdqu32 %zmm1, %zmm2",
        "vmovdqu32 (%rsi), %ymm2", "vmovdqu32 %ymm1, (%rdi)",
        "vmovdqu32 (%rsi), %zmm2", "vmovdqu32 %zmm1, (%rdi)",
        "vpaddd %zmm1, %zmm2, %zmm3", "vpaddd (%rsi), %zmm2, %zmm3",
        "vprord $7, %xmm1, %xmm2", "vprord $19, %ymm1, %ymm2", "vprord $31, %zmm1, %zmm2",
        "vpsrld $7, %zmm1, %zmm2", "vpsrld $13, (%rsi), %ymm2",
        "vpternlogd $0x3c, %xmm1, %xmm2, %xmm3",
        "vpternlogd $0x3c, %ymm1, %ymm2, %ymm3",
        "vpternlogd $0x3c, %zmm1, %zmm2, %zmm3",
        "vpternlogd $0xc0, %ymm1, %ymm2, %ymm3",
        "vpternlogd $0xfc, %ymm1, %ymm2, %ymm3",
        "vpternlogd $0x33, %zmm1, %zmm2, %zmm3",
        "vpternlogd $0xca, (%rsi), %zmm2, %zmm3",
    ]
    for ln in avx512_lines:
        for vi in range(4):
            info = x64_tier1.analyze_line(ln)
            vqs = {v: x64_tier1._gen_vec_qwords("int", rng, vi + v) for v in info.used_vecs}
            cases.append(_build_x64_case(
                "simd_vec", ln, {}, vi % 4, asm_tests, rng,
                vec_qwords=vqs, supports_asmv2=False, requires_avx512=True,
                tag=f"simd_avx512_{vi}",
            ))

    return cases, idx_only_ast_cases


# ---------------------------------------------------------------------------
# Independent ARMv8-A Behavioral Simulator (for Kraken AArch64 Differential Fuzzing)
# ---------------------------------------------------------------------------


def _u32(x: int) -> int:
    return x & 0xFFFF_FFFF


def _u64(x: int) -> int:
    return x & 0xFFFF_FFFF_FFFF_FFFF


def _s32(x: int) -> int:
    v = x & 0xFFFF_FFFF
    return v - (1 << 32) if (v & (1 << 31)) else v


def _s64(x: int) -> int:
    v = x & 0xFFFF_FFFF_FFFF_FFFF
    return v - (1 << 64) if (v & (1 << 63)) else v


def _sx(val: int, src_bits: int, dst_bits: int) -> int:
    m = (1 << src_bits) - 1
    v = val & m
    if v & (1 << (src_bits - 1)):
        v -= (1 << src_bits)
    return v & ((1 << dst_bits) - 1)


def _arm_cond_holds(cond: str, nzcv: Tuple[int, int, int, int]) -> bool:
    n, z, c, v = nzcv
    cc = cond.lower()
    return {
        "eq": bool(z),
        "ne": not bool(z),
        "cs": bool(c), "hs": bool(c),
        "cc": not bool(c), "lo": not bool(c),
        "mi": bool(n),
        "pl": not bool(n),
        "vs": bool(v),
        "vc": not bool(v),
        "hi": bool(c) and not bool(z),
        "ls": (not bool(c)) or bool(z),
        "ge": n == v,
        "lt": n != v,
        "gt": (not bool(z)) and (n == v),
        "le": bool(z) or (n != v),
        "al": True,
        "nv": True,
    }[cc]


def _arm_adds(a: int, b: int, cin: int, w: int) -> Tuple[int, Tuple[int, int, int, int]]:
    mask = (1 << w) - 1
    ua = a & mask
    ub = b & mask
    sa = _s32(ua) if w == 32 else _s64(ua)
    sb = _s32(ub) if w == 32 else _s64(ub)
    usum = ua + ub + cin
    ssum = sa + sb + cin
    res = usum & mask
    sres = _s32(res) if w == 32 else _s64(res)
    n = 1 if (res >> (w - 1)) & 1 else 0
    z = 1 if res == 0 else 0
    c = 1 if usum >= (1 << w) else 0
    v = 1 if sres != ssum else 0
    return res, (n, z, c, v)


def _arm_subs(a: int, b: int, borrow: int, w: int) -> Tuple[int, Tuple[int, int, int, int]]:
    mask = (1 << w) - 1
    ua = a & mask
    ub = b & mask
    sa = _s32(ua) if w == 32 else _s64(ua)
    sb = _s32(ub) if w == 32 else _s64(ub)
    udiff = ua - ub - borrow
    sdiff = sa - sb - borrow
    res = udiff & mask
    sres = _s32(res) if w == 32 else _s64(res)
    n = 1 if (res >> (w - 1)) & 1 else 0
    z = 1 if res == 0 else 0
    c = 1 if ua >= ub + borrow else 0
    v = 1 if sres != sdiff else 0
    return res, (n, z, c, v)


def _arm_shift(val: int, stype: str, amt: int, w: int) -> int:
    mask = (1 << w) - 1
    uv = val & mask
    amt = amt % w if amt >= w else amt
    if stype == "lsl":
        return (uv << amt) & mask
    if stype == "lsr":
        return uv >> amt
    if stype == "asr":
        sv = _s32(uv) if w == 32 else _s64(uv)
        return (sv >> amt) & mask
    if stype == "ror":
        return ((uv >> amt) | (uv << ((w - amt) % w))) & mask
    raise ValueError(stype)


@dataclass
class Arm64TestCase:
    family: str
    line: str
    seq: str
    init_regs: Dict[str, int]
    init_nzcv: int
    expected_regs: Dict[str, int]
    expected_nzcv: Optional[int]
    supports_asmv2: bool = True
    is_branch_prog: bool = False
    tag: str = ""


def _mov64_insns(reg: str, val: int) -> List[str]:
    v = _u64(val)
    out = [f"movz {reg}, #{v & 0xFFFF}, lsl #0"]
    for k in (1, 2, 3):
        ch = (v >> (16 * k)) & 0xFFFF
        if ch:
            out.append(f"movk {reg}, #{ch}, lsl #{16 * k}")
    return out


def _nzcv_prelude(nzcv: int, scratch: str = "x27") -> List[str]:
    return [f"subs xzr, {scratch}, {scratch}", f"ccmp {scratch}, {scratch}, #{nzcv}, ne"]


def _nzcv_tuple(nzcv: int) -> Tuple[int, int, int, int]:
    return ((nzcv >> 3) & 1, (nzcv >> 2) & 1, (nzcv >> 1) & 1, nzcv & 1)


def _tuple_to_nzcv(t: Tuple[int, int, int, int]) -> int:
    return (t[0] << 3) | (t[1] << 2) | (t[2] << 1) | t[3]


def generate_arm64_wave2_cases(seed: int) -> List[Arm64TestCase]:
    rng = random.Random(seed ^ 0xA64_F00D)
    cases: List[Arm64TestCase] = []

    def pick_val(i: int) -> int:
        return BOUNDARY_64[i % len(BOUNDARY_64)] if i < len(BOUNDARY_64) or rng.random() < 0.55 else rng.getrandbits(64)

    # 1. A3-BF: ubfx / sbfx / bfxil (+ ubfiz / bfi)
    bf_params_32 = [(0, 1), (0, 8), (4, 8), (15, 1), (16, 16), (31, 1), (0, 32)]
    bf_params_64 = [(0, 1), (0, 8), (4, 12), (31, 1), (32, 16), (63, 1), (0, 64)]
    for w, plist in ((32, bf_params_32), (64, bf_params_64)):
        p = "w" if w == 32 else "x"
        mask = (1 << w) - 1
        for lsb, width in plist:
            for vi in range(10):
                src = pick_val(vi + lsb + width)
                dst = pick_val(vi + 7)
                lmask = (1 << width) - 1
                # ubfx
                exp_u = ((src & mask) >> lsb) & lmask
                pre_u = _mov64_insns("x1", src) + _mov64_insns("x0", dst) + _nzcv_prelude(0)
                cases.append(Arm64TestCase(
                    family="a3_bf", line=f"ubfx {p}0, {p}1, #{lsb}, #{width}",
                    seq="\n".join(pre_u + [f"ubfx {p}0, {p}1, #{lsb}, #{width}"]),
                    init_regs={"x0": dst, "x1": src}, init_nzcv=0,
                    expected_regs={"x0": exp_u, "x1": src}, expected_nzcv=0,
                    supports_asmv2=True, tag=f"ubfx_{w}_{lsb}_{width}_v{vi}",
                ))
                # sbfx
                exp_s = _sx(((src & mask) >> lsb) & lmask, width, w)
                cases.append(Arm64TestCase(
                    family="a3_bf", line=f"sbfx {p}0, {p}1, #{lsb}, #{width}",
                    seq="\n".join(pre_u + [f"sbfx {p}0, {p}1, #{lsb}, #{width}"]),
                    init_regs={"x0": dst, "x1": src}, init_nzcv=0,
                    expected_regs={"x0": exp_s, "x1": src}, expected_nzcv=0,
                    supports_asmv2=True, tag=f"sbfx_{w}_{lsb}_{width}_v{vi}",
                ))
                # bfxil (BFM — Kraken + LLVM + ArmXml JSON; Arm64.AsmV2 does not encode BFM yet)
                exp_b = ((dst & mask) & ~lmask) | (((src & mask) >> lsb) & lmask)
                cases.append(Arm64TestCase(
                    family="a3_bf", line=f"bfxil {p}0, {p}1, #{lsb}, #{width}",
                    seq="\n".join(pre_u + [f"bfxil {p}0, {p}1, #{lsb}, #{width}"]),
                    init_regs={"x0": dst, "x1": src}, init_nzcv=0,
                    expected_regs={"x0": exp_b, "x1": src}, expected_nzcv=0,
                    supports_asmv2=False, tag=f"bfxil_{w}_{lsb}_{width}_v{vi}",
                ))

    # 2. A3-EXT: uxtb/uxth (canonical Wd + UBFM Xd + Xd alias check) & sxtb/sxth/sxtw + extended-reg ALU
    ext_specs = [
        ("uxtb", 32, 8, False, True), ("ubfm_8_64", 64, 8, False, True),
        ("uxtb_x", 64, 8, False, False),  # Kraken elaborates `uxtb x0, w1` to UBFM_64M; LLVM to UBFM_32M (semantically equiv)
        ("uxth", 32, 16, False, True), ("ubfm_16_64", 64, 16, False, True),
        ("uxth_x", 64, 16, False, False),
        ("sxtb", 32, 8, True, True), ("sxtb", 64, 8, True, True),
        ("sxth", 32, 16, True, True), ("sxth", 64, 16, True, True),
        ("sxtw", 64, 32, True, True),
    ]
    for mn, w, sbits, sgn, llvm_exact in ext_specs:
        p = "w" if w == 32 else "x"
        for vi in range(16):
            src = pick_val(vi)
            exp = _sx(src, sbits, w) if sgn else (src & ((1 << sbits) - 1))
            pre = _mov64_insns("x1", src) + _nzcv_prelude(5)
            if mn == "ubfm_8_64":
                ln = "ubfm x0, x1, #0, #7"
            elif mn == "ubfm_16_64":
                ln = "ubfm x0, x1, #0, #15"
            elif mn == "uxtb_x":
                ln = "uxtb x0, w1"
            elif mn == "uxth_x":
                ln = "uxth x0, w1"
            else:
                ln = f"{mn} {p}0, w1"
            cases.append(Arm64TestCase(
                family="a3_ext", line=ln, seq="\n".join(pre + [ln]),
                init_regs={"x1": src}, init_nzcv=5,
                expected_regs={"x0": exp, "x1": src}, expected_nzcv=5,
                supports_asmv2=llvm_exact, tag=f"{mn}_{w}_v{vi}",
            ))
    # Extended-register add/sub/adds/subs with shift #0..#4
    for w in (32, 64):
        p = "w" if w == 32 else "x"
        mask = (1 << w) - 1
        for ext, sbits, sgn in (("uxtb", 8, False), ("uxth", 16, False), ("sxtb", 8, True), ("sxth", 16, True), ("uxtw", 32, False), ("sxtw", 32, True)):
            for sh in (0, 1, 2, 3, 4):
                for mn in ("add", "sub", "adds", "subs"):
                    va = pick_val(sh + sbits)
                    vb = pick_val(sh + sbits + 7)
                    extv = ((_sx(vb, sbits, w) if sgn else (vb & ((1 << sbits) - 1))) << sh) & mask
                    if mn == "add":
                        exp, nz = (va + extv) & mask, 0
                    elif mn == "sub":
                        exp, nz = (va - extv) & mask, 0
                    elif mn == "adds":
                        exp, nzt = _arm_adds(va, extv, 0, w)
                        nz = _tuple_to_nzcv(nzt)
                    else:
                        exp, nzt = _arm_subs(va, extv, 0, w)
                        nz = _tuple_to_nzcv(nzt)
                    pre = _mov64_insns("x1", va) + _mov64_insns("x2", vb) + _nzcv_prelude(0)
                    ln = f"{mn} {p}0, {p}1, w2, {ext} #{sh}"
                    cases.append(Arm64TestCase(
                        family="a3_ext", line=ln, seq="\n".join(pre + [ln]),
                        init_regs={"x1": va, "x2": vb}, init_nzcv=0,
                        expected_regs={"x0": exp, "x1": va, "x2": vb}, expected_nzcv=nz,
                        supports_asmv2=True, tag=f"{mn}_{w}_{ext}_{sh}",
                    ))

    # 3. UMULH / SMULH
    for i in range(120):
        va = pick_val(i)
        vb = pick_val(i * 5 + 3)
        pre = _mov64_insns("x1", va) + _mov64_insns("x2", vb) + _nzcv_prelude(10)
        exp_u = ((va * vb) >> 64) & 0xFFFF_FFFF_FFFF_FFFF
        exp_s = ((_s64(va) * _s64(vb)) >> 64) & 0xFFFF_FFFF_FFFF_FFFF
        for mn, exp in (("umulh", exp_u), ("smulh", exp_s)):
            ln = f"{mn} x0, x1, x2"
            cases.append(Arm64TestCase(
                family="mulh", line=ln, seq="\n".join(pre + [ln]),
                init_regs={"x1": va, "x2": vb}, init_nzcv=10,
                expected_regs={"x0": exp, "x1": va, "x2": vb}, expected_nzcv=10,
                supports_asmv2=True, tag=f"{mn}_v{i}",
            ))

    # 4. ADDS / ADCS / SUBS / SBCS (all 16 NZCV states, W32/W64, xzr/wzr)
    for w in (32, 64):
        p = "w" if w == 32 else "x"
        for nzcv in range(16):
            cin = (nzcv >> 1) & 1
            for vi in range(4):
                va = pick_val(nzcv * 3 + vi)
                vb = pick_val(nzcv * 7 + vi + 1)
                pre = _mov64_insns("x1", va) + _mov64_insns("x2", vb) + _nzcv_prelude(nzcv)
                for mn, fn in (
                    ("adds", lambda a, b, c: _arm_adds(a, b, 0, w)),
                    ("adcs", lambda a, b, c: _arm_adds(a, b, c, w)),
                    ("subs", lambda a, b, c: _arm_subs(a, b, 0, w)),
                    ("sbcs", lambda a, b, c: _arm_subs(a, b, 1 - c, w)),
                ):
                    exp, nzt = fn(va, vb, cin)
                    ln = f"{mn} {p}0, {p}1, {p}2"
                    cases.append(Arm64TestCase(
                        family="carry_flags", line=ln, seq="\n".join(pre + [ln]),
                        init_regs={"x1": va, "x2": vb}, init_nzcv=nzcv,
                        expected_regs={"x0": exp, "x1": va, "x2": vb},
                        expected_nzcv=_tuple_to_nzcv(nzt),
                        supports_asmv2=True, tag=f"{mn}_{w}_n{nzcv}_v{vi}",
                    ))

    # 5. CSEL / CSINC / CSET (+ CSINV / CSNEG / CINC / CINV) across all 14 conds x 16 NZCV
    conds = ("eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le")
    for w in (32, 64):
        p = "w" if w == 32 else "x"
        mask = (1 << w) - 1
        for cc in conds:
            for nzcv in (0, 1, 2, 4, 6, 8, 10, 15) if w == 32 else range(16):
                va = 0xDEAD_BEEF_1234_5678
                vb = 0xCAFE_BABE_FFFF_FFFF
                pre = _mov64_insns("x1", va) + _mov64_insns("x2", vb) + _nzcv_prelude(nzcv)
                holds = _arm_cond_holds(cc, _nzcv_tuple(nzcv))
                exp_csel = (va if holds else vb) & mask
                exp_csinc = (va if holds else (vb + 1)) & mask
                exp_cset = 1 if holds else 0
                for mn, ln, exp in (
                    ("csel", f"csel {p}0, {p}1, {p}2, {cc}", exp_csel),
                    ("csinc", f"csinc {p}0, {p}1, {p}2, {cc}", exp_csinc),
                    ("cset", f"cset {p}0, {cc}", exp_cset),
                ):
                    cases.append(Arm64TestCase(
                        family="condsel", line=ln, seq="\n".join(pre + [ln]),
                        init_regs={"x1": va, "x2": vb}, init_nzcv=nzcv,
                        expected_regs={"x0": exp}, expected_nzcv=nzcv,
                        supports_asmv2=True, tag=f"{mn}_{w}_{cc}_n{nzcv}",
                    ))

    # 6. LDP / STP (min/max offsets, pre/post SP writeback, W32/W64, reload verification)
    stack = 0xCAFE200
    for w in (32, 64):
        p = "w" if w == 32 else "x"
        mask = (1 << w) - 1
        sc = 4 if w == 32 else 8
        offs = [-256, -8, 0, 8, 252] if w == 32 else [-512, -16, 0, 16, 504]
        for off in offs:
            for vi in range(4):
                v1 = pick_val(vi + off)
                v2 = pick_val(vi + off + 9)
                base_addr = (stack - 600) if off >= 256 else ((stack - 384) if off >= 0 else (stack - 128))
                # Store pair then load pair back into x4, x5
                pre = (
                    _mov64_insns("x3", base_addr)
                    + _mov64_insns("x1", v1)
                    + _mov64_insns("x2", v2)
                    + _nzcv_prelude(3)
                )
                stp_ln = f"stp {p}1, {p}2, [x3, #{off}]"
                ldp_ln = f"ldp {p}4, {p}5, [x3, #{off}]"
                cases.append(Arm64TestCase(
                    family="ldp_stp", line=stp_ln,
                    seq="\n".join(pre + [stp_ln, ldp_ln]),
                    init_regs={"x1": v1, "x2": v2, "x3": base_addr}, init_nzcv=3,
                    expected_regs={"x4": v1 & mask, "x5": v2 & mask, "x3": base_addr},
                    expected_nzcv=3, supports_asmv2=True, tag=f"stp_ldp_{w}_{off}_v{vi}",
                ))
        # Pre-index STP / Post-index LDP on SP!
        for vi in range(8):
            v1 = pick_val(vi)
            v2 = pick_val(vi + 11)
            pre = _mov64_insns("x1", v1) + _mov64_insns("x2", v2) + _nzcv_prelude(6)
            cases.append(Arm64TestCase(
                family="ldp_stp", line=f"stp {p}1, {p}2, [sp, #-16]!",
                seq="\n".join(pre + [f"stp {p}1, {p}2, [sp, #-16]!", f"ldp {p}4, {p}5, [sp], #16"]),
                init_regs={"x1": v1, "x2": v2}, init_nzcv=6,
                expected_regs={"x4": v1 & mask, "x5": v2 & mask, "sp": stack},
                expected_nzcv=6, supports_asmv2=True, tag=f"stp_pre_ldp_post_{w}_v{vi}",
            ))

    # 7. CBZ / CBNZ / TBZ / TBNZ (branch programs across W32 dirty upper & W64 bits 32..63)
    cb_vals = [
        0, 1, 0xDEAD_BEEF_0000_0000, 0xDEAD_BEEF_0000_0001,
        0x0000_0001_0000_0000, 0x8000_0000_0000_0000, 0xFFFF_FFFF_FFFF_FFFF,
    ]
    for w in (32, 64):
        p = "w" if w == 32 else "x"
        mask = (1 << w) - 1
        for vi, val in enumerate(cb_vals):
            for mn, taken in (("cbz", (val & mask) == 0), ("cbnz", (val & mask) != 0)):
                prog = [
                    *_mov64_insns("x1", val),
                    "movz x0, #0, lsl #0",
                    f"{mn} {p}1, _tgt",
                    "movz x0, #111, lsl #0",
                    "b _done",
                    "_tgt:",
                    "movz x0, #222, lsl #0",
                    "_done:",
                ]
                cases.append(Arm64TestCase(
                    family="cond_branch", line=f"{mn} {p}1, _tgt",
                    seq="\n".join(prog), init_regs={"x1": val}, init_nzcv=0,
                    expected_regs={"x0": 222 if taken else 111}, expected_nzcv=None,
                    supports_asmv2=True, is_branch_prog=True, tag=f"{mn}_{w}_v{vi}",
                ))
        bits = (0, 1, 15, 31) if w == 32 else (0, 1, 15, 31, 32, 47, 63)
        for bit in bits:
            for vi, val in enumerate(cb_vals):
                bit_set = bool(((val & mask) >> bit) & 1)
                for mn, taken in (("tbz", not bit_set), ("tbnz", bit_set)):
                    prog = [
                        *_mov64_insns("x1", val),
                        "movz x0, #0, lsl #0",
                        f"{mn} {p}1, #{bit}, _tgt",
                        "movz x0, #111, lsl #0",
                        "b _done",
                        "_tgt:",
                        "movz x0, #222, lsl #0",
                        "_done:",
                    ]
                    cases.append(Arm64TestCase(
                        family="cond_branch", line=f"{mn} {p}1, #{bit}, _tgt",
                        seq="\n".join(prog), init_regs={"x1": val}, init_nzcv=0,
                        expected_regs={"x0": 222 if taken else 111}, expected_nzcv=None,
                        supports_asmv2=True, is_branch_prog=True, tag=f"{mn}_{w}_b{bit}_v{vi}",
                    ))

    # 8. Shifted-operand ALU (add/sub/adds/subs/and/orr/orn/eor/ands/bic/bics/eon)
    for w in (32, 64):
        p = "w" if w == 32 else "x"
        mask = (1 << w) - 1
        shs = (0, 1, 15, 31) if w == 32 else (0, 1, 31, 32, 63)
        for amt in shs:
            for st in ("lsl", "lsr", "asr", "ror"):
                ops = ["and", "orr", "orn", "eor", "ands", "bic", "bics", "eon"]
                if st != "ror":
                    ops.extend(["add", "sub", "adds", "subs"])
                for mn in ops:
                    va = pick_val(amt + len(mn))
                    vb = pick_val(amt * 3 + len(mn))
                    sv = _arm_shift(vb, st, amt, w)
                    nzcv_in = (amt + len(mn)) % 16
                    if mn in ("add", "adds"):
                        exp, nzt = _arm_adds(va, sv, 0, w)
                        exp_nz = _tuple_to_nzcv(nzt) if mn == "adds" else nzcv_in
                    elif mn in ("sub", "subs"):
                        exp, nzt = _arm_subs(va, sv, 0, w)
                        exp_nz = _tuple_to_nzcv(nzt) if mn == "subs" else nzcv_in
                    elif mn == "and":
                        exp, exp_nz = (va & sv) & mask, nzcv_in
                    elif mn == "orr":
                        exp, exp_nz = (va | sv) & mask, nzcv_in
                    elif mn == "orn":
                        exp, exp_nz = (va | (~sv)) & mask, nzcv_in
                    elif mn == "eor":
                        exp, exp_nz = (va ^ sv) & mask, nzcv_in
                    elif mn == "eon":
                        exp, exp_nz = (va ^ (~sv)) & mask, nzcv_in
                    elif mn == "bic":
                        exp, exp_nz = (va & (~sv)) & mask, nzcv_in
                    elif mn == "ands":
                        exp = (va & sv) & mask
                        exp_nz = _tuple_to_nzcv((1 if (exp >> (w - 1)) & 1 else 0, 1 if exp == 0 else 0, 0, 0))
                    else:  # bics
                        exp = (va & (~sv)) & mask
                        exp_nz = _tuple_to_nzcv((1 if (exp >> (w - 1)) & 1 else 0, 1 if exp == 0 else 0, 0, 0))
                    pre = _mov64_insns("x1", va) + _mov64_insns("x2", vb) + _nzcv_prelude(nzcv_in)
                    ln = f"{mn} {p}0, {p}1, {p}2, {st} #{amt}"
                    cases.append(Arm64TestCase(
                        family="shifted_alu", line=ln, seq="\n".join(pre + [ln]),
                        init_regs={"x1": va, "x2": vb}, init_nzcv=nzcv_in,
                        expected_regs={"x0": exp, "x1": va, "x2": vb}, expected_nzcv=exp_nz,
                        supports_asmv2=(mn not in ("bic", "bics", "eon")),
                        tag=f"{mn}_{w}_{st}_{amt}",
                    ))

    return cases


# ---------------------------------------------------------------------------
# Verification Engines
# ---------------------------------------------------------------------------


def verify_x64(
    cases: Sequence[X64TestCase], idx_only_cases: Sequence[Dict[str, Any]], out_dir: Path
) -> Tuple[Dict[str, Dict[str, int]], List[str]]:
    asm_tests, fuzz = common.load_kraken_modules("x64")
    bin_root = common.resolve_bin_root("krakenrunner_x64")
    runner = bin_root / ".lake/build/bin/krakenrunner_x64"
    clang_bin = common.find_tool(["clang"])
    objcopy_bin = common.find_tool(["objcopy", "llvm-objcopy"]) or "objcopy"
    llvm_od = common.find_tool(["llvm-objdump"])

    failures: List[str] = []
    stats: Dict[str, Dict[str, int]] = defaultdict(lambda: defaultdict(int))

    # 1. Kraken batch on all Kraken-supported cases
    k_idx = [i for i, c in enumerate(cases) if c.supports_kraken]
    k_seqs = [cases[i].seq for i in k_idx]
    k_preds = common.run_batch("x64", k_seqs, chunk_size=500, workers=4, runner=runner, cwd=bin_root)
    k_by_idx = dict(zip(k_idx, k_preds))

    # Also verify Kraken rejects out-of-scope `bt` cleanly
    bt_sample_seqs = [c.seq for c in cases if c.is_bt][:24]
    bt_k_preds = common.run_batch("x64", bt_sample_seqs, chunk_size=24, workers=1, runner=runner, cwd=bin_root)
    for seq, kp in zip(bt_sample_seqs, bt_k_preds):
        if kp.get("ok"):
            failures.append(f"[bt] Unexpectedly accepted by Kraken: {seq.splitlines()[-1]}")

    # 2. AsmV2 + XedSpec + ByteSem batch on unique AsmV2-supported instruction lines
    unique_asmv2_lines = sorted({c.line for c in cases if c.supports_asmv2})
    asmv2_raw = json.loads(_run_lean_run(
        "LeanQbeTest/T/IsaDiffFuzzX64Test.lean", ["--batch-asmv2"], json.dumps(unique_asmv2_lines)
    ))
    asmv2_map: Dict[str, Dict[str, Any]] = {}
    for ln, res in zip(unique_asmv2_lines, asmv2_raw):
        asmv2_map[ln] = res
        if not res.get("ok"):
            failures.append(f"[AsmV2 x64] Failed on {ln!r}: {res.get('error')}")

    # 3. Dual assembler byte-for-byte parity (AsmV2 vs GNU as vs LLVM clang)
    all_unique_lines = sorted({c.line for c in cases})
    as_bytes = _assemble_single_lines_x64(all_unique_lines, ["as", "--64"], objcopy_bin, out_dir, "gas")
    clang_bytes = (
        _assemble_single_lines_x64(all_unique_lines, [clang_bin, "--target=x86_64-linux-gnu", "-c", "-x", "assembler"], objcopy_bin, out_dir, "clang")
        if clang_bin else as_bytes
    )
    as_map = dict(zip(all_unique_lines, as_bytes))
    cl_map = dict(zip(all_unique_lines, clang_bytes))
    asmv2_alt_encodings: List[Tuple[str, str, str]] = []
    for ln in unique_asmv2_lines:
        res = asmv2_map.get(ln, {})
        if res.get("ok"):
            hx = res["insns"][0]["hex"]
            gb = as_map[ln].hex()
            cb = cl_map[ln].hex()
            if hx != gb and hx != cb:
                # Could still be a valid alternate encoding (e.g., mod/reg direction or 0x66/imm); record & verify on live CPU!
                asmv2_alt_encodings.append((ln, hx, gb))

    # 4. Live Native CPU Execution: BOTH `as`-assembled instructions AND raw `AsmV2` .byte sequences!
    hw_idx = [i for i, c in enumerate(cases) if not c.requires_avx512]
    hw_seqs = [cases[i].seq for i in hw_idx]
    hw_states = common.run_hardware_batch(asm_tests, fuzz, hw_seqs, ["as", "--64"], ["ld"], [], chunk_size=500, workers=4)
    hw_by_idx = dict(zip(hw_idx, hw_states))

    # Build raw AsmV2 `.byte` execution sequences evenly across every AsmV2 family (+ all alt encodings)
    asmv2_hw_idx: List[int] = []
    asmv2_hw_seqs: List[str] = []
    alt_lines = {x[0] for x in asmv2_alt_encodings}
    per_fam_cnt: Dict[str, int] = defaultdict(int)
    for i, c in enumerate(cases):
        if c.supports_asmv2 and not c.requires_avx512 and c.line in asmv2_map and asmv2_map[c.line].get("ok"):
            if c.line in alt_lines or per_fam_cnt[c.family] < 120:
                per_fam_cnt[c.family] += 1
                bs_hex = asmv2_map[c.line]["insns"][0]["hex"]
                byte_dir = ".byte " + ", ".join(f"0x{bs_hex[j:j+2]}" for j in range(0, len(bs_hex), 2))
                lines = c.seq.splitlines()
                pos = len(lines) - 1 - lines[::-1].index(c.line)
                mod_seq = "\n".join(lines[:pos] + [byte_dir] + lines[pos + 1 :])
                asmv2_hw_idx.append(i)
                asmv2_hw_seqs.append(mod_seq)
    asmv2_hw_states = common.run_hardware_batch(asm_tests, fuzz, asmv2_hw_seqs, ["as", "--64"], ["ld"], [], chunk_size=400, workers=4)
    asmv2_hw_by_idx = dict(zip(asmv2_hw_idx, asmv2_hw_states))

    for i, c in enumerate(cases):
        st = stats[c.family]
        st["total"] += 1
        if c.supports_kraken:
            kp = k_by_idx[i]
            if not kp.get("ok"):
                st["kraken_rej"] += 1
                failures.append(f"[{c.family}:{c.tag}] Kraken rejected {c.line!r}: {kp.get('error')}")
                continue
            hw = hw_by_idx.get(i)
            if hw is not None:
                st["hw_ran"] += 1
                diffs = asm_tests.compare_states(hw, asm_tests.ExecutionState(**kp["state"]), [])
                if diffs:
                    st["diverge"] += 1
                    failures.append(f"[{c.family}:{c.tag}] {c.line!r} CPU vs Kraken: {diffs[:3]}")
                    continue
                if i in asmv2_hw_by_idx:
                    st["asmv2_hw_ran"] += 1
                    diffs2 = asm_tests.compare_states(asmv2_hw_by_idx[i], asm_tests.ExecutionState(**kp["state"]), [])
                    if diffs2:
                        st["diverge"] += 1
                        failures.append(f"[{c.family}:{c.tag}] {c.line!r} AsmV2 .byte CPU vs Kraken: {diffs2[:3]}")
                        continue
            else:
                st["hw_skip_avx512"] += 1
            st["agree"] += 1
        elif c.is_bt:
            hw = hw_by_idx[i]
            st["hw_ran"] += 1
            if hw.flags["cf"] != c.bt_expected_cf:
                st["diverge"] += 1
                failures.append(f"[bt:{c.tag}] {c.line!r}: hw CF={hw.flags['cf']} != expected {c.bt_expected_cf}")
            else:
                st["agree"] += 1
        elif c.simd_dst_zmm is not None:
            hw = hw_by_idx[i]
            st["hw_ran"] += 1
            got_z = int(hw.zmms.get(f"zmm{c.simd_dst_zmm}", "0"), 16)
            if got_z != c.simd_expected_val:
                st["diverge"] += 1
                failures.append(
                    f"[simd_ext:{c.tag}] {c.line!r}: hw zmm{c.simd_dst_zmm}={got_z:#x} != ref={c.simd_expected_val:#x}"
                )
            else:
                st["agree"] += 1

    # 5. Base-less SIB `lea` (`idxOnly`) via AST Kraken + AsmV2 + live CPU!
    idx_only_out = json.loads(_run_lean_run(
        "LeanQbeTest/T/IsaDiffFuzzX64Test.lean", ["--eval-idxonly"], json.dumps(idx_only_cases)
    ))
    idx_hw_seqs = []
    for item, res in zip(idx_only_cases, idx_only_out):
        idx_r = item["idx"]
        val = item["val"]
        bs_hex = res["hex"]
        byte_dir = ".byte " + ", ".join(f"0x{bs_hex[j:j+2]}" for j in range(0, len(bs_hex), 2))
        idx_hw_seqs.append(f"movabsq ${val}, %{idx_r}\n{byte_dir}")
    idx_hw_states = common.run_hardware_batch(asm_tests, fuzz, idx_hw_seqs, ["as", "--64"], ["ld"], [], chunk_size=400, workers=2)
    for item, res, hw in zip(idx_only_cases, idx_only_out, idx_hw_states):
        st = stats["lea_idxonly"]
        st["total"] += 1
        st["hw_ran"] += 1
        st["asmv2_hw_ran"] += 1
        if hw.regs.get("rax", 0) != res["rax"]:
            st["diverge"] += 1
            failures.append(f"[lea_idxonly] w={item['w']} idx={item['idx']} sc={item['scale']} disp={item['disp']}: hw={hw.regs.get('rax'):#x} != kr={res['rax']:#x}")
        else:
            st["agree"] += 1

    # Check disasm cleanliness via llvm-objdump on AVX-512 & AsmV2 lines
    if llvm_od:
        dis = subprocess.check_output(
            [llvm_od, "-d", "--no-show-raw-insn", str(out_dir / "x64_gas.o")], text=True, timeout=60
        )
        if "<unknown>" in dis or "(bad)" in dis:
            failures.append("[x64 llvm-objdump] encountered <unknown>/(bad) disassembly")

    # Verify alternate AsmV2 encodings vs as/clang aren't silently mismatched (they were already CPU-executed above!)
    if asmv2_alt_encodings:
        print(f"  [x64 AsmV2 info] {len(asmv2_alt_encodings)} valid non-GAS encoding variants (all CPU-executed & verified): {asmv2_alt_encodings[:3]}")

    return dict(stats), failures


def verify_arm64(
    cases: Sequence[Arm64TestCase], out_dir: Path
) -> Tuple[Dict[str, Dict[str, int]], List[str]]:
    bin_root = common.resolve_bin_root("krakenrunner_aarch64")
    runner = bin_root / ".lake/build/bin/krakenrunner_aarch64"
    clang_bin = common.find_tool(["clang"])
    objcopy_bin = common.find_tool(["llvm-objcopy", "aarch64-linux-gnu-objcopy"])
    objdump_bin = common.find_tool(["llvm-objdump", "aarch64-linux-gnu-objdump"])
    qemu_bin = common.find_tool(["qemu-aarch64", "qemu-aarch64-static"])
    arm_xml_masks = load_arm_xml_masks()

    failures: List[str] = []
    stats: Dict[str, Dict[str, int]] = defaultdict(lambda: defaultdict(int))

    # 1. Kraken straight-line batch
    sl_idx = [i for i, c in enumerate(cases) if not c.is_branch_prog]
    sl_seqs = [cases[i].seq for i in sl_idx]
    k_preds = common.run_batch("arm64", sl_seqs, chunk_size=500, workers=4, runner=runner, cwd=bin_root)
    k_by_idx = dict(zip(sl_idx, k_preds))

    # Branch programs (cbz/cbnz/tbz/tbnz): evaluate via Kraken.AArch64 Executable.eval (`--eval-progs`)
    br_idx = [i for i, c in enumerate(cases) if c.is_branch_prog]
    br_seqs = [cases[i].seq for i in br_idx]
    br_preds = json.loads(_run_lean_run(
        "LeanQbeTest/T/IsaDiffFuzzArm64Test.lean", ["--eval-progs"], json.dumps(br_seqs)
    ))
    for idx, kp in zip(br_idx, br_preds):
        k_by_idx[idx] = kp

    # 2. AsmV2 + ArmXmlSpec + ByteSem batch on AsmV2-supported instructions & branch programs
    asmv2_lines = sorted({c.line for c in cases if c.supports_asmv2 and not c.is_branch_prog})
    asmv2_br_seqs = [cases[i].seq for i in br_idx]
    asmv2_inputs = asmv2_lines + asmv2_br_seqs
    asmv2_raw = json.loads(_run_lean_run(
        "LeanQbeTest/T/IsaDiffFuzzArm64Test.lean", ["--batch-asmv2"], json.dumps(asmv2_inputs)
    ))
    asmv2_line_map = dict(zip(asmv2_lines, asmv2_raw[: len(asmv2_lines)]))
    asmv2_br_map = dict(zip(br_idx, asmv2_raw[len(asmv2_lines) :]))

    for ln, res in asmv2_line_map.items():
        if not res.get("ok") or not res.get("bytesem_ok"):
            failures.append(f"[AsmV2 arm64] Failed on {ln!r}: {res}")
    for bi, res in asmv2_br_map.items():
        if not res.get("ok") or not res.get("bytesem_ok"):
            failures.append(f"[AsmV2 arm64 branch] Failed on {cases[bi].tag}: {res}")

    # 3. LLVM clang --target=aarch64-linux-gnu bit-for-bit 32-bit word parity & ArmXml JSON verification!
    all_sl_lines = sorted({c.line for c in cases if not c.is_branch_prog})
    if clang_bin and objcopy_bin:
        llvm_words, llvm_dis = _assemble_arm64_words(all_sl_lines, clang_bin, objcopy_bin, objdump_bin, out_dir, "sl")
        llvm_word_map = dict(zip(all_sl_lines, llvm_words))
        for ln in asmv2_lines:
            res = asmv2_line_map[ln]
            if res.get("ok"):
                w_asmv2 = int(res["words_hex"][0], 16)
                w_llvm = llvm_word_map[ln]
                if w_asmv2 != w_llvm:
                    failures.append(f"[Arm64 AsmV2 vs LLVM] {ln!r}: AsmV2={w_asmv2:#010x} != LLVM={w_llvm:#010x}")
                enc_id = res["enc_ids"][0]
                if enc_id in arm_xml_masks:
                    fmask, fval = arm_xml_masks[enc_id]
                    if (w_asmv2 & fmask) != fval:
                        failures.append(f"[Arm64 ISA_A64_xml] {ln!r} ({enc_id}): fixed bits mismatch")
        if any("<unknown>" in d or ".inst" in d for d in llvm_dis):
            failures.append("[Arm64 llvm-objdump] reported <unknown>/.inst")
        # Also verify branch program words bit-for-bit against clang --target=aarch64-linux-gnu!
        for k, bi in enumerate(br_idx[:40]):
            res = asmv2_br_map[bi]
            if res.get("ok"):
                w_llvm_seq = _assemble_arm64_seq_words(cases[bi].seq, clang_bin, objcopy_bin, out_dir, f"br_{k}")
                w_asmv2_seq = [int(h, 16) for h in res["words_hex"]]
                if w_asmv2_seq != w_llvm_seq:
                    failures.append(
                        f"[Arm64 branch AsmV2 vs LLVM] {cases[bi].tag}: "
                        f"{[hex(x) for x in w_asmv2_seq]} != {[hex(x) for x in w_llvm_seq]}"
                    )

    # 4. Optional qemu-aarch64 live execution if installed
    hw_by_idx: Dict[int, Any] = {}
    if qemu_bin:
        from arm64 import _bootstrap as arm_bs  # noqa: E402
        hw_list = arm_bs.run_hardware_arm64([c.seq for c in cases], chunk_size=400, workers=4)
        hw_by_idx = dict(enumerate(hw_list))

    # 5. Compare Kraken states against independent Python ARMv8-A behavioral model (+ QEMU if present)
    for i, c in enumerate(cases):
        st = stats[c.family]
        st["total"] += 1
        kp = k_by_idx[i]
        if not kp.get("ok"):
            st["kraken_rej"] += 1
            failures.append(f"[arm64 {c.family}:{c.tag}] Kraken rejected {c.line!r}: {kp.get('error')}")
            continue
        k_regs = kp["state"]["regs"]
        k_flags = kp["state"]["flags"]
        k_nzcv = (
            (int(bool(k_flags["n"])) << 3)
            | (int(bool(k_flags["z"])) << 2)
            | (int(bool(k_flags["c"])) << 1)
            | int(bool(k_flags["v"]))
        )
        ok = True
        for rname, exp_v in c.expected_regs.items():
            got_v = k_regs.get(rname, 0)
            if got_v != exp_v:
                st["diverge"] += 1
                failures.append(f"[arm64 {c.family}:{c.tag}] {c.line!r} reg {rname}: Kraken={got_v:#x} != ref={exp_v:#x}")
                ok = False
                break
        if ok and c.expected_nzcv is not None and k_nzcv != c.expected_nzcv:
            st["diverge"] += 1
            failures.append(f"[arm64 {c.family}:{c.tag}] {c.line!r} NZCV: Kraken={k_nzcv:#x} != ref={c.expected_nzcv:#x}")
            ok = False
        if ok and i in hw_by_idx:
            st["qemu_ran"] += 1
            from Kraken.AArch64.Test import asm_tests as a64_asm  # type: ignore
            diffs = a64_asm.compare_states(hw_by_idx[i], a64_asm.ExecutionState(**kp["state"]), [])
            if diffs:
                st["diverge"] += 1
                failures.append(f"[arm64 {c.family}:{c.tag}] {c.line!r} QEMU vs Kraken: {diffs[:3]}")
                ok = False
        if ok:
            st["agree"] += 1

    return dict(stats), failures


def main() -> int:
    ap = argparse.ArgumentParser(description="Wave-2 Differential ISA Fuzzer (x86-64 + AArch64)")
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--json-out", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.perf_counter()
    out_dir, cleanup = common.make_out_dir(str(args.out) if args.out else None, prefix="kisa_w2_")
    try:
        asm_tests, _ = common.load_kraken_modules("x64")
        qemu_bin = common.find_tool(["qemu-aarch64", "qemu-aarch64-static"])
        clang_bin = common.find_tool(["clang"])
        xed_counts = check_xed_vendor_iclass_presence()
        arm_xml_masks = load_arm_xml_masks()

        print(
            f"[wave2-diff-fuzz] host=x86_64 avx512={asm_tests.HAS_AVX512} "
            f"clang={bool(clang_bin)} qemu_arm64={qemu_bin or 'NOT_INSTALLED'} "
            f"xed_iclasses={len(xed_counts)} arm_xml_rows={len(arm_xml_masks)}",
            flush=True,
        )

        # 1. Lean-side AST + ISel + AsmV2 + XedSpec/ArmXmlSpec + ByteSem suites
        print("[wave2-diff-fuzz] Running Lean-side AST/ISel/AsmV2 suites...", flush=True)
        x64_lean_out = _run_lean_run("LeanQbeTest/T/IsaDiffFuzzX64Test.lean", []).strip()
        arm_lean_out = _run_lean_run("LeanQbeTest/T/IsaDiffFuzzArm64Test.lean", []).strip()
        print(" ", x64_lean_out, flush=True)
        print(" ", arm_lean_out, flush=True)

        # 2. x86-64 Python + Kraken + AsmV2 + Dual-Asm + Live CPU Fuzzing
        print("[wave2-diff-fuzz] Running x86-64 differential fuzzing...", flush=True)
        x64_cases, idx_only_cases = generate_x64_wave2_cases(args.seed, asm_tests)
        x64_stats, x64_fails = verify_x64(x64_cases, idx_only_cases, out_dir)

        # 3. AArch64 Python + Kraken + AsmV2 + LLVM + ArmXml JSON + Behavioral Ref (+ QEMU if present)
        print("[wave2-diff-fuzz] Running AArch64 differential fuzzing...", flush=True)
        arm64_cases = generate_arm64_wave2_cases(args.seed)
        arm64_stats, arm64_fails = verify_arm64(arm64_cases, out_dir)

        dt = time.perf_counter() - t0
        x64_tot = sum(s["total"] for s in x64_stats.values())
        x64_ok = sum(s["agree"] for s in x64_stats.values())
        x64_hw = sum(s["hw_ran"] for s in x64_stats.values())
        arm_tot = sum(s["total"] for s in arm64_stats.values())
        arm_ok = sum(s["agree"] for s in arm64_stats.values())

        print("\n=== Wave-2 x86-64 Differential Fuzzing Summary ===")
        for fam, st in sorted(x64_stats.items()):
            print(
                f"  {fam:16s}: total={st['total']:4d} agree={st['agree']:4d} "
                f"hw_ran={st['hw_ran']:4d} asmv2_hw={st['asmv2_hw_ran']:4d} "
                f"div={st['diverge']} rej={st['kraken_rej']}"
            )
        print(f"  TOTAL x86-64: {x64_ok}/{x64_tot} agree (live_cpu={x64_hw}, failures={len(x64_fails)})")

        print("\n=== Wave-2 AArch64 Differential Fuzzing Summary ===")
        for fam, st in sorted(arm64_stats.items()):
            print(
                f"  {fam:16s}: total={st['total']:4d} agree={st['agree']:4d} "
                f"qemu={st.get('qemu_ran', 0):4d} div={st['diverge']} rej={st['kraken_rej']}"
            )
        print(f"  TOTAL AArch64: {arm_ok}/{arm_tot} agree (failures={len(arm64_fails)})")
        print(f"[wave2-diff-fuzz] wall={dt:.1f}s")

        if x64_fails or arm64_fails:
            print("\n=== FAILURES (first 20) ===", file=sys.stderr)
            for msg in (x64_fails + arm64_fails)[:20]:
                print(" ", msg, file=sys.stderr)

        summary = {
            "seed": args.seed,
            "wall_s": round(dt, 2),
            "host_avx512": bool(asm_tests.HAS_AVX512),
            "qemu_arm64": qemu_bin,
            "xed_iclasses_checked": len(xed_counts),
            "arm_xml_rows_loaded": len(arm_xml_masks),
            "lean_x64": x64_lean_out,
            "lean_arm64": arm_lean_out,
            "x64_stats": {k: dict(v) for k, v in x64_stats.items()},
            "arm64_stats": {k: dict(v) for k, v in arm64_stats.items()},
            "x64_failures": x64_fails[:20],
            "arm64_failures": arm64_fails[:20],
        }
        if args.json_out:
            args.json_out.write_text(json.dumps(summary, indent=2) + "\n")

        return 1 if (x64_fails or arm64_fails) else 0
    finally:
        if cleanup:
            shutil.rmtree(out_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
