"""AArch64 §1.2 emitted LeanQbe opcode inventory, hand-written templates, and xfail list.

Covers every opcode × width in §1.2 (`Add/Sub`, `Carry`, `Logic`, `Bitfield`, `Shifts`,
`Mul/Div`, `Cond`, `Move wide`, `Load/Store`, and `Branch` metadata), including forms absent
from the 19-program litmus corpus (`ccmp`, `ccmn`, `csinv`, `csneg`, `sdiv`, `udiv`, `ldrsb`,
`ldrsh`, `ldrsw`, `lsrv`, `asrv`, `rorv`, `clz`, `cls`, `rbit`, `rev`, `rev16`, `ldp/stp`
writeback, extended/indexed addressing modes, and `sp`/`xzr` edge cases).
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

# Known Kraken semantic divergences (never edit Kraken/ in this track).
# Each entry maps a unique test key or pattern to a short explanation and minimal repro ref.
XFAILS: Dict[str, str] = {}

ALL_ARM_CONDS = (
    "eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc",
    "hi", "ls", "ge", "lt", "gt", "le",
)

# Canonical §1.2 emitted LeanQbe AArch64 (Operation, RegWidth) inventory.
# Each entry is (op_name, width, mode) where mode in {"batch", "branch"}.
SECTION_1_2_OPS: List[Tuple[str, str, str]] = [
    # Add/Sub
    ("ADD_e", "W32", "batch"), ("ADD_e", "W64", "batch"),
    ("ADD_s", "W32", "batch"), ("ADD_s", "W64", "batch"),
    ("ADDS_e", "W32", "batch"), ("ADDS_e", "W64", "batch"),
    ("ADDS_s", "W32", "batch"), ("ADDS_s", "W64", "batch"),
    ("SUB_e", "W32", "batch"), ("SUB_e", "W64", "batch"),
    ("SUB_s", "W32", "batch"), ("SUB_s", "W64", "batch"),
    ("SUBS_e", "W32", "batch"), ("SUBS_e", "W64", "batch"),
    ("SUBS_s", "W32", "batch"), ("SUBS_s", "W64", "batch"),
    # Carry
    ("ADCS", "W32", "batch"), ("ADCS", "W64", "batch"),
    ("SBCS", "W32", "batch"), ("SBCS", "W64", "batch"),
    # Logic
    ("AND_i", "W32", "batch"), ("AND_i", "W64", "batch"),
    ("AND_s", "W32", "batch"), ("AND_s", "W64", "batch"),
    ("ANDS_i", "W32", "batch"), ("ANDS_i", "W64", "batch"),
    ("ANDS_s", "W32", "batch"), ("ANDS_s", "W64", "batch"),
    ("ORR_i", "W32", "batch"), ("ORR_i", "W64", "batch"),
    ("ORR_s", "W32", "batch"), ("ORR_s", "W64", "batch"),
    ("ORN_s", "W32", "batch"), ("ORN_s", "W64", "batch"),
    ("EOR_i", "W32", "batch"), ("EOR_i", "W64", "batch"),
    ("EOR_s", "W32", "batch"), ("EOR_s", "W64", "batch"),
    # Bitfield & Bit Manipulation
    ("UBFM", "W32", "batch"), ("UBFM", "W64", "batch"),
    ("SBFM", "W32", "batch"), ("SBFM", "W64", "batch"),
    ("EXTR", "W32", "batch"), ("EXTR", "W64", "batch"),
    ("CLZ", "W32", "batch"), ("CLZ", "W64", "batch"),
    ("CLS", "W32", "batch"), ("CLS", "W64", "batch"),
    ("RBIT", "W32", "batch"), ("RBIT", "W64", "batch"),
    ("REV", "W32", "batch"), ("REV", "W64", "batch"),
    ("REV16", "W32", "batch"),
    # Variable Shifts / Rotates
    ("LSLV", "W32", "batch"), ("LSLV", "W64", "batch"),
    ("LSRV", "W32", "batch"), ("LSRV", "W64", "batch"),
    ("ASRV", "W32", "batch"), ("ASRV", "W64", "batch"),
    ("RORV", "W32", "batch"), ("RORV", "W64", "batch"),
    # Mul/Div
    ("MADD", "W32", "batch"), ("MADD", "W64", "batch"),
    ("MSUB", "W32", "batch"), ("MSUB", "W64", "batch"),
    ("SMULH", "W64", "batch"), ("UMULH", "W64", "batch"),
    ("SMADDL", "W64", "batch"), ("UMADDL", "W64", "batch"),
    ("SDIV", "W32", "batch"), ("SDIV", "W64", "batch"),
    ("UDIV", "W32", "batch"), ("UDIV", "W64", "batch"),
    # Conditional Select & Conditional Compare
    ("CSEL", "W32", "batch"), ("CSEL", "W64", "batch"),
    ("CSINC", "W32", "batch"), ("CSINC", "W64", "batch"),
    ("CSINV", "W32", "batch"), ("CSINV", "W64", "batch"),
    ("CSNEG", "W32", "batch"), ("CSNEG", "W64", "batch"),
    ("CCMP_reg", "W32", "batch"), ("CCMP_reg", "W64", "batch"),
    ("CCMP_imm", "W32", "batch"), ("CCMP_imm", "W64", "batch"),
    ("CCMN_imm", "W32", "batch"), ("CCMN_imm", "W64", "batch"),
    # Move Wide
    ("MOVZ", "W32", "batch"), ("MOVZ", "W64", "batch"),
    ("MOVK", "W32", "batch"), ("MOVK", "W64", "batch"),
    ("MOVN", "W32", "batch"), ("MOVN", "W64", "batch"),
    # Load/Store
    ("LDR", "W32", "batch"), ("LDR", "W64", "batch"),
    ("STR", "W32", "batch"), ("STR", "W64", "batch"),
    ("LDP", "W32", "batch"), ("LDP", "W64", "batch"),
    ("STP", "W32", "batch"), ("STP", "W64", "batch"),
    ("LDRB", "W32", "batch"), ("STRB", "W32", "batch"),
    ("LDRH", "W32", "batch"), ("STRH", "W32", "batch"),
    ("LDRSB", "W32", "batch"), ("LDRSB", "W64", "batch"),
    ("LDRSH", "W32", "batch"), ("LDRSH", "W64", "batch"),
    ("LDRSW", "W64", "batch"),
    # Branch / Control Flow (per-file harness)
    ("B", "W64", "branch"), ("B_cond", "W64", "branch"),
    ("BL", "W64", "branch"), ("BLR", "W64", "branch"),
    ("BR", "W64", "branch"), ("RET", "W64", "branch"),
    ("CBZ", "W32", "branch"), ("CBZ", "W64", "branch"),
    ("CBNZ", "W32", "branch"), ("CBNZ", "W64", "branch"),
    ("TBZ", "W32", "branch"), ("TBZ", "W64", "branch"),
    ("TBNZ", "W32", "branch"), ("TBNZ", "W64", "branch"),
]

SECTION_1_2_BATCH_KEYS = [(op, w) for op, w, mode in SECTION_1_2_OPS if mode == "batch"]
SECTION_1_2_BRANCH_KEYS = [(op, w) for op, w, mode in SECTION_1_2_OPS if mode == "branch"]

EXTEND_RE = re.compile(r"\b(uxtb|sxtb|uxth|sxth|uxtw|sxtw|uxtx|sxtx)\b", re.I)
REG_TOKEN_RE = re.compile(r"\b(?:[xw](?:[12]?\d|30|zr)|w?sp)\b", re.I)

FLAG_READING_OPS = frozenset({
    "ADC", "ADCS", "SBC", "SBCS",
    "CSEL", "CSINC", "CSINV", "CSNEG",
    "CCMP_reg", "CCMP_imm", "CCMN_reg", "CCMN_imm",
    "B_cond",
})


def _reg_width_of_token(tok: str) -> Optional[str]:
    t = tok.lower()
    if t.startswith("w"):
        return "W32"
    if t.startswith("x") or t == "sp":
        return "W64"
    return None


def classify_line(line: str) -> Tuple[str, str]:
    """Map an AArch64 assembly line to its Kraken `(Operation, RegWidth)` key."""
    s = line.strip()
    mn = s.split(None, 1)[0].lower()
    rest = s[len(mn):].strip()

    if mn == "b":
        return ("B", "W64")
    if mn.startswith("b."):
        return ("B_cond", "W64")
    if mn in ("bl", "blr", "br", "ret", "adr", "adrp", "nop"):
        return (mn.upper(), "W64")
    if mn in ("cbz", "cbnz", "tbz", "tbnz"):
        m = REG_TOKEN_RE.search(rest)
        w = _reg_width_of_token(m.group(0)) if m else "W64"
        return (mn.upper(), w or "W64")

    if mn in ("smaddl", "umaddl", "smsubl", "umsubl", "ldrsw", "ldursw", "ldpsw", "smulh", "umulh"):
        return (mn.upper(), "W64")
    if mn in ("ldrb", "strb", "ldrh", "strh", "ldurb", "sturb", "ldurh", "sturh"):
        return (mn.upper(), "W32")

    # Determine instruction width from first register operand.
    m = REG_TOKEN_RE.search(rest)
    w = _reg_width_of_token(m.group(0)) if m else "W64"
    assert w is not None

    if mn in ("add", "adds", "sub", "subs"):
        # Extended-register / immediate (_e) vs shifted-register (_s).
        parts = [p.strip() for p in rest.split(",")]
        has_sp = any(p.lower() in ("sp", "wsp") for p in parts[:2])
        has_imm = len(parts) >= 3 and (parts[2].startswith("#") or parts[2].startswith(":"))
        has_ext = bool(EXTEND_RE.search(rest))
        suffix = "_e" if (has_sp or has_imm or has_ext) else "_s"
        return (f"{mn.upper()}{suffix}", w)

    if mn in ("and", "ands", "orr", "eor"):
        parts = [p.strip() for p in rest.split(",")]
        has_imm = len(parts) >= 3 and parts[2].startswith("#")
        suffix = "_i" if has_imm else "_s"
        return (f"{mn.upper()}{suffix}", w)

    if mn in ("orn", "eon", "bic", "bics"):
        return (f"{mn.upper()}_s", w)

    if mn in ("ccmp", "ccmn"):
        parts = [p.strip() for p in rest.split(",")]
        has_imm = len(parts) >= 2 and parts[1].startswith("#")
        suffix = "_imm" if has_imm else "_reg"
        return (f"{mn.upper()}{suffix}", w)

    return (mn.upper(), w)


def extract_gpr_nums(line: str, *, include_sp: bool = False) -> List[str]:
    """Return ordered unique 64-bit register names (`x0`..`x30`) referenced in `line`."""
    seen: set[str] = set()
    out: List[str] = []
    for tok in REG_TOKEN_RE.findall(line):
        t = tok.lower()
        if t in ("xzr", "wzr"):
            continue
        if t in ("sp", "wsp"):
            if include_sp and "sp" not in seen:
                seen.add("sp")
                out.append("sp")
            continue
        r = "x" + t[1:]
        if r not in seen:
            seen.add(r)
            out.append(r)
    return out


@dataclass(frozen=True)
class RegForm:
    op: str
    width: str
    line: str
    init_regs: Tuple[str, ...]
    vec_kind: str = "general"
    use_flags: bool = False
    risk: str = "HIGH"
    emitted: bool = True
    sp_init: bool = False
    tag: str = ""

    @property
    def key(self) -> Tuple[str, str]:
        return (self.op, self.width)


@dataclass(frozen=True)
class MemForm:
    op: str
    width: str
    line: str
    mode: str
    is_write: bool
    access_bytes: int
    base_reg: str
    init_regs: Tuple[str, ...]
    data_regs: Tuple[str, ...] = ()
    dst_regs: Tuple[str, ...] = ()
    idx_reg: Optional[str] = None
    idx_extend: Optional[str] = None
    idx_shift: int = 0
    imm_offset: int = 0
    writeback: Optional[str] = None
    is_sp: bool = False
    is_lit_pool: bool = False
    risk: str = "HIGH"
    emitted: bool = True
    tag: str = ""

    @property
    def key(self) -> Tuple[str, str]:
        return (self.op, self.width)


def _wprefix(width: str) -> str:
    return "w" if width == "W32" else "x"


def build_reg_forms() -> List[RegForm]:
    """Hand-written templates covering every non-memory §1.2 op × width and edge case."""
    forms: List[RegForm] = []

    def add(op: str, width: str, line: str, init_regs: Sequence[str], *,
            vec_kind: str = "general", use_flags: bool = False,
            risk: str = "HIGH", emitted: bool = True, sp_init: bool = False, tag: str = "") -> None:
        forms.append(RegForm(
            op=op, width=width, line=line, init_regs=tuple(init_regs),
            vec_kind=vec_kind, use_flags=use_flags, risk=risk,
            emitted=emitted, sp_init=sp_init, tag=tag,
        ))

    # 1. Add / Sub (_e and _s across W32 and W64)
    for w in ("W32", "W64"):
        p = _wprefix(w)
        zr = "wzr" if w == "W32" else "xzr"
        sp = "wsp" if w == "W32" else "sp"

        # _e immediate forms (S0, S12) and SP forms
        for mn in ("ADD", "SUB", "ADDS", "SUBS"):
            op = f"{mn}_e"
            low = mn.lower()
            add(op, w, f"{low} {p}0, {p}1, #0", ("x0", "x1"), tag="imm0")
            add(op, w, f"{low} {p}0, {p}1, #4095", ("x0", "x1"), vec_kind="cmp", tag="imm12_max")
            add(op, w, f"{low} {p}0, {p}1, #1, lsl #12", ("x0", "x1"), tag="imm12_s12")
            add(op, w, f"{low} {p}0, {p}1, #4095, lsl #12", ("x0", "x1"), tag="imm12_max_s12")
            if mn in ("ADDS", "SUBS"):
                add(op, w, f"{low} {zr}, {p}1, #1", ("x1",), vec_kind="cmp", tag="zr_dst")
                add(op, w, f"{low} {p}0, {sp}, #16", ("x0",), sp_init=True, tag="sp_src")
            else:
                add(op, w, f"{low} {sp}, {sp}, #16", (), sp_init=True, tag="sp_rw")
                add(op, w, f"{low} {p}0, {sp}, #0", ("x0",), sp_init=True, tag="sp_to_gpr")
                if w == "W64":
                    add(op, w, f"{low} {sp}, {p}1, #0", ("x1",), tag="gpr_to_sp")
                    add(op, w, f"{low} {sp}, {sp}, w1, uxtw #2", ("x1",), sp_init=True, tag="sp_uxtw2")
                    add(op, w, f"{low} {sp}, {sp}, x1, lsl #3", ("x1",), sp_init=True, tag="sp_lsl3")

            # Extended-register forms (uxtb/sxtb/uxth/sxth/uxtw/sxtw, plus uxtx/sxtx on W64)
            exts = [("uxtb", 0), ("sxtb", 1), ("uxth", 2), ("sxth", 3), ("uxtw", 4), ("sxtw", 2)]
            if w == "W64":
                exts += [("uxtx", 3), ("sxtx", 4)]
            for ext, amt in exts:
                src2_reg = "x2" if ext in ("uxtx", "sxtx") else "w2"
                add(op, w, f"{low} {p}0, {p}1, {src2_reg}, {ext} #{amt}", ("x0", "x1", "x2"),
                    vec_kind="extend", tag=f"{ext}_{amt}")

        # _s shifted-register forms (lsl, lsr, asr) + xzr/wzr
        max_sh = 31 if w == "W32" else 63
        for mn in ("ADD", "SUB", "ADDS", "SUBS"):
            op = f"{mn}_s"
            low = mn.lower()
            for sh_ty, amt in (("lsl", 0), ("lsl", 1), ("lsr", 7), ("asr", max_sh)):
                add(op, w, f"{low} {p}0, {p}1, {p}2, {sh_ty} #{amt}", ("x0", "x1", "x2"),
                    vec_kind="cmp" if mn in ("ADDS", "SUBS") else "general",
                    tag=f"{sh_ty}_{amt}")
            add(op, w, f"{low} {p}0, {zr}, {p}2", ("x0", "x2"), tag="zr_src1")
            if mn in ("ADDS", "SUBS"):
                add(op, w, f"{low} {zr}, {p}1, {p}2", ("x1", "x2"), vec_kind="cmp", tag="zr_dst")

    # 2. Carry arithmetic (ADC/ADCS/SBC/SBCS across flag states)
    for w in ("W32", "W64"):
        p = _wprefix(w)
        zr = "wzr" if w == "W32" else "xzr"
        for mn, emitted in (("ADCS", True), ("SBCS", True), ("ADC", False), ("SBC", False)):
            low = mn.lower()
            add(mn, w, f"{low} {p}0, {p}1, {p}2", ("x0", "x1", "x2"),
                vec_kind="cmp", use_flags=True, emitted=emitted, tag="regs")
            add(mn, w, f"{low} {p}0, {p}1, {zr}", ("x0", "x1"),
                vec_kind="cmp", use_flags=True, emitted=emitted, tag="zr_src2")
            if mn in ("ADCS", "SBCS"):
                add(mn, w, f"{low} {zr}, {p}1, {p}2", ("x1", "x2"),
                    vec_kind="cmp", use_flags=True, emitted=emitted, tag="zr_dst")

    # 3. Logic (_i bitmask immediates and _s shifted/rotated registers)
    imm_masks_32 = [1, 0xFF, 0xFFFF, 0x55555555, -4, -16, 0x80000000]
    imm_masks_64 = [1, 0xFF, 0xFFFF, 4294967295, 0x5555555555555555, -8, 0x0001000100010001]
    for w in ("W32", "W64"):
        p = _wprefix(w)
        zr = "wzr" if w == "W32" else "xzr"
        sp = "wsp" if w == "W32" else "sp"
        masks = imm_masks_32 if w == "W32" else imm_masks_64
        for mn in ("AND", "ANDS", "ORR", "EOR"):
            low = mn.lower()
            for mask in masks:
                add(f"{mn}_i", w, f"{low} {p}0, {p}1, #{mask}", ("x0", "x1"), tag=f"imm_{mask}")
            if mn == "ANDS":
                add(f"{mn}_i", w, f"{low} {zr}, {p}1, #1", ("x1",), use_flags=True, tag="zr_tst")
            else:
                add(f"{mn}_i", w, f"{low} {sp}, {p}1, #-16", ("x1",), tag="sp_dst")
                if mn == "ORR":
                    add(f"{mn}_i", w, f"{low} {p}0, {zr}, #{masks[1]}", ("x0",), tag="zr_movi")

        sh_max = 31 if w == "W32" else 63
        for mn in ("AND", "ANDS", "ORR", "ORN", "EOR"):
            low = mn.lower()
            for sh_ty, amt in (("lsl", 0), ("lsr", 5), ("asr", sh_max), ("ror", 13)):
                add(f"{mn}_s", w, f"{low} {p}0, {p}1, {p}2, {sh_ty} #{amt}", ("x0", "x1", "x2"),
                    use_flags=(mn == "ANDS"), tag=f"{sh_ty}_{amt}")
            if mn == "ORN":
                add(f"{mn}_s", w, f"{low} {p}0, {zr}, {p}2", ("x0", "x2"), tag="mvn")
            if mn == "ANDS":
                add(f"{mn}_s", w, f"{low} {zr}, {p}1, {p}2, ror #7", ("x1", "x2"),
                    use_flags=True, tag="zr_tst")

    # 4. Bitfield & Bit Manipulation
    for w in ("W32", "W64"):
        p = _wprefix(w)
        bits = 32 if w == "W32" else 64
        ubfm_cases = [(0, 0), (0, 7), (0, 15), (1, bits - 1), (4, 15), (bits - 1, bits - 1),
                      (bits - 1, bits - 2), (1, 0), (bits - 8, 7)]
        sbfm_cases = [(0, 0), (0, 7), (0, 15), (1, bits - 1), (bits - 1, bits - 1),
                      (bits - 1, bits - 2), (bits - 8, 7)]
        if w == "W64":
            ubfm_cases += [(0, 31), (32, 63), (32, 31)]
            sbfm_cases += [(0, 31), (32, 31)]
        for r, s in ubfm_cases:
            add("UBFM", w, f"ubfm {p}0, {p}1, #{r}, #{s}", ("x0", "x1"), tag=f"{r}_{s}")
        for r, s in sbfm_cases:
            add("SBFM", w, f"sbfm {p}0, {p}1, #{r}, #{s}", ("x0", "x1"), tag=f"{r}_{s}")
        for lsb in (0, 1, 16, bits - 1):
            add("EXTR", w, f"extr {p}0, {p}1, {p}1, #{lsb}", ("x0", "x1"), tag=f"ror_{lsb}")
            add("EXTR", w, f"extr {p}0, {p}1, {p}2, #{lsb}", ("x0", "x1", "x2"), tag=f"funnel_{lsb}")
        for mn, emitted in (("CLZ", True), ("CLS", True), ("RBIT", True), ("REV", True),
                            ("REV16", w == "W32")):
            add(mn, w, f"{mn.lower()} {p}0, {p}1", ("x0", "x1"),
                vec_kind="bitcount", emitted=emitted, tag="bitcount")

    # 5. Variable Shifts / Rotates
    for w in ("W32", "W64"):
        p = _wprefix(w)
        for mn in ("LSLV", "LSRV", "ASRV", "RORV"):
            add(mn, w, f"{mn.lower()} {p}0, {p}1, {p}2", ("x0", "x1", "x2"),
                vec_kind="shift", tag="varshift")

    # 6. Multiply & Divide
    for w in ("W32", "W64"):
        p = _wprefix(w)
        zr = "wzr" if w == "W32" else "xzr"
        for mn in ("MADD", "MSUB"):
            low = mn.lower()
            add(mn, w, f"{low} {p}0, {p}1, {p}2, {p}3", ("x0", "x1", "x2", "x3"), tag="4reg")
            add(mn, w, f"{low} {p}0, {p}1, {p}2, {zr}", ("x0", "x1", "x2"), tag="mul_zr")
        for mn in ("SDIV", "UDIV"):
            add(mn, w, f"{mn.lower()} {p}0, {p}1, {p}2", ("x0", "x1", "x2"),
                vec_kind="div", tag="div")
    add("SMULH", "W64", "smulh x0, x1, x2", ("x0", "x1", "x2"), tag="smulh")
    add("UMULH", "W64", "umulh x0, x1, x2", ("x0", "x1", "x2"), tag="umulh")
    add("SMADDL", "W64", "smaddl x0, w1, w2, x3", ("x0", "x1", "x2", "x3"), tag="smaddl")
    add("SMADDL", "W64", "smaddl x0, w1, w2, xzr", ("x0", "x1", "x2"), tag="smull")
    add("UMADDL", "W64", "umaddl x0, w1, w2, x3", ("x0", "x1", "x2", "x3"), tag="umaddl")
    add("UMADDL", "W64", "umaddl x0, w1, w2, xzr", ("x0", "x1", "x2"), tag="umull")

    # 7. Conditional Select (all 14 ArmConds) & Conditional Compare
    for w in ("W32", "W64"):
        p = _wprefix(w)
        zr = "wzr" if w == "W32" else "xzr"
        for cc in ALL_ARM_CONDS:
            add("CSEL", w, f"csel {p}0, {p}1, {p}2, {cc}", ("x0", "x1", "x2"),
                use_flags=True, tag=cc)
            add("CSINC", w, f"csinc {p}0, {p}1, {p}2, {cc}", ("x0", "x1", "x2"),
                use_flags=True, tag=cc)
            add("CSINV", w, f"csinv {p}0, {p}1, {p}2, {cc}", ("x0", "x1", "x2"),
                use_flags=True, tag=cc)
            add("CSNEG", w, f"csneg {p}0, {p}1, {p}2, {cc}", ("x0", "x1", "x2"),
                use_flags=True, tag=cc)
        # Zero-register aliases (cset, csetm, cneg x, x)
        add("CSINC", w, f"csinc {p}0, {zr}, {zr}, ne", ("x0",), use_flags=True, tag="cset")
        add("CSINV", w, f"csinv {p}0, {zr}, {zr}, eq", ("x0",), use_flags=True, tag="csetm")
        add("CSNEG", w, f"csneg {p}0, {p}1, {p}1, mi", ("x0", "x1"), use_flags=True, tag="cneg")

        # CCMP / CCMN across conditions and nzcv values
        for cond, nzcv in (("eq", 0), ("ne", 4), ("ge", 10), ("lt", 5), ("hi", 15), ("cc", 2)):
            add("CCMP_reg", w, f"ccmp {p}1, {p}2, #{nzcv}, {cond}", ("x1", "x2"),
                vec_kind="cmp", use_flags=True, tag=f"{cond}_{nzcv}")
            add("CCMN_reg", w, f"ccmn {p}1, {p}2, #{nzcv}, {cond}", ("x1", "x2"),
                vec_kind="cmp", use_flags=True, emitted=False, tag=f"{cond}_{nzcv}")
        for cond, imm5, nzcv in (
            ("eq", 0, 4), ("ne", 1, 10), ("cs", 15, 0), ("lt", 31, 15), ("le", 7, 2), ("gt", 31, 9),
        ):
            add("CCMP_imm", w, f"ccmp {p}1, #{imm5}, #{nzcv}, {cond}", ("x1",),
                vec_kind="cmp", use_flags=True, tag=f"{cond}_{imm5}_{nzcv}")
            add("CCMN_imm", w, f"ccmn {p}1, #{imm5}, #{nzcv}, {cond}", ("x1",),
                vec_kind="cmp", use_flags=True, tag=f"{cond}_{imm5}_{nzcv}")

    # 8. Move Wide
    for w in ("W32", "W64"):
        p = _wprefix(w)
        shifts = (0, 16) if w == "W32" else (0, 16, 32, 48)
        for sh in shifts:
            for imm in (0, 1, 0x7FFF, 0x8000, 0xFFFF):
                add("MOVZ", w, f"movz {p}0, #{imm}, lsl #{sh}", ("x0",), risk="MED", tag=f"{imm}_{sh}")
                add("MOVK", w, f"movk {p}0, #{imm}, lsl #{sh}", ("x0",), risk="MED", tag=f"{imm}_{sh}")
                add("MOVN", w, f"movn {p}0, #{imm}, lsl #{sh}", ("x0",), risk="MED", tag=f"{imm}_{sh}")

    # 9. Misc extra (Snippet NOP)
    add("NOP", "W64", "nop", (), risk="LOW", emitted=False, tag="nop")
    return forms


def build_mem_forms() -> List[MemForm]:
    """Hand-written templates covering every §1.2 load/store op × width × addressing mode."""
    forms: List[MemForm] = []

    def add(op: str, width: str, line: str, mode: str, *,
            is_write: bool, access_bytes: int, base_reg: str = "x2",
            init_regs: Sequence[str] = ("x0",), data_regs: Sequence[str] = (),
            dst_regs: Sequence[str] = (), idx_reg: Optional[str] = None,
            idx_extend: Optional[str] = None, idx_shift: int = 0,
            imm_offset: int = 0, writeback: Optional[str] = None,
            is_sp: bool = False, is_lit_pool: bool = False,
            emitted: bool = True, tag: str = "") -> None:
        forms.append(MemForm(
            op=op, width=width, line=line, mode=mode, is_write=is_write,
            access_bytes=access_bytes, base_reg=base_reg, init_regs=tuple(init_regs),
            data_regs=tuple(data_regs), dst_regs=tuple(dst_regs),
            idx_reg=idx_reg, idx_extend=idx_extend, idx_shift=idx_shift,
            imm_offset=imm_offset, writeback=writeback, is_sp=is_sp,
            is_lit_pool=is_lit_pool, emitted=emitted, tag=tag,
        ))

    # Single-register loads/stores with full addressing mode matrix
    # (op, mn, width, access_bytes, is_write, scaled_off, reg_scale_shift, emitted)
    single_specs = [
        ("LDR", "ldr", "W32", 4, False, 12, 2, True),
        ("LDR", "ldr", "W64", 8, False, 16, 3, True),
        ("STR", "str", "W32", 4, True, 12, 2, True),
        ("STR", "str", "W64", 8, True, 16, 3, True),
        ("LDRB", "ldrb", "W32", 1, False, 5, 0, True),
        ("STRB", "strb", "W32", 1, True, 5, 0, True),
        ("LDRH", "ldrh", "W32", 2, False, 6, 1, True),
        ("STRH", "strh", "W32", 2, True, 6, 1, True),
        ("LDRSB", "ldrsb", "W32", 1, False, 5, 0, True),
        ("LDRSB", "ldrsb", "W64", 1, False, 5, 0, True),
        ("LDRSH", "ldrsh", "W32", 2, False, 6, 1, True),
        ("LDRSH", "ldrsh", "W64", 2, False, 6, 1, True),
        ("LDRSW", "ldrsw", "W64", 4, False, 12, 2, True),
    ]

    for op, mn, w, sz, is_write, scaled_off, reg_sh, emitted in single_specs:
        p = _wprefix(w)
        io_kw = {"data_regs": ("x0",), "init_regs": ("x0",)} if is_write else {"dst_regs": ("x0",), "init_regs": ("x0",)}
        add(op, w, f"{mn} {p}0, [x2]", "base", is_write=is_write, access_bytes=sz, emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, [x2, #{scaled_off}]", "imm_scaled", is_write=is_write,
            access_bytes=sz, imm_offset=scaled_off, emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, [x2, #{scaled_off}]!", "pre_pos", is_write=is_write,
            access_bytes=sz, imm_offset=scaled_off, writeback="pre", emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, [x2, #-8]!", "pre_neg", is_write=is_write,
            access_bytes=sz, imm_offset=-8, writeback="pre", emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, [x2], #{scaled_off}", "post_pos", is_write=is_write,
            access_bytes=sz, imm_offset=scaled_off, writeback="post", emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, [x2], #-8", "post_neg", is_write=is_write,
            access_bytes=sz, imm_offset=-8, writeback="post", emitted=emitted, **io_kw)

        # Register-offset forms (E0 and scaled shift when > 1 byte)
        add(op, w, f"{mn} {p}0, [x2, x3, lsl #0]", "reg_lsl0", is_write=is_write,
            access_bytes=sz, idx_reg="x3", idx_extend="uxtx", idx_shift=0, emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, [x2, w3, uxtw #0]", "reg_uxtw0", is_write=is_write,
            access_bytes=sz, idx_reg="x3", idx_extend="uxtw", idx_shift=0, emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, [x2, w3, sxtw #0]", "reg_sxtw0", is_write=is_write,
            access_bytes=sz, idx_reg="x3", idx_extend="sxtw", idx_shift=0, emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, [x2, x3, sxtx #0]", "reg_sxtx0", is_write=is_write,
            access_bytes=sz, idx_reg="x3", idx_extend="sxtx", idx_shift=0, emitted=emitted, **io_kw)
        if reg_sh > 0:
            add(op, w, f"{mn} {p}0, [x2, x3, lsl #{reg_sh}]", f"reg_lsl{reg_sh}", is_write=is_write,
                access_bytes=sz, idx_reg="x3", idx_extend="uxtx", idx_shift=reg_sh, emitted=emitted, **io_kw)
            add(op, w, f"{mn} {p}0, [x2, w3, uxtw #{reg_sh}]", f"reg_uxtw{reg_sh}", is_write=is_write,
                access_bytes=sz, idx_reg="x3", idx_extend="uxtw", idx_shift=reg_sh, emitted=emitted, **io_kw)
            add(op, w, f"{mn} {p}0, [x2, w3, sxtw #{reg_sh}]", f"reg_sxtw{reg_sh}", is_write=is_write,
                access_bytes=sz, idx_reg="x3", idx_extend="sxtw", idx_shift=reg_sh, emitted=emitted, **io_kw)

        # SP-based access + XZR/WZR store
        add(op, w, f"{mn} {p}0, [sp, #16]", "sp_imm", is_write=is_write,
            access_bytes=sz, base_reg="sp", imm_offset=16, is_sp=True, emitted=emitted, **io_kw)
        if op in ("LDR", "STR") and w == "W64":
            add(op, w, f"{mn} {p}0, [sp, #-16]!", "sp_pre", is_write=is_write,
                access_bytes=sz, base_reg="sp", imm_offset=-16, writeback="pre", is_sp=True, emitted=emitted, **io_kw)
            add(op, w, f"{mn} {p}0, [sp], #16", "sp_post", is_write=is_write,
                access_bytes=sz, base_reg="sp", imm_offset=16, writeback="post", is_sp=True, emitted=emitted, **io_kw)
        if is_write:
            zr = "wzr" if w == "W32" else "xzr"
            add(op, w, f"{mn} {zr}, [x2, #{scaled_off}]", "zr_store", is_write=True,
                access_bytes=sz, imm_offset=scaled_off, init_regs=(), emitted=emitted)

    # Literal pool LDR =imm (W32 signed-32 range; W64 signed-64 range)
    for imm32 in (0, 1, -1, 0x12345678, 0x7FFFFFFF, -2147483648):
        add("LDR", "W32", f"ldr w0, ={imm32}", "lit_pool", is_write=False,
            access_bytes=4, init_regs=("x0",), dst_regs=("x0",), is_lit_pool=True, tag=str(imm32))
    for imm64 in (0, 1, -1, 0x123456789ABCDEF0, 0x7FFFFFFFFFFFFFFF, -9223372036854775808):
        add("LDR", "W64", f"ldr x0, ={imm64}", "lit_pool", is_write=False,
            access_bytes=8, init_regs=("x0",), dst_regs=("x0",), is_lit_pool=True, tag=str(imm64))

    # Pair loads / stores (LDP / STP at W32 & W64, plus Snippet LDPSW)
    pair_specs = [
        ("LDP", "ldp", "W32", 4, False, 8, -8, True),
        ("LDP", "ldp", "W64", 8, False, 16, -16, True),
        ("STP", "stp", "W32", 4, True, 8, -8, True),
        ("STP", "stp", "W64", 8, True, 16, -16, True),
        ("LDPSW", "ldpsw", "W64", 4, False, 8, -8, False),
    ]
    for op, mn, w, sz, is_write, pos_off, neg_off, emitted in pair_specs:
        # Note: `ldpsw` loads two 32-bit words into 64-bit `x0, x1`.
        p = "x" if (op == "LDPSW" or w == "W64") else "w"
        io_kw = {"data_regs": ("x0", "x1"), "init_regs": ("x0", "x1")} if is_write else {"dst_regs": ("x0", "x1"), "init_regs": ("x0", "x1")}
        add(op, w, f"{mn} {p}0, {p}1, [x2]", "pair_base", is_write=is_write,
            access_bytes=2 * sz, emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, {p}1, [x2, #{pos_off}]", "pair_pos", is_write=is_write,
            access_bytes=2 * sz, imm_offset=pos_off, emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, {p}1, [x2, #{neg_off}]", "pair_neg", is_write=is_write,
            access_bytes=2 * sz, imm_offset=neg_off, emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, {p}1, [x2, #{neg_off}]!", "pair_pre", is_write=is_write,
            access_bytes=2 * sz, imm_offset=neg_off, writeback="pre", emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, {p}1, [x2], #{pos_off}", "pair_post", is_write=is_write,
            access_bytes=2 * sz, imm_offset=pos_off, writeback="post", emitted=emitted, **io_kw)
        add(op, w, f"{mn} {p}0, {p}1, [sp, #16]", "pair_sp", is_write=is_write,
            access_bytes=2 * sz, base_reg="sp", imm_offset=16, is_sp=True, emitted=emitted, **io_kw)
        if op in ("LDP", "STP") and w == "W64":
            add(op, w, f"{mn} {p}0, {p}1, [sp, #-16]!", "pair_sp_pre", is_write=is_write,
                access_bytes=2 * sz, base_reg="sp", imm_offset=-16, writeback="pre", is_sp=True, emitted=emitted, **io_kw)
            add(op, w, f"{mn} {p}0, {p}1, [sp], #16", "pair_sp_post", is_write=is_write,
                access_bytes=2 * sz, base_reg="sp", imm_offset=16, writeback="post", is_sp=True, emitted=emitted, **io_kw)
        if is_write:
            zr = "wzr" if w == "W32" else "xzr"
            add(op, w, f"{mn} {zr}, {zr}, [x2, #{pos_off}]", "pair_zr", is_write=True,
                access_bytes=2 * sz, imm_offset=pos_off, init_regs=(), emitted=emitted)

    # Unscaled Snippet forms (LDUR* / STUR* with unaligned / negative 9-bit offsets)
    unscaled_specs = [
        ("LDUR", "ldur", "W32", 4, False), ("LDUR", "ldur", "W64", 8, False),
        ("STUR", "stur", "W32", 4, True), ("STUR", "stur", "W64", 8, True),
        ("LDURB", "ldurb", "W32", 1, False), ("STURB", "sturb", "W32", 1, True),
        ("LDURH", "ldurh", "W32", 2, False), ("STURH", "sturh", "W32", 2, True),
        ("LDURSB", "ldursb", "W32", 1, False), ("LDURSB", "ldursb", "W64", 1, False),
        ("LDURSH", "ldursh", "W32", 2, False), ("LDURSH", "ldursh", "W64", 2, False),
        ("LDURSW", "ldursw", "W64", 4, False),
    ]
    for op, mn, w, sz, is_write in unscaled_specs:
        p = _wprefix(w)
        io_kw = {"data_regs": ("x0",), "init_regs": ("x0",)} if is_write else {"dst_regs": ("x0",), "init_regs": ("x0",)}
        for off in (-7, 0, 3):
            add(op, w, f"{mn} {p}0, [x2, #{off}]" if off != 0 else f"{mn} {p}0, [x2]",
                f"unscaled_{off}", is_write=is_write, access_bytes=sz,
                imm_offset=off, emitted=False, **io_kw)

    return forms


REG_FORMS: List[RegForm] = build_reg_forms()
MEM_FORMS: List[MemForm] = build_mem_forms()
