"""x86-64 LeanQbe-emitted instruction templates, §1.1 coverage matrix, SDM flag-definedness table, and xfails."""

from __future__ import annotations

from dataclasses import dataclass, field
import random
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

import sys
from pathlib import Path

_THIS_DIR = Path(__file__).resolve().parent
_KISA_DIR = _THIS_DIR.parent
if str(_KISA_DIR) not in sys.path:
    sys.path.insert(0, str(_KISA_DIR))

import vectors  # noqa: E402

ALL_FLAGS: Set[str] = {"cf", "pf", "af", "zf", "sf", "of"}
PROBE_FLAGS: Tuple[str, ...] = ("cf", "pf", "zf", "sf", "of")

# Instructions outside Kraken's x64 AST (`Kraken/X64/Syntax.lean`), hence impossible for LeanQbe to emit.
OUT_OF_SCOPE_OPS: List[Dict[str, str]] = [
    {"op": "bt/bts/btr", "reason": "No bit-test constructors in Kraken.X64.Operation"},
    {"op": "cqo/cdq/cwd", "reason": "No sign-extend-to-dx/rdx constructors in Kraken.X64.Operation; LeanQbe uses sarq $63"},
    {"op": "xchg", "reason": "No xchg constructor in Kraken.X64.Operation"},
    {"op": "leave", "reason": "No leave constructor in Kraken.X64.Operation"},
]

# Known Kraken bugs / parser gaps discovered during validation (no edits to Kraken/ allowed in this track).
XFAILS: List[Dict[str, str]] = [
    {
        "id": "x64_parser_lea_nobase_sib",
        "kind": "parser_gap",
        "pattern": r"^lea[lq]?\s+[^,]*\(,[^)]+\),",
        "forms": "lea_nobase_sib_32, lea_nobase_sib_64",
        "repro_seq": "movq $3, %rdi\nlea 4(,%rdi,4), %rcx",
        "note": (
            "Kraken.X64.Parser.Syntax `x64_mem` requires `x64_reg_or_rip` before `,`, so "
            "base-less SIB `disp(,%idx,scale)` emitted by x64LeaArithIns/opShiftIns "
            "(e.g. `lea 4(,%rdi,4), %rcx`, `lea 11(,%rdi,4), %r12`, `lea (,%r8,8), %r12`) "
            "is rejected as unparseable (also noted in PrintATT.lean)."
        ),
    },
    {
        "id": "x64_printatt_nop_n",
        "kind": "printer_bug",
        "pattern": r"^nop\s+\d+$",
        "forms": "nop_n_gt1",
        "repro_seq": "nop 4",
        "note": (
            "Kraken.X64.ATT.operation prints `.nop n` (n>1) as `nop {n}` whereas PrintIntel "
            "prints `.nops {n}`; `as` assembles AT&T `nop 4` as 8-byte `nopl 0x4` (disp32 mem) "
            "while Intel `.nops 4` assembles as 4-byte `nopl (%rax)`, failing att2intel roundtrip. "
            "(Not emitted by LeanQbe, which only uses `.nop 1` / `.p2align`.)"
        ),
    },
]


# Expected Intel SDM architectural flag definedness per form category.
# `defined` includes flags deterministically written OR preserved unchanged from the prelude.
# `undefined` lists flags Intel SDM explicitly leaves undefined.
SDM_FLAG_CLASSES: Dict[str, Dict[str, Set[str]]] = {
    "none_touched": {"defined": set(ALL_FLAGS), "undefined": set()},
    "all_defined": {"defined": set(ALL_FLAGS), "undefined": set()},
    "inc_dec": {"defined": set(ALL_FLAGS), "undefined": set()},
    "adcx": {"defined": set(ALL_FLAGS), "undefined": set()},
    "adox": {"defined": set(ALL_FLAGS), "undefined": set()},
    "logic": {"defined": {"cf", "pf", "zf", "sf", "of"}, "undefined": {"af"}},
    "mul": {"defined": {"cf", "of"}, "undefined": {"pf", "af", "zf", "sf"}},
    "div": {"defined": set(), "undefined": set(ALL_FLAGS)},
    "bitcnt_lz_tz": {"defined": {"cf", "zf"}, "undefined": {"pf", "af", "sf", "of"}},
    "popcnt": {"defined": set(ALL_FLAGS), "undefined": set()},
    "shift_cnt0": {"defined": set(ALL_FLAGS), "undefined": set()},
    "shift_cnt1": {"defined": {"cf", "pf", "zf", "sf", "of"}, "undefined": {"af"}},
    "shift_cnt_mid": {"defined": {"cf", "pf", "zf", "sf"}, "undefined": {"af", "of"}},
    "shift_cnt_ge_w": {"defined": {"pf", "zf", "sf"}, "undefined": {"cf", "af", "of"}},
    "sar_cnt_ge_w": {"defined": {"cf", "pf", "zf", "sf"}, "undefined": {"af", "of"}},
    "rot_cnt0": {"defined": set(ALL_FLAGS), "undefined": set()},
    "rot_cnt1": {"defined": set(ALL_FLAGS), "undefined": set()},
    "rot_cnt_gt1": {"defined": {"cf", "pf", "af", "zf", "sf"}, "undefined": {"of"}},
    "shd_cnt0": {"defined": set(ALL_FLAGS), "undefined": set()},
    "shd_cnt1": {"defined": {"cf", "pf", "zf", "sf", "of"}, "undefined": {"af"}},
    "shd_cnt_mid": {"defined": {"cf", "pf", "zf", "sf"}, "undefined": {"af", "of"}},
    "shd_cnt_gt_w": {"defined": set(), "undefined": set(ALL_FLAGS)},
}


COND_CODES_CANONICAL: Tuple[str, ...] = (
    "o", "no", "c", "nc", "z", "nz", "be", "a",
    "s", "ns", "p", "np", "l", "ge", "le", "g",
)
COND_CODES_ALIASES: Tuple[str, ...] = ("e", "ne", "b", "ae")
ALL_COND_CODES: Tuple[str, ...] = COND_CODES_CANONICAL + COND_CODES_ALIASES

REG_NAMES_64 = {
    "rax": ("rax", "eax", "ax", "al"),
    "rbx": ("rbx", "ebx", "bx", "bl"),
    "rcx": ("rcx", "ecx", "cx", "cl"),
    "rdx": ("rdx", "edx", "dx", "dl"),
    "rsi": ("rsi", "esi", "si", "sil"),
    "rdi": ("rdi", "edi", "di", "dil"),
    "rbp": ("rbp", "ebp", "bp", "bpl"),
    "r8": ("r8", "r8d", "r8w", "r8b"),
    "r9": ("r9", "r9d", "r9w", "r9b"),
    "r10": ("r10", "r10d", "r10w", "r10b"),
    "r11": ("r11", "r11d", "r11w", "r11b"),
    "r12": ("r12", "r12d", "r12w", "r12b"),
    "r13": ("r13", "r13d", "r13w", "r13b"),
    "r14": ("r14", "r14d", "r14w", "r14b"),
    "r15": ("r15", "r15d", "r15w", "r15b"),
}

WIDTH_IDX = {64: 0, 32: 1, 16: 2, 8: 3}
SUFFIX = {8: "b", 16: "w", 32: "l", 64: "q"}


def reg_at_width(reg64: str, width: int) -> str:
    return REG_NAMES_64[reg64][WIDTH_IDX[width]]


@dataclass
class FormCase:
    """One concrete instruction instance (plus optional explicit setup) for Tier-1 validation."""

    form_id: str
    op_class: str
    op: str
    width: int
    operand_kind: str
    line: str
    sdm_class: str
    risk: str = "HIGH"  # HIGH -> full V x F; MED -> reduced V x F
    reg_overrides: Dict[str, int] = field(default_factory=dict)
    mem_addr_override: Optional[int] = None
    vec_kind: str = "int"  # "int" or "f32"
    align16: bool = False
    xfail_id: Optional[str] = None


@dataclass
class ProbeSpec:
    """One definedness-probe target checking Kraken flag definedness vs SDM."""

    probe_id: str
    op: str
    width: int
    sdm_class: str
    line: str
    setup_regs: Dict[str, int] = field(default_factory=dict)


# Complete §1.1 emitted LeanQbe opcode x width catalog for coverage accounting.
SECTION_1_1_REQUIRED: List[Tuple[str, str, int]] = [
    # Moves
    *[("Moves", "mov", w) for w in (8, 16, 32, 64)],
    ("Moves", "movzx_8_32", 32),
    ("Moves", "movzx_16_32", 32),
    ("Moves", "movzx_8_64", 64),
    ("Moves", "movzx_16_64", 64),
    ("Moves", "movsx_8_32", 32),
    ("Moves", "movsx_16_32", 32),
    ("Moves", "movsx_8_64", 64),
    ("Moves", "movsx_16_64", 64),
    ("Moves", "movsx_32_64", 64),
    ("Moves", "lea", 32),
    ("Moves", "lea", 64),
    # Arith
    *[("Arith", op, w) for op in ("add", "sub", "adc", "sbb", "neg", "inc", "dec", "cmp") for w in (8, 16, 32, 64)],
    *[("Arith", op, w) for op in ("adcx", "adox", "mulx") for w in (32, 64)],
    # Mul/Div
    *[("Mul/Div", op, w) for op in ("mul", "imul1", "div", "idiv") for w in (8, 16, 32, 64)],
    *[("Mul/Div", "imul", w) for w in (16, 32, 64)],
    # Logic
    *[("Logic", op, w) for op in ("and", "or", "xor", "not", "test") for w in (8, 16, 32, 64)],
    # Shifts/Rot
    *[("Shifts/rot", op, w) for op in ("shl", "shr", "sar", "rol", "ror", "rcl", "rcr") for w in (8, 16, 32, 64)],
    *[("Shifts/rot", op, w) for op in ("shld", "shrd") for w in (16, 32, 64)],
    *[("Shifts/rot", op, w) for op in ("shlx", "shrx", "sarx", "rorx") for w in (32, 64)],
    # Bit-count / bswap
    ("Bit-count", "bswap", 32),
    ("Bit-count", "bswap", 64),
    *[("Bit-count", op, w) for op in ("lzcnt", "tzcnt", "popcnt") for w in (16, 32, 64)],
    # CC
    ("CC", "setcc", 8),
    *[("CC", "cmovcc", w) for w in (16, 32, 64)],
    # Vector (§1.1)
    *[("Vector", op, w) for op in ("vmovdqu32", "vpaddd", "vprord", "vpsrld", "vpternlogd") for w in (128, 256, 512)],
    *[("Vector", op, 128) for op in ("pshufd", "pshufb", "palignr", "pblendw", "addps", "subps", "vmovq")],
    ("Vector", "vmovIn", 32),
    ("Vector", "vmovIn", 64),
    ("Vector", "vmovOut", 32),
    ("Vector", "vmovOut", 64),
    *[("Vector", op, 128) for op in ("sha256rnds2", "sha256msg1", "sha256msg2")],
]


def _imm_for(width: int, v: int) -> int:
    m = vectors.mask_for_width(width)
    x = v & m
    return vectors.to_signed(x, width)


def generate_probe_specs() -> List[ProbeSpec]:
    """Build representative ProbeSpecs covering every SDM definedness class and count regime."""
    probes: List[ProbeSpec] = []

    def add(pid: str, op: str, w: int, sdm: str, line: str, setup: Optional[Dict[str, int]] = None) -> None:
        probes.append(ProbeSpec(pid, op, w, sdm, line, setup or {}))

    # Flag-preserving & all-defined
    add("mov_q", "mov", 64, "none_touched", "movq %rbx, %rax")
    add("lea_q", "lea", 64, "none_touched", "lea 8(%rbx,%rsi,4), %rax")
    add("cmov_q", "cmovcc", 64, "none_touched", "cmove %rbx, %rax")
    add("setcc", "setcc", 8, "none_touched", "sete %al")
    add("not_q", "not", 64, "none_touched", "notq %rax")
    add("mulx_q", "mulx", 64, "none_touched", "mulx %rbx, %r8, %r9")
    add("bswap_l", "bswap", 32, "none_touched", "bswap %eax")
    add("bswap_q", "bswap", 64, "none_touched", "bswap %rax")
    for op in ("shlx", "shrx", "sarx"):
        add(f"{op}_q", op, 64, "none_touched", f"{op} %rcx, %rbx, %rax")
    add("rorx_q", "rorx", 64, "none_touched", "rorx $7, %rbx, %rax")
    add("vmovdqu32", "vmovdqu32", 128, "none_touched", "vmovdqu32 %xmm1, %xmm2")
    add("vpaddd", "vpaddd", 128, "none_touched", "vpaddd %xmm1, %xmm2, %xmm3")

    for w in (8, 16, 32, 64):
        s = SUFFIX[w]
        r_a = reg_at_width("rax", w)
        r_b = reg_at_width("rbx", w)
        for op in ("add", "sub", "adc", "sbb", "cmp"):
            add(f"{op}_{w}", op, w, "all_defined", f"{op}{s} %{r_b}, %{r_a}")
        for op in ("neg", "inc", "dec"):
            sdm = "all_defined" if op == "neg" else "inc_dec"
            add(f"{op}_{w}", op, w, sdm, f"{op}{s} %{r_a}")
        for op in ("and", "or", "xor", "test"):
            add(f"{op}_{w}", op, w, "logic", f"{op}{s} %{r_b}, %{r_a}")
        add(f"mul_{w}", "mul", w, "mul", f"mul{s} %{r_b}")
        add(f"imul1_{w}", "imul1", w, "mul", f"imul{s} %{r_b}")
        add(f"div_{w}", "div", w, "div", f"div{s} %{r_b}", {"rax": 100, "rdx": 0, "rbx": 7})
        add(f"idiv_{w}", "idiv", w, "div", f"idiv{s} %{r_b}", {"rax": 100, "rdx": 0, "rbx": 7})

    for w in (16, 32, 64):
        s = SUFFIX[w]
        r_a = reg_at_width("rax", w)
        r_b = reg_at_width("rbx", w)
        add(f"imul2_{w}", "imul", w, "mul", f"imul{s} %{r_b}, %{r_a}")
        add(f"imul3_{w}", "imul", w, "mul", f"imul{s} $7, %{r_b}, %{r_a}")
        add(f"lzcnt_{w}", "lzcnt", w, "bitcnt_lz_tz", f"lzcnt %{r_b}, %{r_a}")
        add(f"tzcnt_{w}", "tzcnt", w, "bitcnt_lz_tz", f"tzcnt %{r_b}, %{r_a}")
        add(f"popcnt_{w}", "popcnt", w, "popcnt", f"popcnt %{r_b}, %{r_a}")

    for w in (32, 64):
        r_a = reg_at_width("rax", w)
        r_b = reg_at_width("rbx", w)
        add(f"adcx_{w}", "adcx", w, "adcx", f"adcx %{r_b}, %{r_a}")
        add(f"adox_{w}", "adox", w, "adox", f"adox %{r_b}, %{r_a}")

    for w in (8, 16, 32, 64):
        s = SUFFIX[w]
        r_a = reg_at_width("rax", w)
        for op in ("shl", "shr", "sar"):
            add(f"{op}_{w}_cnt0", op, w, "shift_cnt0", f"{op}{s} $0, %{r_a}")
            add(f"{op}_{w}_cnt1", op, w, "shift_cnt1", f"{op}{s} $1, %{r_a}")
            add(f"{op}_{w}_cnt2", op, w, "shift_cnt_mid", f"{op}{s} $2, %{r_a}")
            add(f"{op}_{w}_cl0", op, w, "shift_cnt0", f"{op}{s} %cl, %{r_a}", {"rcx": 0})
            add(f"{op}_{w}_cl1", op, w, "shift_cnt1", f"{op}{s} %cl, %{r_a}", {"rcx": 1})
            add(f"{op}_{w}_cl3", op, w, "shift_cnt_mid", f"{op}{s} %cl, %{r_a}", {"rcx": 3})
            if w in (8, 16):
                ge_sdm = "sar_cnt_ge_w" if op == "sar" else "shift_cnt_ge_w"
                add(f"{op}_{w}_ge_w", op, w, ge_sdm, f"{op}{s} ${w}, %{r_a}")
        for op in ("rol", "ror", "rcl", "rcr"):
            add(f"{op}_{w}_cnt0", op, w, "rot_cnt0", f"{op}{s} $0, %{r_a}")
            add(f"{op}_{w}_cnt1", op, w, "rot_cnt1", f"{op}{s} $1, %{r_a}")
            add(f"{op}_{w}_cnt3", op, w, "rot_cnt_gt1", f"{op}{s} $3, %{r_a}")
            add(f"{op}_{w}_cl0", op, w, "rot_cnt0", f"{op}{s} %cl, %{r_a}", {"rcx": 0})
            add(f"{op}_{w}_cl1", op, w, "rot_cnt1", f"{op}{s} %cl, %{r_a}", {"rcx": 1})
            add(f"{op}_{w}_cl3", op, w, "rot_cnt_gt1", f"{op}{s} %cl, %{r_a}", {"rcx": 3})

    for w in (16, 32, 64):
        r_a = reg_at_width("rax", w)
        r_b = reg_at_width("rbx", w)
        for op in ("shld", "shrd"):
            add(f"{op}_{w}_cnt0", op, w, "shd_cnt0", f"{op} $0, %{r_b}, %{r_a}")
            add(f"{op}_{w}_cnt1", op, w, "shd_cnt1", f"{op} $1, %{r_b}, %{r_a}")
            add(f"{op}_{w}_cnt4", op, w, "shd_cnt_mid", f"{op} $4, %{r_b}, %{r_a}")
            if w == 16:
                add(f"{op}_16_gt_w", op, 16, "shd_cnt_gt_w", f"{op} $17, %{r_b}, %{r_a}")

    return probes


def generate_template_cases(seed: int = 1, vectors_n: int = 16) -> List[FormCase]:
    """Generate template FormCases covering every §1.1 emitted LeanQbe opcode x width."""
    rng = random.Random(seed ^ 0x9E37_79B9)
    cases: List[FormCase] = []

    def add(
        form_id: str,
        op_class: str,
        op: str,
        width: int,
        operand_kind: str,
        line: str,
        sdm_class: str,
        *,
        risk: str = "HIGH",
        reg_overrides: Optional[Dict[str, int]] = None,
        vec_kind: str = "int",
        align16: bool = False,
        xfail_id: Optional[str] = None,
    ) -> None:
        cases.append(
            FormCase(
                form_id=form_id,
                op_class=op_class,
                op=op,
                width=width,
                operand_kind=operand_kind,
                line=line,
                sdm_class=sdm_class,
                risk=risk,
                reg_overrides=reg_overrides or {},
                vec_kind=vec_kind,
                align16=align16,
                xfail_id=xfail_id,
            )
        )

    # --- 1. Moves (8/16/32/64 reg/imm/mem) ---
    for w in (8, 16, 32, 64):
        s = SUFFIX[w]
        ra, rb = reg_at_width("rax", w), reg_at_width("rbx", w)
        add(f"mov_{w}_rr", "Moves", "mov", w, "reg_reg", f"mov{s} %{rb}, %{ra}", "none_touched", risk="MED")
        imm = _imm_for(w, 0x81 if w == 8 else (0x8001 if w == 16 else -0x1234567))
        add(f"mov_{w}_ir", "Moves", "mov", w, "imm_reg", f"mov{s} ${imm}, %{ra}", "none_touched", risk="MED")
        add(f"mov_{w}_mr", "Moves", "mov", w, "mem_reg", f"mov{s} 8(%rsi), %{ra}", "none_touched")
        add(f"mov_{w}_rm", "Moves", "mov", w, "reg_mem", f"mov{s} %{rb}, 8(%rdi)", "none_touched")
        add(f"mov_{w}_sib_rm", "Moves", "mov", w, "sib_mem", f"mov{s} %{rb}, 4(%rdi,%r8,8)", "none_touched")
        add(f"mov_{w}_im", "Moves", "mov", w, "imm_mem", f"mov{s} ${imm}, 8(%rdi)", "none_touched", risk="MED")
    add("movabs_64_ir", "Moves", "mov", 64, "movabs_imm64", "movabsq $-2401053089206453570, %rax", "none_touched", risk="MED")

    # movzx & movsx (unsuffixed reg->reg + suffixed mem->reg)
    for src_w, dst_w in ((8, 32), (16, 32), (8, 64), (16, 64)):
        ss, sd = SUFFIX[src_w], SUFFIX[dst_w]
        rs, rd = reg_at_width("r11", src_w), reg_at_width("rdi", dst_w)
        op_name = f"movzx_{src_w}_{dst_w}"
        add(f"{op_name}_rr_unsuf", "Moves", op_name, dst_w, "reg_reg", f"movzx %{rs}, %{rd}", "none_touched")
        add(f"{op_name}_rr_suf", "Moves", op_name, dst_w, "reg_reg_suf", f"movz{ss}{sd} %{rs}, %{rd}", "none_touched", risk="MED")
        add(f"{op_name}_mr", "Moves", op_name, dst_w, "mem_reg", f"movz{ss}{sd} 4(%rsi,%r8,1), %{rd}", "none_touched")

    for src_w, dst_w in ((8, 32), (16, 32), (8, 64), (16, 64), (32, 64)):
        ss, sd = SUFFIX[src_w], SUFFIX[dst_w]
        rs, rd = reg_at_width("rbx", src_w), reg_at_width("rax", dst_w)
        op_name = f"movsx_{src_w}_{dst_w}"
        add(f"{op_name}_rr_unsuf", "Moves", op_name, dst_w, "reg_reg", f"movsx %{rs}, %{rd}", "none_touched")
        add(f"{op_name}_rr_suf", "Moves", op_name, dst_w, "reg_reg_suf", f"movs{ss}{sd} %{rs}, %{rd}", "none_touched", risk="MED")
        add(f"{op_name}_mr", "Moves", op_name, dst_w, "mem_reg", f"movs{ss}{sd} -8(%rsi,%r8,2), %{rd}", "none_touched")

    # lea (32 & 64, disp / SIB scales / neg disp / xfail nobase SIB)
    for w in (32, 64):
        rd = reg_at_width("rax", w)
        add(f"lea_{w}_disp", "Moves", "lea", w, "disp", f"lea 12(%rdi), %{rd}", "none_touched")
        add(f"lea_{w}_negdisp", "Moves", "lea", w, "neg_disp", f"lea -48(%rdi), %{rd}", "none_touched", risk="MED")
        for sc in (1, 2, 4, 8):
            add(f"lea_{w}_sib_s{sc}", "Moves", "lea", w, f"sib_s{sc}", f"lea 8(%rdi,%rsi,{sc}), %{rd}", "none_touched")
        add(
            f"lea_{w}_nobase",
            "Moves",
            "lea",
            w,
            "nobase_sib",
            f"lea 4(,%rdi,4), %{rd}",
            "none_touched",
            risk="MED",
            xfail_id="x64_parser_lea_nobase_sib",
        )

    # --- 2. Arith ---
    for w in (8, 16, 32, 64):
        s = SUFFIX[w]
        ra, rb = reg_at_width("rax", w), reg_at_width("rbx", w)
        imm = _imm_for(w, -19 if w != 8 else 0x7F)
        for op, sdm in (("add", "all_defined"), ("sub", "all_defined"), ("adc", "all_defined"), ("sbb", "all_defined")):
            add(f"{op}_{w}_rr", "Arith", op, w, "reg_reg", f"{op}{s} %{rb}, %{ra}", sdm)
            add(f"{op}_{w}_ir", "Arith", op, w, "imm_reg", f"{op}{s} ${imm}, %{ra}", sdm, risk="MED")
            add(f"{op}_{w}_mr", "Arith", op, w, "mem_reg", f"{op}{s} (%rsi), %{ra}", sdm)
            add(f"{op}_{w}_rm", "Arith", op, w, "reg_mem", f"{op}{s} %{rb}, (%rdi)", sdm)
        add(f"cmp_{w}_rr", "Arith", "cmp", w, "reg_reg", f"cmp{s} %{rb}, %{ra}", "all_defined")
        add(f"cmp_{w}_ir", "Arith", "cmp", w, "imm_reg", f"cmp{s} ${imm}, %{ra}", "all_defined", risk="MED")
        add(f"cmp_{w}_mr", "Arith", "cmp", w, "mem_reg", f"cmp{s} (%rsi), %{ra}", "all_defined")
        add(f"cmp_{w}_rm", "Arith", "cmp", w, "reg_mem", f"cmp{s} %{rb}, (%rdi)", "all_defined")
        add(f"cmp_{w}_im", "Arith", "cmp", w, "imm_mem", f"cmp{s} ${imm}, (%rdi)", "all_defined", risk="MED")
        for op, sdm in (("neg", "all_defined"), ("inc", "inc_dec"), ("dec", "inc_dec")):
            add(f"{op}_{w}_r", "Arith", op, w, "reg", f"{op}{s} %{ra}", sdm)
            add(f"{op}_{w}_m", "Arith", op, w, "mem", f"{op}{s} 8(%rdi)", sdm)

    for w in (32, 64):
        ra, rb, rc = reg_at_width("rax", w), reg_at_width("rbx", w), reg_at_width("rcx", w)
        for op in ("adcx", "adox"):
            add(f"{op}_{w}_rr", "Arith", op, w, "reg_reg", f"{op} %{rb}, %{ra}", op)
            add(f"{op}_{w}_mr", "Arith", op, w, "mem_reg", f"{op} (%rsi), %{ra}", op)
        add(f"mulx_{w}_rr", "Arith", "mulx", w, "reg", f"mulx %{rb}, %{ra}, %{rc}", "none_touched")
        add(f"mulx_{w}_mr", "Arith", "mulx", w, "mem", f"mulx (%rsi), %{ra}, %{rc}", "none_touched")
        add(f"mulx_{w}_same_hilo", "Arith", "mulx", w, "alias_hilo", f"mulx %{rb}, %{ra}, %{ra}", "none_touched", risk="MED")
        add(f"mulx_{w}_src_rdx", "Arith", "mulx", w, "alias_rdx", f"mulx %{reg_at_width('rdx', w)}, %{ra}, %{rc}", "none_touched", risk="MED")

    # --- 3. Mul / Div ---
    for w in (8, 16, 32, 64):
        s = SUFFIX[w]
        rb = reg_at_width("rbx", w)
        add(f"mul_{w}_r", "Mul/Div", "mul", w, "reg", f"mul{s} %{rb}", "mul")
        add(f"mul_{w}_m", "Mul/Div", "mul", w, "mem", f"mul{s} (%rsi)", "mul")
        add(f"imul1_{w}_r", "Mul/Div", "imul1", w, "reg", f"imul{s} %{rb}", "mul")
        add(f"imul1_{w}_m", "Mul/Div", "imul1", w, "mem", f"imul{s} (%rsi)", "mul")

    for w in (16, 32, 64):
        s = SUFFIX[w]
        ra, rb = reg_at_width("rax", w), reg_at_width("rbx", w)
        add(f"imul_{w}_rr", "Mul/Div", "imul", w, "reg_reg", f"imul{s} %{rb}, %{ra}", "mul")
        add(f"imul_{w}_mr", "Mul/Div", "imul", w, "mem_reg", f"imul{s} (%rsi), %{ra}", "mul")
        add(f"imul_{w}_irr", "Mul/Div", "imul", w, "imm_reg_reg", f"imul{s} $-13, %{rb}, %{ra}", "mul")
        add(f"imul_{w}_imr", "Mul/Div", "imul", w, "imm_mem_reg", f"imul{s} $10, (%rsi), %{ra}", "mul", risk="MED")

    # Safe div / idiv triples: produce concrete FormCases with explicit non-faulting register values!
    for w in (8, 16, 32, 64):
        s = SUFFIX[w]
        rb = reg_at_width("rbx", w)
        for op, is_signed in (("div", False), ("idiv", True)):
            triples = vectors.safe_x64_div_triples(w, is_signed, max(vectors_n, 8), rng)
            for idx, (hi, lo, dv) in enumerate(triples):
                if w == 8:
                    rax_val = (lo & ~0xFFFF) | ((hi & 0xFF) << 8) | (lo & 0xFF)
                    ov_reg = {"rax": rax_val, "rbx": dv}
                else:
                    ov_reg = {"rdx": hi, "rax": lo, "rbx": dv}
                add(
                    f"{op}_{w}_r_{idx}",
                    "Mul/Div",
                    op,
                    w,
                    "reg",
                    f"{op}{s} %{rb}",
                    "div",
                    risk="HIGH",
                    reg_overrides=ov_reg,
                )
            # Memory operand div/idiv (seed memory via %rsi, set divisor value in %r12? No: set memory from preset in tier1 via mem_override? Wait: use register-staged memory or preset!)
            # Actually, for mem div/idiv we put safe divisor directly as an immediate in prelude? Even simpler:
            # We support safe_div_mem in tier1 via a small pool of safe divisors or mem_value_override!
            # Let's include a concrete safe memory case where `rbx` isn't divisor, `(%rsi)` holds `dv`!
            # Wait: let's encode `mem_value_override` inside reg_overrides using sentinel `"__mem_val__"`? Clean!
            for idx, (hi, lo, dv) in enumerate(triples[: min(8, len(triples))]):
                if w == 8:
                    rax_val = (lo & ~0xFFFF) | ((hi & 0xFF) << 8) | (lo & 0xFF)
                    ov_mem = {"rax": rax_val, "__mem_val__": dv}
                else:
                    ov_mem = {"rdx": hi, "rax": lo, "__mem_val__": dv}
                add(
                    f"{op}_{w}_m_{idx}",
                    "Mul/Div",
                    op,
                    w,
                    "mem",
                    f"{op}{s} (%rsi)",
                    "div",
                    risk="HIGH",
                    reg_overrides=ov_mem,
                )

    # --- 4. Logic ---
    for w in (8, 16, 32, 64):
        s = SUFFIX[w]
        ra, rb = reg_at_width("rax", w), reg_at_width("rbx", w)
        imm = _imm_for(w, 0x5A if w == 8 else -0x1234)
        for op in ("and", "or", "xor"):
            add(f"{op}_{w}_rr", "Logic", op, w, "reg_reg", f"{op}{s} %{rb}, %{ra}", "logic")
            add(f"{op}_{w}_ir", "Logic", op, w, "imm_reg", f"{op}{s} ${imm}, %{ra}", "logic", risk="MED")
            add(f"{op}_{w}_mr", "Logic", op, w, "mem_reg", f"{op}{s} (%rsi), %{ra}", "logic")
            add(f"{op}_{w}_rm", "Logic", op, w, "reg_mem", f"{op}{s} %{rb}, (%rdi)", "logic")
        add(f"xor_{w}_self", "Logic", "xor", w, "zero_idiom", f"xor{s} %{ra}, %{ra}", "logic", risk="MED")
        add(f"not_{w}_r", "Logic", "not", w, "reg", f"not{s} %{ra}", "none_touched", risk="MED")
        add(f"not_{w}_m", "Logic", "not", w, "mem", f"not{s} (%rdi)", "none_touched", risk="MED")
        add(f"test_{w}_rr", "Logic", "test", w, "reg_reg", f"test{s} %{rb}, %{ra}", "logic")
        add(f"test_{w}_ir", "Logic", "test", w, "imm_reg", f"test{s} ${imm}, %{ra}", "logic", risk="MED")
        add(f"test_{w}_mr", "Logic", "test", w, "mem_reg", f"test{s} %{rb}, (%rsi)", "logic")
        add(f"test_{w}_im", "Logic", "test", w, "imm_mem", f"test{s} ${imm}, (%rsi)", "logic", risk="MED")

    # --- 5. Shifts & Rotates ---
    for w in (8, 16, 32, 64):
        s = SUFFIX[w]
        ra = reg_at_width("rax", w)
        for op in ("shl", "shr", "sar"):
            add(f"{op}_{w}_imm0", "Shifts/rot", op, w, "imm0", f"{op}{s} $0, %{ra}", "shift_cnt0", risk="MED")
            add(f"{op}_{w}_imm1", "Shifts/rot", op, w, "imm1", f"{op}{s} $1, %{ra}", "shift_cnt1")
            add(f"{op}_{w}_imm_mid", "Shifts/rot", op, w, "imm_mid", f"{op}{s} ${w - 1}, %{ra}", "shift_cnt_mid")
            if w in (8, 16):
                ge_sdm = "sar_cnt_ge_w" if op == "sar" else "shift_cnt_ge_w"
                add(f"{op}_{w}_imm_w", "Shifts/rot", op, w, "imm_ge_w", f"{op}{s} ${w}, %{ra}", ge_sdm)
                add(f"{op}_{w}_imm_31", "Shifts/rot", op, w, "imm_31", f"{op}{s} $31, %{ra}", ge_sdm, risk="MED")
            # %cl forms across count regimes
            cl_cases = [(0, "shift_cnt0"), (1, "shift_cnt1"), (w - 1, "shift_cnt_mid"), (63 if w == 64 else 31, "sar_cnt_ge_w" if (op == "sar" and w in (8, 16)) else ("shift_cnt_ge_w" if w in (8, 16) else "shift_cnt_mid"))]
            for cnt, c_sdm in cl_cases:
                add(f"{op}_{w}_cl_{cnt}", "Shifts/rot", op, w, f"cl_{cnt}", f"{op}{s} %cl, %{ra}", c_sdm, reg_overrides={"rcx": cnt | (0xDEAD_BEEF_CAFE_0000 if cnt < 64 else 0)})
            add(f"{op}_{w}_mem_imm1", "Shifts/rot", op, w, "mem_imm1", f"{op}{s} $1, (%rdi)", "shift_cnt1", risk="MED")
            add(f"{op}_{w}_mem_cl3", "Shifts/rot", op, w, "mem_cl", f"{op}{s} %cl, (%rdi)", "shift_cnt_mid", risk="MED", reg_overrides={"rcx": 3})

        for op in ("rol", "ror", "rcl", "rcr"):
            add(f"{op}_{w}_imm0", "Shifts/rot", op, w, "imm0", f"{op}{s} $0, %{ra}", "rot_cnt0", risk="MED")
            add(f"{op}_{w}_imm1", "Shifts/rot", op, w, "imm1", f"{op}{s} $1, %{ra}", "rot_cnt1")
            add(f"{op}_{w}_imm_mid", "Shifts/rot", op, w, "imm_mid", f"{op}{s} ${w - 1}, %{ra}", "rot_cnt_gt1")
            if w == 8 and op in ("rol", "ror"):
                add(f"{op}_8_imm8", "Shifts/rot", op, 8, "imm8_wrap", f"{op}b $8, %{ra}", "rot_cnt_gt1")
            if w == 8 and op in ("rcl", "rcr"):
                add(f"{op}_8_imm9", "Shifts/rot", op, 8, "imm9_wrap", f"{op}b $9, %{ra}", "rot_cnt_gt1")
            if w == 16 and op in ("rol", "ror"):
                add(f"{op}_16_imm8", "Shifts/rot", op, 16, "bswap16_rol8", f"{op}w $8, %{ra}", "rot_cnt_gt1")
            for cnt, c_sdm in ((0, "rot_cnt0"), (1, "rot_cnt1"), (5, "rot_cnt_gt1"), (w + 1, "rot_cnt_gt1")):
                add(f"{op}_{w}_cl_{cnt}", "Shifts/rot", op, w, f"cl_{cnt}", f"{op}{s} %cl, %{ra}", c_sdm, reg_overrides={"rcx": cnt})
            add(f"{op}_{w}_mem_imm1", "Shifts/rot", op, w, "mem_imm1", f"{op}{s} $1, (%rdi)", "rot_cnt1", risk="MED")

    for w in (16, 32, 64):
        ra, rb = reg_at_width("rax", w), reg_at_width("rbx", w)
        for op in ("shld", "shrd"):
            add(f"{op}_{w}_imm0", "Shifts/rot", op, w, "imm0", f"{op} $0, %{rb}, %{ra}", "shd_cnt0", risk="MED")
            add(f"{op}_{w}_imm1", "Shifts/rot", op, w, "imm1", f"{op} $1, %{rb}, %{ra}", "shd_cnt1")
            add(f"{op}_{w}_imm_mid", "Shifts/rot", op, w, "imm_mid", f"{op} ${w // 2}, %{rb}, %{ra}", "shd_cnt_mid")
            add(f"{op}_{w}_imm_w", "Shifts/rot", op, w, "imm_w", f"{op} ${w if w < 64 else 63}, %{rb}, %{ra}", "shd_cnt_mid")
            for cnt, c_sdm in ((0, "shd_cnt0"), (1, "shd_cnt1"), (w // 2, "shd_cnt_mid")):
                add(f"{op}_{w}_cl_{cnt}", "Shifts/rot", op, w, f"cl_{cnt}", f"{op} %cl, %{rb}, %{ra}", c_sdm, reg_overrides={"rcx": cnt})
            add(f"{op}_{w}_mem_imm", "Shifts/rot", op, w, "mem_imm", f"{op} $5, %{rb}, (%rdi)", "shd_cnt_mid", risk="MED")

    for w in (32, 64):
        ra, rb, rc = reg_at_width("rax", w), reg_at_width("rbx", w), reg_at_width("rcx", w)
        for op in ("shlx", "shrx", "sarx"):
            add(f"{op}_{w}_rr", "Shifts/rot", op, w, "reg", f"{op} %{rc}, %{rb}, %{ra}", "none_touched")
            add(f"{op}_{w}_mr", "Shifts/rot", op, w, "mem", f"{op} %{rc}, (%rsi), %{ra}", "none_touched")
            for cnt in (0, 1, w - 1, w, 63, 255):
                add(f"{op}_{w}_cnt{cnt}", "Shifts/rot", op, w, f"cnt_{cnt}", f"{op} %{rc}, %{rb}, %{ra}", "none_touched", risk="MED", reg_overrides={"rcx": cnt})
        for imm in (0, 1, 7, w - 1, w % 64, 63):
            add(f"rorx_{w}_imm{imm}", "Shifts/rot", "rorx", w, f"reg_imm{imm}", f"rorx ${imm}, %{rb}, %{ra}", "none_touched")
        add(f"rorx_{w}_mr", "Shifts/rot", "rorx", w, "mem", f"rorx $13, (%rsi), %{ra}", "none_touched")

    # --- 6. Bit-count / bswap ---
    for w in (32, 64):
        add(f"bswap_{w}", "Bit-count", "bswap", w, "reg", f"bswap %{reg_at_width('rax', w)}", "none_touched")
    for w in (16, 32, 64):
        ra, rb = reg_at_width("rax", w), reg_at_width("rbx", w)
        for op, sdm in (("lzcnt", "bitcnt_lz_tz"), ("tzcnt", "bitcnt_lz_tz"), ("popcnt", "popcnt")):
            add(f"{op}_{w}_rr", "Bit-count", op, w, "reg", f"{op} %{rb}, %{ra}", sdm)
            add(f"{op}_{w}_mr", "Bit-count", op, w, "mem", f"{op} (%rsi), %{ra}", sdm)

    # --- 7. CC (setcc, cmovcc across all 16 codes + aliases) ---
    for cc in ALL_COND_CODES:
        add(f"setcc_{cc}_r", "CC", "setcc", 8, f"reg_{cc}", f"set{cc} %r12b", "none_touched", risk="MED")
        add(f"setcc_{cc}_m", "CC", "setcc", 8, f"mem_{cc}", f"set{cc} (%rdi)", "none_touched", risk="MED")
    for w in (16, 32, 64):
        ra, rb = reg_at_width("rax", w), reg_at_width("rbx", w)
        for cc in COND_CODES_CANONICAL:
            add(f"cmovcc_{w}_{cc}_rr", "CC", "cmovcc", w, f"reg_{cc}", f"cmov{cc} %{rb}, %{ra}", "none_touched", risk="MED")
            add(f"cmovcc_{w}_{cc}_mr", "CC", "cmovcc", w, f"mem_{cc}", f"cmov{cc} (%rsi), %{ra}", "none_touched", risk="MED")

    # --- 8. Vector (§1.1) ---
    for w, pfx in ((128, "xmm"), (256, "ymm"), (512, "zmm")):
        add(f"vmovdqu32_{w}_rr", "Vector", "vmovdqu32", w, "reg_reg", f"vmovdqu32 %{pfx}1, %{pfx}2", "none_touched", risk="MED")
        add(f"vmovdqu32_{w}_mr", "Vector", "vmovdqu32", w, "mem_reg", f"vmovdqu32 (%rsi), %{pfx}2", "none_touched", risk="MED")
        add(f"vmovdqu32_{w}_rm", "Vector", "vmovdqu32", w, "reg_mem", f"vmovdqu32 %{pfx}1, (%rdi)", "none_touched", risk="MED")
        add(f"vpaddd_{w}_rrr", "Vector", "vpaddd", w, "reg_reg", f"vpaddd %{pfx}1, %{pfx}2, %{pfx}3", "none_touched", risk="MED")
        add(f"vpaddd_{w}_mrr", "Vector", "vpaddd", w, "mem_reg", f"vpaddd (%rsi), %{pfx}2, %{pfx}3", "none_touched", risk="MED")
        for cnt in (0, 1, 16, 31, 33):
            add(f"vprord_{w}_i{cnt}", "Vector", "vprord", w, f"reg_imm{cnt}", f"vprord ${cnt}, %{pfx}1, %{pfx}2", "none_touched", risk="MED")
            add(f"vpsrld_{w}_i{cnt}", "Vector", "vpsrld", w, f"reg_imm{cnt}", f"vpsrld ${cnt}, %{pfx}1, %{pfx}2", "none_touched", risk="MED")
        add(f"vprord_{w}_mr", "Vector", "vprord", w, "mem", f"vprord $7, (%rsi), %{pfx}2", "none_touched", risk="MED")
        add(f"vpsrld_{w}_mr", "Vector", "vpsrld", w, "mem", f"vpsrld $7, (%rsi), %{pfx}2", "none_touched", risk="MED")
        for imm in (0x00, 0x33, 0x3C, 0xC0, 0xCA, 0xFC, 0xFE, 0xFF):
            add(f"vpternlogd_{w}_i{imm:02x}", "Vector", "vpternlogd", w, f"reg_imm{imm:02x}", f"vpternlogd ${imm}, %{pfx}1, %{pfx}2, %{pfx}3", "none_touched", risk="MED")
        add(f"vpternlogd_{w}_mr", "Vector", "vpternlogd", w, "mem", f"vpternlogd $0xca, (%rsi), %{pfx}2, %{pfx}3", "none_touched", risk="MED")

    # Legacy 128-bit SSE (remember non-unaligned SSE memory requires 16-byte alignment!)
    for imm in (0x00, 0x39, 0x4E, 0x93, 0xE4):
        add(f"pshufd_r_i{imm:02x}", "Vector", "pshufd", 128, f"reg_imm{imm:02x}", f"pshufd ${imm}, %xmm1, %xmm2", "none_touched", risk="MED")
    add("pshufd_m", "Vector", "pshufd", 128, "mem", "pshufd $0x4e, (%rsi), %xmm2", "none_touched", risk="MED", align16=True)
    add("pshufb_r", "Vector", "pshufb", 128, "reg", "pshufb %xmm1, %xmm2", "none_touched", risk="MED")
    add("pshufb_m", "Vector", "pshufb", 128, "mem", "pshufb (%rsi), %xmm2", "none_touched", risk="MED", align16=True)
    for imm in (0, 1, 8, 15, 16, 17):
        add(f"palignr_r_i{imm}", "Vector", "palignr", 128, f"reg_imm{imm}", f"palignr ${imm}, %xmm1, %xmm2", "none_touched", risk="MED")
    add("palignr_m", "Vector", "palignr", 128, "mem", "palignr $8, (%rsi), %xmm2", "none_touched", risk="MED", align16=True)
    for imm in (0x00, 0x55, 0xAA, 0xF0, 0xFF):
        add(f"pblendw_r_i{imm:02x}", "Vector", "pblendw", 128, f"reg_imm{imm:02x}", f"pblendw ${imm}, %xmm1, %xmm2", "none_touched", risk="MED")
    add("pblendw_m", "Vector", "pblendw", 128, "mem", "pblendw $0xf0, (%rsi), %xmm2", "none_touched", risk="MED", align16=True)
    for op in ("addps", "subps"):
        add(f"{op}_r", "Vector", op, 128, "reg", f"{op} %xmm1, %xmm2", "none_touched", risk="MED", vec_kind="f32")
        add(f"{op}_m", "Vector", op, 128, "mem", f"{op} (%rsi), %xmm2", "none_touched", risk="MED", vec_kind="f32", align16=True)

    # VEX GP <-> XMM moves
    add("vmovIn_32_r", "Vector", "vmovIn", 32, "reg", "vmovd %ebx, %xmm2", "none_touched", risk="MED")
    add("vmovIn_32_m", "Vector", "vmovIn", 32, "mem", "vmovd (%rsi), %xmm2", "none_touched", risk="MED")
    add("vmovIn_64_r", "Vector", "vmovIn", 64, "reg", "vmovq %rbx, %xmm2", "none_touched", risk="MED")
    add("vmovIn_64_m", "Vector", "vmovIn", 64, "mem", "vmovq (%rsi), %xmm2", "none_touched", risk="MED")
    add("vmovOut_32_r", "Vector", "vmovOut", 32, "reg", "vmovd %xmm1, %eax", "none_touched", risk="MED")
    add("vmovOut_32_m", "Vector", "vmovOut", 32, "mem", "vmovd %xmm1, (%rdi)", "none_touched", risk="MED")
    add("vmovOut_64_r", "Vector", "vmovOut", 64, "reg", "vmovq %xmm1, %rax", "none_touched", risk="MED")
    add("vmovOut_64_m", "Vector", "vmovOut", 64, "mem", "vmovq %xmm1, (%rdi)", "none_touched", risk="MED")
    add("vmovq_rr", "Vector", "vmovq", 128, "reg", "vmovq %xmm1, %xmm2", "none_touched", risk="MED")

    # SHA extensions
    add("sha256rnds2_r", "Vector", "sha256rnds2", 128, "reg", "sha256rnds2 %xmm0, %xmm1, %xmm2", "none_touched", risk="MED")
    add("sha256rnds2_m", "Vector", "sha256rnds2", 128, "mem", "sha256rnds2 %xmm0, (%rsi), %xmm2", "none_touched", risk="MED", align16=True)
    add("sha256msg1_r", "Vector", "sha256msg1", 128, "reg", "sha256msg1 %xmm1, %xmm2", "none_touched", risk="MED")
    add("sha256msg1_m", "Vector", "sha256msg1", 128, "mem", "sha256msg1 (%rsi), %xmm2", "none_touched", risk="MED", align16=True)
    add("sha256msg2_r", "Vector", "sha256msg2", 128, "reg", "sha256msg2 %xmm1, %xmm2", "none_touched", risk="MED")
    add("sha256msg2_m", "Vector", "sha256msg2", 128, "mem", "sha256msg2 (%rsi), %xmm2", "none_touched", risk="MED", align16=True)

    return cases
