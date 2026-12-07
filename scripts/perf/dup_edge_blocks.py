#!/usr/bin/env python3
"""Detect duplicate edge-split blocks, trampolines, and cold-block layout inefficiencies.

Works across both x86-64 and AArch64 on `.s` assembly files, `.o` object files,
or `objdump -d` disassembly dumps. Pure Python 3 stdlib only.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import json
import pathlib
import re
import sys
from typing import Any

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import asm_census as ac  # noqa: E402

_ASM_LABEL_RE = re.compile(r"^([A-Za-z0-9_.$@?]+):\s*(?:#.*|//.*)?$")
_DIRECTIVE_RE = re.compile(r"^\s*\.[A-Za-z_]")
_BRANCH_TARGET_HEX_RE = re.compile(r"\b0x([0-9a-fA-F]+)\b")
_X64_RET_REGS = ("eax", "rax", "edx", "rdx")
_A64_RET_REGS = ("w0", "x0", "w1", "x1")


@dataclass
class RawInsn:
    """Normalized instruction in either `.s` or `objdump -d` stream."""

    loc: int  # byte address (for objdump) or sequential index (for .s)
    size: int
    mnemonic: str
    operands: str
    raw_operands: str
    is_nop: bool = False
    is_data: bool = False
    label_before: str | None = None
    align_nop_bytes: int = 0
    align_nop_insns: int = 0


@dataclass
class BasicBlock:
    """Single-entry basic block in linear code layout order."""

    idx: int
    label: str
    start_loc: int
    insns: list[RawInsn] = field(default_factory=list)
    leading_nop_bytes: int = 0
    leading_nop_insns: int = 0
    fallthrough_from_prev: bool = False
    term_kind: str = "fallthrough"  # fallthrough|uncond|cond|indirect|ret|hlt
    cond_target: str | None = None
    uncond_target: str | None = None

    @property
    def active_insns(self) -> list[RawInsn]:
        return [i for i in self.insns if not i.is_nop and not i.is_data]

    @property
    def byte_size(self) -> int:
        return sum(i.size for i in self.insns)

    @property
    def active_bytes(self) -> int:
        return sum(i.size for i in self.insns if not i.is_nop and not i.is_data)


@dataclass
class FuncLayoutFindings:
    """Layout and CFG inefficiency counts for one function."""

    name: str
    arch: str
    blocks: int = 0
    insns: int = 0
    text_bytes: int = 0
    jump_trampolines: int = 0
    copy_trampolines: int = 0
    copy_trampoline_insns: int = 0
    copy_trampoline_bytes: int = 0
    const_ret_trampolines: int = 0
    jump_chains: int = 0
    fallthrough_jumps: int = 0
    fallthrough_jump_bytes: int = 0
    missed_branch_inversions: int = 0
    loop_bottom_uncond_backedges: int = 0
    dup_block_groups: int = 0
    dup_block_instances: int = 0
    dup_block_bytes: int = 0
    dup_edge_splits: int = 0
    dup_ret_epilogues: int = 0
    cold_inline_blocks: int = 0
    cold_inline_bytes: int = 0
    fallthrough_align_nops: int = 0
    fallthrough_align_nop_bytes: int = 0

    def add_from(self, other: FuncLayoutFindings) -> None:
        for k in (
            "blocks", "insns", "text_bytes",
            "jump_trampolines", "copy_trampolines", "copy_trampoline_insns",
            "copy_trampoline_bytes", "const_ret_trampolines",
            "jump_chains", "fallthrough_jumps", "fallthrough_jump_bytes",
            "missed_branch_inversions", "loop_bottom_uncond_backedges",
            "dup_block_groups", "dup_block_instances", "dup_block_bytes",
            "dup_edge_splits", "dup_ret_epilogues",
            "cold_inline_blocks", "cold_inline_bytes",
            "fallthrough_align_nops", "fallthrough_align_nop_bytes",
        ):
            setattr(self, k, getattr(self, k) + getattr(other, k))


def _is_x64_branch_mnem(m: str) -> bool:
    return m in ("jmp", "jmpq") or m in ac._X64_JCC


def _is_a64_cond_br(m: str) -> bool:
    return m.startswith("b.") or m in ac._A64_COND_BR


def _extract_target_from_objdump(arch: str, mnem: str, raw_ops: str) -> str | None:
    """Extract hex target label `0x<addr>` from an objdump branch operand."""
    if arch == "x86_64":
        if "*" in raw_ops:
            return None
        m = _BRANCH_TARGET_HEX_RE.search(raw_ops)
        return f"0x{int(m.group(1), 16):x}" if m else None
    # AArch64: `b 0x40`, `b.eq 0x2e4`, `cbz x0, 0x40`, `tbz w4, #0x0, 0x5c`
    last = raw_ops.split(",")[-1].strip()
    m = _BRANCH_TARGET_HEX_RE.search(last)
    return f"0x{int(m.group(1), 16):x}" if m else None


def _extract_target_from_asm(arch: str, mnem: str, ops: str) -> str | None:
    """Extract symbolic target label from `.s` branch instruction."""
    cleaned = re.sub(r"\s*(?:#|//).*$", "", ops).strip()
    if arch == "x86_64":
        if not cleaned or cleaned.startswith("*"):
            return None
        return cleaned.split()[0]
    last = cleaned.split(",")[-1].strip()
    return last if last and not last.startswith("[") else None


def _is_copy_or_imm_move(arch: str, insn: RawInsn) -> bool:
    m = insn.mnemonic
    ops = insn.operands.lower()
    if arch == "x86_64":
        if m in ac._X64_REG_MOV or m in ac._X64_EXT_MOV:
            parts = ac._split_x64_operands(ops)
            if len(parts) == 2 and ac._is_x64_gpr(parts[1]):
                return ac._is_x64_gpr(parts[0]) or parts[0].startswith("$")
        if m in ("xor", "xorl", "xorq"):
            parts = ac._split_x64_operands(ops)
            return len(parts) == 2 and parts[0] == parts[1] and ac._is_x64_gpr(parts[0])
        return False
    parts = [p.strip() for p in ops.split(",")] if ops else []
    if m in ("mov", "movz", "movn", "movk"):
        return True
    if m == "orr" and len(parts) == 3 and parts[1] in ("xzr", "wzr"):
        return True
    if m in ("add", "sub") and len(parts) == 3 and parts[2] in ("#0", "#0x0"):
        return True
    if m in ac._A64_EXT:
        return True
    return False


def _is_ret_const_move(arch: str, insn: RawInsn) -> bool:
    if not _is_copy_or_imm_move(arch, insn):
        return False
    ops = insn.operands.lower()
    if arch == "x86_64":
        parts = ac._split_x64_operands(ops)
        return bool(parts) and any(parts[-1].lstrip("%") == r for r in _X64_RET_REGS)
    parts = [p.strip() for p in ops.split(",")]
    return bool(parts) and any(parts[0] == r for r in _A64_RET_REGS)


def _is_trap_or_abort(arch: str, insn: RawInsn) -> bool:
    m = insn.mnemonic
    if m in ("ud2", "hlt", "brk", "int3"):
        return True
    if m in ("call", "callq", "bl", "jmp", "jmpq", "b"):
        low = insn.raw_operands.lower()
        return any(tok in low for tok in ("panic", "abort", "trap", "__assert"))
    return False


def _parse_objdump_functions(
    disasm_text: str,
    arch: str,
    include_fns: set[str] | None = None,
    exclude_fns: set[str] | None = None,
) -> dict[str, tuple[list[RawInsn], set[str]]]:
    """Parse `objdump -d` into `{fn_name: (insns, internal_target_labels)}`."""
    funcs: dict[str, tuple[list[RawInsn], set[str]]] = {}
    in_text = True
    saw_section = False
    cur_fn: str | None = None
    in_data_map = False
    last_insn: RawInsn | None = None

    for raw_line in disasm_text.splitlines():
        line = raw_line.rstrip("\r\n")
        msec = ac._SECTION_RE.match(line)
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
        mf = ac._FUNC_HDR_RE.match(line)
        if mf:
            sym = mf.group(1)
            if ac._MAPPING_SYM_RE.match(sym):
                in_data_map = sym.startswith("$d")
                last_insn = None
                continue
            in_data_map = False
            cur_fn = sym
            last_insn = None
            if (include_fns is None or sym in include_fns) and (exclude_fns is None or sym not in exclude_fns):
                funcs.setdefault(sym, ([], set()))
            continue

        mins = ac._INSN_LINE_RE.match(line)
        if not mins or cur_fn is None or cur_fn not in funcs:
            continue
        addr = int(mins.group(1), 16)
        rest = mins.group(2)
        if ac._HEX_ONLY_RE.match(rest) and last_insn is not None:
            last_insn.size += ac._hex_byte_count(rest)
            continue
        if "\t" in rest:
            hex_part, asm_part = rest.split("\t", 1)
        else:
            mh = ac._HEX_SPLIT_RE.match(rest)
            if not mh:
                continue
            hex_part, asm_part = mh.group(1), mh.group(2)
        sz = ac._hex_byte_count(hex_part)
        if sz == 0:
            continue
        mnem, ops = ac._strip_disasm_annotations(asm_part, arch=arch)
        is_data = in_data_map or (mnem in ac._DATA_MNEMONICS)
        is_nop = (not is_data) and (
            mnem in ("nop", "nopw", "nopl", "nopq")
            or (arch == "x86_64" and mnem in ("xchg", "xchgw") and ops in ("%ax, %ax", "%ax,%ax"))
        )
        raw_ops = re.sub(r"\s+//.*$", "", asm_part.split(None, 1)[1] if len(asm_part.split(None, 1)) > 1 else "").strip()
        rec = RawInsn(
            loc=addr, size=sz, mnemonic=mnem, operands=ops, raw_operands=raw_ops,
            is_nop=is_nop, is_data=is_data,
        )
        insns, targets = funcs[cur_fn]
        insns.append(rec)
        last_insn = rec
        if not is_data and not is_nop:
            if (arch == "x86_64" and _is_x64_branch_mnem(mnem)) or (
                arch == "aarch64" and (mnem == "b" or _is_a64_cond_br(mnem))
            ):
                tgt = _extract_target_from_objdump(arch, mnem, raw_ops)
                if tgt is not None:
                    targets.add(tgt)
    return funcs


def _parse_asm_functions(
    asm_text: str,
    arch: str,
    include_fns: set[str] | None = None,
    exclude_fns: set[str] | None = None,
) -> dict[str, tuple[list[RawInsn], set[str]]]:
    """Parse `.s` assembly directly into `{fn_name: (insns, internal_target_labels)}`."""
    funcs: dict[str, tuple[list[RawInsn], set[str]]] = {}
    in_text = True
    cur_fn: str | None = None
    pending_label: str | None = None
    seq = 0
    fn_insns: list[RawInsn] = []
    fn_targets: set[str] = set()
    all_labels_in_fn: set[str] = set()

    def flush_fn() -> None:
        nonlocal fn_insns, fn_targets, all_labels_in_fn
        if cur_fn is not None and (include_fns is None or cur_fn in include_fns) and (exclude_fns is None or cur_fn not in exclude_fns):
            funcs[cur_fn] = (fn_insns, fn_targets & all_labels_in_fn)
        fn_insns = []
        fn_targets = set()
        all_labels_in_fn = set()

    for raw_line in asm_text.splitlines():
        s = raw_line.strip()
        if not s or s.startswith(("#", "//", "/*")):
            continue
        if s.startswith(".section") or s == ".text" or s in (".data", ".rodata", ".bss"):
            if s == ".text" or s.startswith(".section\t.text") or s.startswith(".section .text"):
                in_text = True
            else:
                flush_fn()
                cur_fn = None
                in_text = False
            continue
        if not in_text:
            continue
        ml = _ASM_LABEL_RE.match(s)
        if ml:
            lbl = ml.group(1)
            is_local = lbl.startswith(".L") or ".L" in lbl
            if not is_local:
                flush_fn()
                cur_fn = lbl
                pending_label = lbl
            else:
                pending_label = lbl
                all_labels_in_fn.add(lbl)
            continue
        if _DIRECTIVE_RE.match(s):
            if s.startswith((".quad", ".word", ".long", ".byte", ".short")):
                if cur_fn is not None:
                    sz = 8 if s.startswith(".quad") else 4 if s.startswith((".word", ".long")) else 2 if s.startswith(".short") else 1
                    fn_insns.append(RawInsn(loc=seq, size=sz, mnemonic=".data", operands=s, raw_operands=s, is_data=True, label_before=pending_label))
                    pending_label = None
                    seq += 1
            continue
        if cur_fn is None:
            continue
        mnem, ops = ac._strip_disasm_annotations(s, arch=arch)
        if not mnem:
            continue
        is_nop = mnem in ("nop", "nopw", "nopl", "nopq")
        est_sz = 4 if arch == "aarch64" else 3
        rec = RawInsn(
            loc=seq, size=est_sz, mnemonic=mnem, operands=ops, raw_operands=ops,
            is_nop=is_nop, label_before=pending_label,
        )
        pending_label = None
        seq += 1
        fn_insns.append(rec)
        if not is_nop:
            if (arch == "x86_64" and _is_x64_branch_mnem(mnem)) or (
                arch == "aarch64" and (mnem == "b" or _is_a64_cond_br(mnem))
            ):
                tgt = _extract_target_from_asm(arch, mnem, ops)
                if tgt is not None:
                    fn_targets.add(tgt)
    flush_fn()
    return funcs


def _build_basic_blocks(
    fn_name: str,
    arch: str,
    insns: list[RawInsn],
    target_addrs_or_labels: set[str],
    from_asm: bool,
) -> list[BasicBlock]:
    """Split a function's linear instruction stream into ordered `BasicBlock`s."""
    # Filter out literal-pool data words while recording leader positions.
    code_insns = [i for i in insns if not i.is_data]
    if not code_insns:
        return []

    def loc_key(i: RawInsn) -> str:
        return i.label_before if (from_asm and i.label_before) else f"0x{i.loc:x}"

    def is_term(i: RawInsn) -> tuple[str, str | None]:
        m = i.mnemonic
        if arch == "x86_64":
            if m in ("jmp", "jmpq"):
                if i.operands.startswith("*"):
                    return ("indirect", None)
                tgt = _extract_target_from_asm(arch, m, i.raw_operands) if from_asm else _extract_target_from_objdump(arch, m, i.raw_operands)
                return ("uncond", tgt)
            if m in ac._X64_JCC:
                tgt = _extract_target_from_asm(arch, m, i.raw_operands) if from_asm else _extract_target_from_objdump(arch, m, i.raw_operands)
                return ("cond", tgt)
            if m in ("ret", "retq"):
                return ("ret", None)
            if m in ("hlt", "ud2"):
                return ("hlt", None)
            return ("", None)
        if m == "b":
            tgt = _extract_target_from_asm(arch, m, i.raw_operands) if from_asm else _extract_target_from_objdump(arch, m, i.raw_operands)
            return ("uncond", tgt)
        if _is_a64_cond_br(m):
            tgt = _extract_target_from_asm(arch, m, i.raw_operands) if from_asm else _extract_target_from_objdump(arch, m, i.raw_operands)
            return ("cond", tgt)
        if m == "br":
            return ("indirect", None)
        if m == "ret":
            ops_l = i.operands.lower()
            return ("indirect", None) if (ops_l and ops_l not in ("x30", "lr")) else ("ret", None)
        if m == "brk":
            return ("hlt", None)
        return ("", None)

    # First pass: group trailing NOPs attached before a target leader onto that leader block.
    blocks: list[BasicBlock] = []
    cur_insns: list[RawInsn] = []
    cur_label = fn_name if from_asm else f"0x{code_insns[0].loc:x}"
    cur_start = code_insns[0].loc
    pending_nops: list[RawInsn] = []

    def finish_block(term_kind: str, cond_t: str | None, uncond_t: str | None) -> None:
        nonlocal cur_insns
        if not cur_insns:
            return
        idx = len(blocks)
        fall = (idx > 0) and (blocks[-1].term_kind in ("fallthrough", "cond"))
        lead_nop_b = sum(i.size for i in cur_insns if i.is_nop and i.loc < next((x.loc for x in cur_insns if not x.is_nop), 1 << 60))
        lead_nop_n = sum(1 for i in cur_insns if i.is_nop and i.loc < next((x.loc for x in cur_insns if not x.is_nop), 1 << 60))
        blocks.append(BasicBlock(
            idx=idx,
            label=cur_label,
            start_loc=cur_start,
            insns=cur_insns,
            leading_nop_bytes=lead_nop_b,
            leading_nop_insns=lead_nop_n,
            fallthrough_from_prev=fall,
            term_kind=term_kind,
            cond_target=cond_t,
            uncond_target=uncond_t,
        ))
        cur_insns = []

    for insn in code_insns:
        if insn.is_nop:
            # Hold NOPs so if the next non-NOP instruction starts a target block, the NOPs belong to its alignment.
            if from_asm and insn.label_before and cur_insns:
                finish_block("fallthrough", None, None)
                cur_label = insn.label_before
                cur_start = insn.loc
            pending_nops.append(insn)
            continue

        is_leader = False
        lk = loc_key(insn)
        if not cur_insns and not pending_nops:
            is_leader = False
        elif from_asm:
            if insn.label_before and (insn.label_before in target_addrs_or_labels or cur_insns):
                is_leader = True
        else:
            addr_lbl = f"0x{insn.loc:x}"
            if addr_lbl in target_addrs_or_labels and (cur_insns or pending_nops):
                is_leader = True

        if is_leader and cur_insns:
            finish_block("fallthrough", None, None)
            cur_label = lk
            cur_start = insn.loc
        elif not cur_insns:
            cur_label = lk
            cur_start = pending_nops[0].loc if pending_nops else insn.loc

        if pending_nops:
            cur_insns.extend(pending_nops)
            pending_nops = []
        cur_insns.append(insn)

        tk, tgt = is_term(insn)
        if tk:
            if tk == "cond":
                finish_block("cond", tgt, None)
            elif tk == "uncond":
                finish_block("uncond", None, tgt)
            else:
                finish_block(tk, None, None)

    if pending_nops:
        cur_insns.extend(pending_nops)
    if cur_insns:
        finish_block("fallthrough", None, None)
    return blocks


def analyze_function_layout(
    fn_name: str,
    arch: str,
    insns: list[RawInsn],
    targets: set[str],
    from_asm: bool,
) -> FuncLayoutFindings:
    """Detect trampolines, duplicate blocks, jump chains, fallthrough jumps, and cold-block layout issues."""
    blocks = _build_basic_blocks(fn_name, arch, insns, targets, from_asm=from_asm)
    f = FuncLayoutFindings(
        name=fn_name,
        arch=arch,
        blocks=len(blocks),
        insns=sum(len(b.active_insns) for b in blocks),
        text_bytes=sum(i.size for i in insns),
    )
    if not blocks:
        return f

    by_label = {b.label: b for b in blocks}
    incoming_branches: dict[str, int] = {}
    for b in blocks:
        if b.cond_target and b.cond_target in by_label:
            incoming_branches[b.cond_target] = incoming_branches.get(b.cond_target, 0) + 1
        if b.uncond_target and b.uncond_target in by_label:
            incoming_branches[b.uncond_target] = incoming_branches.get(b.uncond_target, 0) + 1

    # Index blocks reachable from function start (excluding entry idx=0 for trampoline checks).
    is_jump_tramp: set[int] = set()
    is_copy_tramp: set[int] = set()

    # Identify pure jump trampolines, copy trampolines, const-ret trampolines, fallthrough jumps, fallthrough NOPs.
    copy_sigs: dict[tuple[Any, ...], int] = {}
    block_sigs: dict[tuple[Any, ...], list[BasicBlock]] = {}
    ret_sigs: dict[tuple[Any, ...], list[BasicBlock]] = {}

    for b in blocks:
        act = b.active_insns
        in_br = incoming_branches.get(b.label, 0)
        if b.fallthrough_from_prev and b.leading_nop_insns > 0:
            f.fallthrough_align_nops += b.leading_nop_insns
            f.fallthrough_align_nop_bytes += b.leading_nop_bytes

        if b.term_kind == "uncond":
            body = act[:-1] if act else []
            if len(body) == 0 and b.idx > 0 and in_br > 0:
                is_jump_tramp.add(b.idx)
                f.jump_trampolines += 1
            elif 1 <= len(body) <= 4 and b.idx > 0 and in_br > 0 and all(_is_copy_or_imm_move(arch, x) for x in body):
                is_copy_tramp.add(b.idx)
                f.copy_trampolines += 1
                f.copy_trampoline_insns += len(act)
                f.copy_trampoline_bytes += b.active_bytes
                sig = (tuple((x.mnemonic, x.operands) for x in body), b.uncond_target)
                copy_sigs[sig] = copy_sigs.get(sig, 0) + 1
                if (
                    len(body) <= 2
                    and all(_is_ret_const_move(arch, x) for x in body)
                    and b.uncond_target in by_label
                    and by_label[b.uncond_target].term_kind == "ret"
                ):
                    f.const_ret_trampolines += 1

            # Fallthrough unconditional jump to immediately next block
            if b.uncond_target and b.uncond_target in by_label:
                tb = by_label[b.uncond_target]
                if tb.idx == b.idx + 1:
                    f.fallthrough_jumps += 1
                    f.fallthrough_jump_bytes += act[-1].size if act else 0
                if len(body) == 0 and tb.idx <= b.idx and b.idx > 0 and blocks[b.idx - 1].term_kind == "cond":
                    f.loop_bottom_uncond_backedges += 1

        # Missed branch inversion: `cond T1` immediately followed by `uncond T2` (1 insn) and T1 == b.idx + 2
        if b.term_kind == "cond" and b.idx + 2 < len(blocks):
            nb = blocks[b.idx + 1]
            if nb.term_kind == "uncond" and len(nb.active_insns) == 1 and b.cond_target == blocks[b.idx + 2].label:
                f.missed_branch_inversions += 1

        # Cold block inline: ret-const or trap/panic block placed before a later non-cold block
        is_cold = (
            (b.term_kind == "hlt" or any(_is_trap_or_abort(arch, x) for x in act))
            or (
                b.term_kind == "ret"
                and len(act) <= 3
                and b.idx > 0
                and all(_is_copy_or_imm_move(arch, x) or x.mnemonic in ("ret", "retq") for x in act)
            )
        )
        if is_cold and b.idx < len(blocks) - 1:
            # Check if there is any non-cold block after this block (especially inside loop span)
            has_later_hot = any(
                ob.term_kind not in ("hlt",)
                and not any(_is_trap_or_abort(arch, x) for x in ob.active_insns)
                and not (ob.term_kind == "ret" and len(ob.active_insns) <= 3)
                for ob in blocks[b.idx + 1:]
            )
            if has_later_hot:
                f.cold_inline_blocks += 1
                f.cold_inline_bytes += b.active_bytes

        # Duplicate block body signatures (normalize branch target if self-loop or identical target)
        if len(act) >= 2:
            norm_insns = []
            for x in act:
                if x is act[-1] and b.term_kind in ("uncond", "cond"):
                    tgt = b.uncond_target if b.term_kind == "uncond" else b.cond_target
                    norm_insns.append((x.mnemonic, tgt or x.operands))
                else:
                    norm_insns.append((x.mnemonic, x.operands))
            bsig = (b.term_kind, tuple(norm_insns))
            block_sigs.setdefault(bsig, []).append(b)
            if b.term_kind == "ret":
                ret_sigs.setdefault(tuple(norm_insns), []).append(b)

    # Jump chains: edges into pure jump trampolines
    for b in blocks:
        for tgt in (b.cond_target, b.uncond_target):
            if tgt and tgt in by_label and by_label[tgt].idx in is_jump_tramp:
                f.jump_chains += 1

    for cnt in copy_sigs.values():
        if cnt >= 2:
            f.dup_edge_splits += cnt - 1

    for grp in block_sigs.values():
        if len(grp) >= 2:
            f.dup_block_groups += 1
            f.dup_block_instances += len(grp) - 1
            f.dup_block_bytes += sum(b.active_bytes for b in grp[1:])

    for grp in ret_sigs.values():
        if len(grp) >= 2:
            f.dup_ret_epilogues += len(grp) - 1

    return f


def analyze_file(
    path: pathlib.Path,
    arch: str = "auto",
    include_fns: set[str] | None = None,
    exclude_fns: set[str] | None = None,
) -> tuple[str, dict[str, FuncLayoutFindings]]:
    """Analyze a `.s`, `.o`, or `.dump` file and return `(arch, {fn: findings})`."""
    suf = path.suffix.lower()
    if suf in (".s", ".asm"):
        txt = path.read_text(encoding="utf-8", errors="replace")
        resolved = ac.detect_arch_from_asm(txt) if arch == "auto" else ac.normalize_arch(arch)
        parsed = _parse_asm_functions(txt, resolved, include_fns=include_fns, exclude_fns=exclude_fns)
        from_asm = True
    else:
        resolved, txt = ac.disassemble_file(path, arch=arch)
        parsed = _parse_objdump_functions(txt, resolved, include_fns=include_fns, exclude_fns=exclude_fns)
        from_asm = False

    out: dict[str, FuncLayoutFindings] = {}
    for fn_name, (insns, targets) in parsed.items():
        out[fn_name] = analyze_function_layout(fn_name, resolved, insns, targets, from_asm=from_asm)
    return resolved, out


def analyze_files(
    paths: list[pathlib.Path],
    arch: str = "auto",
    include_fns: set[str] | None = None,
    exclude_fns: set[str] | None = None,
) -> dict[str, Any]:
    """Aggregate layout findings across one or more files."""
    if not paths:
        raise ValueError("No input files provided")
    resolved_arch: str | None = None
    merged: dict[str, FuncLayoutFindings] = {}
    for p in paths:
        a, per_fn = analyze_file(p, arch=arch, include_fns=include_fns, exclude_fns=exclude_fns)
        if resolved_arch is None:
            resolved_arch = a
        for fn_name, fl in per_fn.items():
            if fn_name in merged:
                merged[fn_name].add_from(fl)
            else:
                merged[fn_name] = fl
    assert resolved_arch is not None
    tot = FuncLayoutFindings(name="TOTAL", arch=resolved_arch)
    for fl in merged.values():
        tot.add_from(fl)
    ranked = sorted(
        merged.values(),
        key=lambda x: (
            x.copy_trampoline_bytes + x.dup_block_bytes + x.fallthrough_jump_bytes + x.fallthrough_align_nop_bytes,
            x.jump_trampolines + x.copy_trampolines,
        ),
        reverse=True,
    )
    return {
        "arch": resolved_arch,
        "sources": [str(p) for p in paths],
        "fn_count": len(merged),
        "total": asdict(tot),
        "top_functions": [asdict(x) for x in ranked],
    }


def format_markdown(doc: dict[str, Any], top_n: int = 15) -> str:
    """Format `dup_edge_blocks` report as Markdown."""
    t = doc["total"]
    lines = [
        f"### Edge-Split, Trampoline & Cold-Block Layout Audit ({doc['arch']}, {doc['fn_count']} functions)",
        "",
        "| Metric | Count | Bytes / Notes |",
        "|---|---:|---:|",
        f"| Pure jump trampolines (`0`-op `jmp`/`b`) | {t['jump_trampolines']:,} | jump chains: {t['jump_chains']:,} |",
        f"| Copy-only edge-split trampolines (`1..4` movs + `jmp`/`b`) | {t['copy_trampolines']:,} | {t['copy_trampoline_insns']:,} insns / {t['copy_trampoline_bytes']:,} B |",
        f"| Const-ret trampolines (`mov imm` + `jmp exit`) | {t['const_ret_trampolines']:,} | - |",
        f"| Redundant fallthrough `jmp`/`b` to next block | {t['fallthrough_jumps']:,} | {t['fallthrough_jump_bytes']:,} B |",
        f"| Missed branch inversions (`jcc +1; jmp`) | {t['missed_branch_inversions']:,} | loop uncond backedges: {t['loop_bottom_uncond_backedges']:,} |",
        f"| Duplicate block instances (groups={t['dup_block_groups']:,}) | {t['dup_block_instances']:,} | {t['dup_block_bytes']:,} B (dup splits={t['dup_edge_splits']:,}, dup rets={t['dup_ret_epilogues']:,}) |",
        f"| Cold blocks inline (before hot blocks) | {t['cold_inline_blocks']:,} | {t['cold_inline_bytes']:,} B |",
        f"| Fallthrough alignment NOPs (`.p2align` hit in-line) | {t['fallthrough_align_nops']:,} | {t['fallthrough_align_nop_bytes']:,} B |",
    ]
    top = [x for x in doc["top_functions"][:top_n] if (
        x["copy_trampolines"] + x["jump_trampolines"] + x["dup_block_instances"]
        + x["fallthrough_jumps"] + x["cold_inline_blocks"] + x["fallthrough_align_nops"]
    ) > 0]
    if top:
        lines.extend([
            "",
            f"#### Top {len(top)} Functions by Layout Overhead",
            "",
            "| Function | JumpTramp | CopyTramp (B) | FallJmp | MissedInv | DupBlks (B) | ColdInline (B) | FallNOPs (B) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for x in top:
            lines.append(
                f"| `{x['name']}` | {x['jump_trampolines']:,} | "
                f"{x['copy_trampolines']:,} ({x['copy_trampoline_bytes']:,}) | "
                f"{x['fallthrough_jumps']:,} | {x['missed_branch_inversions']:,} | "
                f"{x['dup_block_instances']:,} ({x['dup_block_bytes']:,}) | "
                f"{x['cold_inline_blocks']:,} ({x['cold_inline_bytes']:,}) | "
                f"{x['fallthrough_align_nops']:,} ({x['fallthrough_align_nop_bytes']:,}) |"
            )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Detect duplicate edge-split blocks, trampolines, and cold-block layout inefficiencies."
    )
    ap.add_argument("inputs", nargs="+", type=pathlib.Path, help=".o, .s, or .dump files")
    ap.add_argument("--arch", default="auto", help="auto|x86_64|aarch64")
    ap.add_argument("--include-fns", default=None, help="Comma-separated function allowlist")
    ap.add_argument("--exclude-fns", default=None, help="Comma-separated function denylist")
    ap.add_argument("--top", type=int, default=15, help="Top N functions to show")
    ap.add_argument("--format", choices=["md", "json"], default="md", help="Stdout format")
    ap.add_argument("--out-json", type=pathlib.Path, default=None, help="Optional JSON output path")
    args = ap.parse_args(argv)

    inc = ac._parse_symbol_list(args.include_fns)
    exc = ac._parse_symbol_list(args.exclude_fns)
    doc = analyze_files(args.inputs, arch=args.arch, include_fns=inc, exclude_fns=exc)
    if args.out_json:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    if args.format == "json":
        print(json.dumps(doc, indent=2))
    else:
        print(format_markdown(doc, top_n=args.top))
    return 0


if __name__ == "__main__":
    sys.exit(main())
