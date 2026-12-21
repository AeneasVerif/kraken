#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""QuartzSim Python SimIR Data Model, Lean/JSON Serializer & C++23 Shared-Lib Builder."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from functools import lru_cache
import json
from pathlib import Path
import platform
import subprocess
import sys
from typing import Any

# 1. Exceptions & Low-Level Helpers
# =============================================================================


class CombinationalLoopError(RuntimeError):
    """Raised when a combinational loop is detected under strict-acyclic mode."""


class SimIRLoweringError(RuntimeError):
    """Raised on unsupported cells, malformed Yosys JSON, or failed checkWf."""


DEFAULT_RUNTIME_DIRS: tuple[Path, ...] = (
    Path(__file__).resolve().parent.parent / "runtime",
    Path(__file__).resolve().parent / "runtime",
)


def parse_yosys_param(val: Any, default: int = 0) -> int:
    """Decode a Yosys JSON parameter (int or MSB-first binary string)."""
    if val is None:
        return default
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        if not val:
            return default
        # Yosys encodes bitvector parameters as strings of 0/1/x/z/m; strings
        # that contain non-bit chars are true string parameters.
        if all(c in "01xXzZ?" for c in val):
            cleaned = "".join("1" if c == "1" else "0" for c in val)
            return int(cleaned, 2)
        try:
            return int(val, 0)
        except ValueError:
            return default
    return default


def parse_yosys_param_4state(val: Any, width: int) -> tuple[int, int]:
    """Decode a Yosys parameter into `(v_int, x_mask)` of width `width`."""
    mask = (1 << width) - 1 if width > 0 else 0
    if val is None:
        return (0, 0)
    if isinstance(val, int):
        return (val & mask, 0)
    if isinstance(val, str) and val and all(c in "01xXzZ?" for c in val):
        v = 0
        x = 0
        # MSB first in Yosys parameter strings
        for ch in val:
            v <<= 1
            x <<= 1
            if ch == "1":
                v |= 1
            elif ch in "xXzZ?":
                x |= 1
        return (v & mask & ~x, x & mask)
    return (parse_yosys_param(val, 0) & mask, 0)


def escape_cpp_string(s: str) -> str:
    """Escape arbitrary Yosys names (UTF-8 + fixed 3-digit octal, never `\\x..`)."""
    out: list[str] = []
    for b in s.encode("utf-8"):
        if b == 0x5C:  # '\\'
            out.append("\\\\")
        elif b == 0x22:  # '"'
            out.append('\\"')
        elif b == 0x0A:  # '\n'
            out.append("\\n")
        elif b == 0x0D:  # '\r'
            out.append("\\r")
        elif b == 0x09:  # '\t'
            out.append("\\t")
        elif 32 <= b <= 126:
            out.append(chr(b))
        else:
            out.append(f"\\{b:03o}")
    return "".join(out)


def escape_lean_string(s: str) -> str:
    """Escape a string for Lean 4 string literals."""
    return (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
        .replace("\0", "\\x00")
    )


def sanitize_cpp_ident(s: str) -> str:
    """Match `EmitCppSim.sanitizeCppIdent`."""
    if not s:
        return "unnamed"
    chars = [c if (c.isalnum() or c == "_") else "_" for c in s]
    res = "".join(chars)
    if res[0].isdigit():
        return "_" + res
    return res


def num_limbs(w: int) -> int:
    return 0 if w == 0 else (w + 63) // 64


# =============================================================================
# 2. SimIR Data Structures (1-to-1 with `Quartz.Sim.SimIR`)
# =============================================================================


@dataclass(frozen=True)
class WordOp:
    op: str
    args: tuple[int, ...]
    out_width: int
    const_xmask: int = 0  # Optional 4-state literal X/Z mask for `const` ops

    def deps(self) -> tuple[int, ...]:
        k = self.op
        if k == "const":
            return ()
        if k in ("not",):
            return (self.args[1],)
        if k in ("extract", "zext", "sext", "rep"):
            return (self.args[-1],)
        if k in (
            "and",
            "or",
            "xor",
            "add",
            "sub",
            "mul",
            "eq",
            "eqx",
            "ult",
            "slt",
        ):
            return (self.args[1], self.args[2])
        if k in ("shl", "lshr", "ashr", "shiftx", "concat"):
            return (self.args[2], self.args[3])
        if k == "ite":
            return (self.args[1], self.args[2], self.args[3])
        raise SimIRLoweringError(f"Unknown WordOp {k}")

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "op": self.op,
            "args": list(self.args),
            "outWidth": self.out_width,
        }
        if self.const_xmask:
            d["constXmask"] = self.const_xmask
        return d

    def to_lean(self) -> str:
        k = self.op
        a = self.args
        if k == "const":
            w, val = a
            return f".const {w} (BitVec.ofNat {w} {val})"
        if k == "not":
            return f".not {a[0]} {a[1]}"
        if k in ("and", "or", "xor", "add", "sub", "mul", "eq", "ult", "slt"):
            return f".{k} {a[0]} {a[1]} {a[2]}"
        if k == "eqx":
            return f".eq {a[0]} {a[1]} {a[2]}"
        if k in ("shl", "lshr", "ashr"):
            return f".{k} {a[0]} {a[1]} {a[2]} {a[3]}"
        if k == "shiftx":
            return f".lshr {a[0]} {a[1]} {a[2]} {a[3]}"
        if k == "extract":
            return f".extract {a[0]} {a[1]} {a[2]} {a[3]}"
        if k == "concat":
            return f".concat {a[0]} {a[1]} {a[2]} {a[3]}"
        if k in ("zext", "sext", "rep"):
            return f".{k} {a[0]} {a[1]} {a[2]}"
        if k == "ite":
            return f".ite {a[0]} {a[1]} {a[2]} {a[3]}"
        raise SimIRLoweringError(f"Unknown WordOp {k}")


@dataclass
class AsyncResetIR:
    rst_slot: int
    active_low: bool = True
    reset_val_nat: int = 0
    # Optional dynamic async-load data slot (for `$aldff` with non-const `AD`)
    dyn_ad_slot: int | None = None
    # Optional 4-state X-mask for `ARST_VALUE` / constant `AD` in `Bits4X`
    reset_xmask: int = 0


@dataclass
class ClockDomainIR:
    id: int
    name: str
    edge: str = "pos"  # "pos" or "neg"
    icg_en_slot: int | None = None


@dataclass
class RegDescIR:
    name: str
    width: int
    domain_id: int
    next_slot: int
    async_reset: AsyncResetIR | None = None
    is_cdc_sync: bool = False
    init_val: int | None = None
    init_xmask: int = 0


@dataclass
class PortDescIR:
    name: str
    width: int
    slot: int


@dataclass
class BlackboxPortIR:
    id: int
    name: str
    in_slots: list[int]
    out_slots: list[int]
    is_seq: bool = False
    clock_dom: int | None = None


@dataclass
class LoopCutIR:
    """Represents a broken combinational feedback wire for delta-cycle fallback."""

    name: str
    width: int
    state_in_idx: int  # Synthetic feedback slot index in `in_ports` / internal
    feedback_slot: int  # Evaluated combinational slot driving the cut wire


@dataclass
class SimModuleIR:
    name: str
    latch_reset: list[str]  # "zero" | "one" | "undef" (length == sum(reg.width))
    stmts: list[WordOp]
    domains: list[ClockDomainIR]
    regs: list[RegDescIR]
    in_ports: list[PortDescIR]
    out_ports: list[PortDescIR]
    bad_slots: list[int] = field(default_factory=list)
    blackboxes: list[BlackboxPortIR] = field(default_factory=list)
    loop_cuts: list[LoopCutIR] = field(default_factory=list)
    comb_cycles_detected: list[list[str]] = field(default_factory=list)

    @property
    def base_slot(self) -> int:
        return len(self.in_ports) + len(self.regs)

    def slot_widths(self) -> list[int]:
        widths = [p.width for p in self.in_ports] + [r.width for r in self.regs]
        for op in self.stmts:
            widths.append(op.out_width)
        return widths

    def check_wf(self) -> bool:
        """Exact Python mirror of `SimModule.checkWf` in `SimIR.lean`."""
        reg_sum = sum(r.width for r in self.regs)
        if len(self.latch_reset) != reg_sum:
            raise SimIRLoweringError(
                f"latchReset length {len(self.latch_reset)} != Reg.sum {reg_sum}"
            )
        widths = [p.width for p in self.in_ports] + [r.width for r in self.regs]
        for idx, op in enumerate(self.stmts):
            ok = self._check_op_wf(widths, op)
            if not ok:
                raise SimIRLoweringError(
                    f"WordOp {idx} ({op}) failed width/bounds check against "
                    f"current slot table size {len(widths)}"
                )
            widths.append(op.out_width)

        for i, d in enumerate(self.domains):
            if d.id != i:
                raise SimIRLoweringError(f"Domain {i} has mismatched id {d.id}")
            if d.icg_en_slot is not None:
                if not (0 <= d.icg_en_slot < len(widths) and widths[d.icg_en_slot] == 1):
                    raise SimIRLoweringError(f"Domain {d.name} invalid icgEnSlot")

        for k, r in enumerate(self.regs):
            if not (0 <= r.domain_id < len(self.domains)):
                raise SimIRLoweringError(
                    f"Reg {k} ({r.name}) invalid domainId {r.domain_id}"
                )
            if not (0 <= r.next_slot < len(widths) and widths[r.next_slot] == r.width):
                raise SimIRLoweringError(
                    f"Reg {k} ({r.name}) nextSlot {r.next_slot} width mismatch "
                    f"(expected {r.width})"
                )
            if r.async_reset is not None:
                rs = r.async_reset.rst_slot
                if not (0 <= rs < len(widths) and widths[rs] == 1):
                    raise SimIRLoweringError(
                        f"Reg {k} ({r.name}) asyncReset slot {rs} width != 1"
                    )

        for k, p in enumerate(self.in_ports):
            if p.slot != k or widths[p.slot] != p.width:
                raise SimIRLoweringError(f"inPort {k} ({p.name}) invalid slot")

        for k, p in enumerate(self.out_ports):
            if not (0 <= p.slot < len(widths) and widths[p.slot] == p.width):
                raise SimIRLoweringError(f"outPort {k} ({p.name}) invalid slot")

        for bs in self.bad_slots:
            if not (0 <= bs < len(widths) and widths[bs] == 1):
                raise SimIRLoweringError(f"badSlot {bs} invalid")

        return True

    @staticmethod
    def _check_op_wf(widths: list[int], op: WordOp) -> bool:
        def chk(idx: int, w: int) -> bool:
            return 0 <= idx < len(widths) and widths[idx] == w

        k = op.op
        a = op.args
        if k == "const":
            return True
        if k == "not":
            return chk(a[1], a[0])
        if k in ("and", "or", "xor", "add", "sub", "mul", "eq", "eqx", "ult", "slt"):
            return chk(a[1], a[0]) and chk(a[2], a[0])
        if k in ("shl", "lshr", "ashr", "shiftx"):
            return chk(a[2], a[0]) and chk(a[3], a[1])
        if k == "extract":
            return chk(a[3], a[0])
        if k == "concat":
            return chk(a[2], a[0]) and chk(a[3], a[1])
        if k in ("zext", "sext", "rep"):
            return chk(a[2], a[0])
        if k == "ite":
            return chk(a[1], 1) and chk(a[2], a[0]) and chk(a[3], a[0])
        return False

    def collect_cone(self, roots: list[int]) -> list[int]:
        """Exact mirror of `SimIR.collectCone`."""
        base = self.base_slot
        n = len(self.stmts)
        marked = [False] * n
        for s in roots:
            if base <= s < base + n:
                marked[s - base] = True
        for k in range(n - 1, -1, -1):
            if marked[k]:
                for d in self.stmts[k].deps():
                    if base <= d < base + n:
                        marked[d - base] = True
        return [i for i in range(n) if marked[i]]

    def compute_cones(self) -> tuple[list[int], list[list[int]]]:
        """Exact mirror of `SimModule.computeCones` (excluding dead guard cones)."""
        comb_roots: list[int] = []
        for p in self.out_ports:
            comb_roots.append(p.slot)
        for b in self.bad_slots:
            comb_roots.append(b)
        for lc in self.loop_cuts:
            comb_roots.append(lc.feedback_slot)
        for bb in self.blackboxes:
            comb_roots.extend(bb.in_slots)

        comb_ops = self.collect_cone(comb_roots)
        dom_ops: list[list[int]] = []
        for dom in self.domains:
            roots: list[int] = [lc.feedback_slot for lc in self.loop_cuts]
            for r in self.regs:
                if r.domain_id == dom.id:
                    roots.append(r.next_slot)
                    if r.async_reset is not None:
                        roots.append(r.async_reset.rst_slot)
                        if r.async_reset.dyn_ad_slot is not None:
                            roots.append(r.async_reset.dyn_ad_slot)
            if dom.icg_en_slot is not None:
                roots.append(dom.icg_en_slot)
            dom_ops.append(self.collect_cone(roots))
        return comb_ops, dom_ops

    def to_json_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "In": [p.width for p in self.in_ports],
            "Reg": [r.width for r in self.regs],
            "Out": [p.width for p in self.out_ports],
            "latchReset": self.latch_reset,
            "stmts": [s.to_dict() for s in self.stmts],
            "domains": [
                {
                    "id": d.id,
                    "name": d.name,
                    "edge": d.edge,
                    "icgEnSlot": d.icg_en_slot,
                }
                for d in self.domains
            ],
            "regs": [
                {
                    "name": r.name,
                    "width": r.width,
                    "domainId": r.domain_id,
                    "nextSlot": r.next_slot,
                    "asyncReset": (
                        {
                            "rstSlot": r.async_reset.rst_slot,
                            "activeLow": r.async_reset.active_low,
                            "resetValNat": r.async_reset.reset_val_nat,
                            "dynAdSlot": r.async_reset.dyn_ad_slot,
                            "resetXmask": r.async_reset.reset_xmask,
                        }
                        if r.async_reset is not None
                        else None
                    ),
                    "isCdcSync": r.is_cdc_sync,
                    "initVal": r.init_val,
                    "initXmask": r.init_xmask,
                }
                for r in self.regs
            ],
            "inPorts": [
                {"name": p.name, "width": p.width, "slot": p.slot}
                for p in self.in_ports
            ],
            "outPorts": [
                {"name": p.name, "width": p.width, "slot": p.slot}
                for p in self.out_ports
            ],
            "badSlots": self.bad_slots,
            "loopCuts": [
                {
                    "name": lc.name,
                    "width": lc.width,
                    "stateInIdx": lc.state_in_idx,
                    "feedbackSlot": lc.feedback_slot,
                }
                for lc in self.loop_cuts
            ],
            "combCyclesDetected": self.comb_cycles_detected,
        }

    def to_lean(self, def_name: str | None = None) -> str:
        """Emit a Lean 4 `SimModule` literal compatible with `Quartz.Sim.SimIR`.

        Rejects modules containing constructs not representable in Tier-0 Lean 4
        `SimModule` (`dyn_ad_slot`, `loop_cuts`, `const_xmask != 0`, or
        `reset_xmask != 0`) rather than silently dropping semantics.
        """
        if self.loop_cuts:
            raise SimIRLoweringError(
                f"Cannot export module '{self.name}' with {len(self.loop_cuts)} "
                "combinational loop_cuts to Lean 4 SimModule"
            )
        for r in self.regs:
            if r.async_reset is not None and r.async_reset.dyn_ad_slot is not None:
                raise SimIRLoweringError(
                    f"Cannot export Reg '{r.name}' with dynamic async load "
                    f"(dyn_ad_slot={r.async_reset.dyn_ad_slot}) to Lean 4 SimModule"
                )
            if r.async_reset is not None and r.async_reset.reset_xmask != 0:
                raise SimIRLoweringError(
                    f"Cannot export Reg '{r.name}' with 4-state async reset "
                    f"(reset_xmask=0x{r.async_reset.reset_xmask:x}) to Lean 4 SimModule"
                )
        for idx, op in enumerate(self.stmts):
            if op.const_xmask != 0:
                raise SimIRLoweringError(
                    f"Cannot export WordOp {idx} with 4-state const_xmask="
                    f"0x{op.const_xmask:x} to Lean 4 SimModule"
                )
        ident = def_name or f"{sanitize_cpp_ident(self.name)}SimModule"
        in_list = "[" + ", ".join(str(p.width) for p in self.in_ports) + "]"
        reg_list = "[" + ", ".join(str(r.width) for r in self.regs) + "]"
        out_list = "[" + ", ".join(str(p.width) for p in self.out_ports) + "]"
        lr_str = "#[" + ", ".join(f".{x}" for x in self.latch_reset) + "]"
        stmts_lines = ",\n    ".join(op.to_lean() for op in self.stmts)
        dom_lines = []
        for d in self.domains:
            edge_l = ".pos" if d.edge == "pos" else ".neg"
            icg_l = f"some {d.icg_en_slot}" if d.icg_en_slot is not None else "none"
            dom_lines.append(
                f'{{ id := {d.id}, name := "{escape_lean_string(d.name)}", '
                f"edge := {edge_l}, icgEnSlot? := {icg_l} }}"
            )
        reg_lines = []
        for r in self.regs:
            if r.async_reset is not None:
                al = "true" if r.async_reset.active_low else "false"
                ar_l = (
                    f"some {{ rstSlot := {r.async_reset.rst_slot}, "
                    f"activeLow := {al}, resetValNat := {r.async_reset.reset_val_nat} }}"
                )
            else:
                ar_l = "none"
            cdc_l = "true" if r.is_cdc_sync else "false"
            iv_l = f"some {r.init_val}" if r.init_val is not None else "none"
            reg_lines.append(
                f'{{ name := "{escape_lean_string(r.name)}", width := {r.width}, '
                f"domainId := {r.domain_id}, nextSlot := {r.next_slot}, "
                f"asyncReset? := {ar_l}, isCdcSync := {cdc_l}, initVal? := {iv_l} }}"
            )
        in_lines = [
            f'{{ name := "{escape_lean_string(p.name)}", width := {p.width}, slot := {p.slot} }}'
            for p in self.in_ports
        ]
        out_lines = [
            f'{{ name := "{escape_lean_string(p.name)}", width := {p.width}, slot := {p.slot} }}'
            for p in self.out_ports
        ]
        lines = [
            "import LeanQbe.T.Examples.Quartz.Sim.SimIR",
            "",
            "namespace LeanQbe.T.Examples.Quartz.Sim.Generated",
            "open LeanQbe.T.Examples.Cec.Seq",
            "open LeanQbe.T.Examples.Quartz.Backend",
            "open LeanQbe.T.Examples.Quartz.Sim",
            "",
            f"def {ident} : SimModule {in_list} {reg_list} {out_list} where",
            f'  name := "{escape_lean_string(self.name)}"',
            f"  latchReset := {lr_str}",
            "  stmts := #[\n    " + stmts_lines + "\n  ]" if self.stmts else "  stmts := #[]",
            "  domains := #[\n    " + ",\n    ".join(dom_lines) + "\n  ]",
            (
                "  regs := #[\n    " + ",\n    ".join(reg_lines) + "\n  ]"
                if reg_lines
                else "  regs := #[]"
            ),
            (
                "  inPorts := #[\n    " + ",\n    ".join(in_lines) + "\n  ]"
                if in_lines
                else "  inPorts := #[]"
            ),
            (
                "  outPorts := #[\n    " + ",\n    ".join(out_lines) + "\n  ]"
                if out_lines
                else "  outPorts := #[]"
            ),
            "  badSlots := #[" + ", ".join(str(b) for b in self.bad_slots) + "]",
            "  blackboxes := #[]",
            "  debugSignals := #[]",
            "",
            f"end LeanQbe.T.Examples.Quartz.Sim.Generated",
            "",
        ]
        return "\n".join(lines)


# =============================================================================
# 5. C++23 Code Emitter (Matching `EmitCppSim.lean` + Delta Fallback + CDC Fuzz)
# =============================================================================


@dataclass
class CppEmitOptions:
    policy: str = "bitInt23"  # "bitInt23" | "bits4X"
    enable_cdc_fuzz: bool = False
    split_tu_threshold: int = 4000
    max_delta_iters: int = 32
    emit_spi_accel: bool = True


@dataclass
class CppBundle:
    header_name: str
    header_code: str
    tu_files: list[tuple[str, str]]  # [(filename, source_code), ...]


class CppSimEmitter:
    """Emits C++23 simulator TUs implementing `qz_sim_abi.h` + `qz_sim_rt.hpp`."""

    def __init__(self, m: SimModuleIR, opts: CppEmitOptions) -> None:
        self.m = m
        self.opts = opts
        self.pol = opts.policy
        self.widths = m.slot_widths()
        self.n_in = len(m.in_ports)
        self.n_reg = len(m.regs)
        self.base_slot = self.n_in + self.n_reg
        self.mod_id = sanitize_cpp_ident(m.name)
        self.ns = f"qz_mod_{self.mod_id}"
        self._loop_cut_in_indices: set[int] = {lc.state_in_idx for lc in m.loop_cuts}

    def val_type(self, w: int) -> str:
        return f"qz::UVal<{w}>" if self.pol == "bitInt23" else f"qz::Bits4<{w}>"

    def uval_const(self, w: int, val: int) -> str:
        if w == 0:
            return "0"
        masked = val & ((1 << w) - 1)
        if w <= 64:
            return f"qz::u_from_u64<{w}>({masked}ULL)"
        if w <= 128:
            lo = masked & 0xFFFFFFFFFFFFFFFF
            hi = (masked >> 64) & 0xFFFFFFFFFFFFFFFF
            return f"qz::u_from_u128<{w}>({lo}ULL, {hi}ULL)"
        nl = num_limbs(w)
        limbs = ", ".join(
            f"{(masked >> (64 * i)) & 0xFFFFFFFFFFFFFFFF}ULL" for i in range(nl)
        )
        return f"qz::QBits<{w}>::of_words({limbs})"

    def const_expr(self, w: int, val: int, xmask: int = 0) -> str:
        if w == 0:
            return "0"
        u_v = self.uval_const(w, val & ~xmask)
        if self.pol == "bitInt23":
            return u_v
        if xmask == 0:
            return f"qz::Bits4<{w}>::known({u_v})"
        u_x = self.uval_const(w, xmask)
        return f"qz::Bits4<{w}>{{{u_v}, {u_x}}}"

    def slot_expr(self, slot_idx: int) -> str:
        if slot_idx < self.n_in:
            if slot_idx in self._loop_cut_in_indices:
                return f"c->stg.lc_{slot_idx}"
            return f"c->st.in_{slot_idx}"
        if slot_idx < self.base_slot:
            return f"c->st.r_{slot_idx - self.n_in}"
        return f"s_{slot_idx}"

    def emit_op_stmt(self, stmt_idx: int, op: WordOp, indent: str = "  ") -> str:
        dst = f"s_{self.base_slot + stmt_idx}"
        if op.out_width == 0:
            return f"{indent}[[maybe_unused]] const int {dst} = 0;\n"
        k = op.op
        a = op.args
        ref = self.slot_expr
        b2 = self.pol == "bitInt23"

        if k == "const":
            rhs = self.const_expr(a[0], a[1], op.const_xmask)
        elif k == "not":
            w = a[0]
            rhs = f"(qz::UVal<{w}>)(~({ref(a[1])}))" if b2 else f"qz::b4_not<{w}>({ref(a[1])})"
        elif k in ("and", "or", "xor", "add", "sub", "mul"):
            w, x, y = a
            sym = {"and": "&", "or": "|", "xor": "^", "add": "+", "sub": "-", "mul": "*"}[k]
            rhs = (
                f"(qz::UVal<{w}>)(({ref(x)}) {sym} ({ref(y)}))"
                if b2
                else f"qz::b4_{k}<{w}>({ref(x)}, {ref(y)})"
            )
        elif k in ("shl", "lshr", "ashr", "shiftx"):
            w, nw, x, s = a
            if nw == 0:
                rhs = ref(x)
            elif k == "shiftx":
                rhs = (
                    f"qz::u_lshr<{w}, {nw}>({ref(x)}, {ref(s)})"
                    if b2
                    else f"qz::b4_shiftx<{w}, {nw}>({ref(x)}, {ref(s)})"
                )
            else:
                pfx = "u" if b2 else "b4"
                rhs = f"qz::{pfx}_{k}<{w}, {nw}>({ref(x)}, {ref(s)})"
        elif k in ("eq", "eqx", "ult", "slt"):
            w, x, y = a
            if w == 0:
                rhs = self.const_expr(1, 1 if k in ("eq", "eqx") else 0)
            elif k == "eqx":
                rhs = (
                    f"qz::u_eq<{w}>({ref(x)}, {ref(y)})"
                    if b2
                    else f"qz::b4_eqx<{w}>({ref(x)}, {ref(y)})"
                )
            else:
                pfx = "u" if b2 else "b4"
                rhs = f"qz::{pfx}_{k}<{w}>({ref(x)}, {ref(y)})"
        elif k == "extract":
            aw, lo, ln, x = a
            if aw == 0:
                rhs = self.const_expr(ln, 0)
            else:
                pfx = "u" if b2 else "b4"
                rhs = f"qz::{pfx}_extract<{aw}, {lo}, {ln}>({ref(x)})"
        elif k == "concat":
            w1, w2, hi, lo = a
            if w1 == 0:
                rhs = ref(lo)
            elif w2 == 0:
                rhs = ref(hi)
            else:
                pfx = "u" if b2 else "b4"
                rhs = f"qz::{pfx}_concat<{w1}, {w2}>({ref(hi)}, {ref(lo)})"
        elif k in ("zext", "sext"):
            aw, w2, x = a
            if aw == 0:
                rhs = self.const_expr(w2, 0)
            else:
                pfx = "u" if b2 else "b4"
                rhs = f"qz::{pfx}_{k}<{aw}, {w2}>({ref(x)})"
        elif k == "rep":
            ew, n, x = a
            pfx = "u" if b2 else "b4"
            rhs = f"qz::{pfx}_rep<{ew}, {n}>({ref(x)})"
        elif k == "ite":
            w, c_s, t_s, f_s = a
            pfx = "u" if b2 else "b4"
            rhs = f"qz::{pfx}_ite<{w}>({ref(c_s)}, {ref(t_s)}, {ref(f_s)})"
        else:
            raise SimIRLoweringError(f"Unhandled WordOp {k}")

        return f"{indent}[[maybe_unused]] const {self.val_type(op.out_width)} {dst} = {rhs};\n"

    def rst_active_val(self, ar: AsyncResetIR) -> str:
        e = self.slot_expr(ar.rst_slot)
        if not ar.active_low:
            return e
        if self.pol == "bitInt23":
            return f"(qz::UVal<1>)(~({e}))"
        return f"qz::b4_not<1>({e})"

    def is_def_zero(self, act: str) -> str:
        if self.pol == "bitInt23":
            return f"(qz::u_to_u64_sat<1>({act}) == 0ULL)"
        return f"(!({act}).has_x() && qz::u_to_u64_sat<1>(({act}).v) == 0ULL)"

    def mux_expr(self, w: int, cond1b: str, t_expr: str, f_expr: str) -> str:
        pfx = "u" if self.pol == "bitInt23" else "b4"
        return f"qz::{pfx}_ite<{w}>({cond1b}, {t_expr}, {f_expr})"

    def _emit_delta_converge_prefix(self, ops_indices: list[int]) -> str:
        """If combinational loops exist, converge feedback cut slots first."""
        if not self.m.loop_cuts:
            return "".join(
                self.emit_op_stmt(idx, self.m.stmts[idx]) for idx in ops_indices
            )

        lc_roots = [lc.feedback_slot for lc in self.m.loop_cuts]
        lc_cone = self.m.collect_cone(lc_roots)
        s: list[str] = []
        s.append("  {\n")
        s.append("    bool _qz_conv = false;\n")
        s.append(
            f"    for (uint32_t _d = 0; _d < {self.opts.max_delta_iters}U; ++_d) {{\n"
        )
        for idx in lc_cone:
            s.append(self.emit_op_stmt(idx, self.m.stmts[idx], indent="      "))
        s.append("      bool _all_eq = true;\n")
        for lc in self.m.loop_cuts:
            cur_e = f"c->stg.lc_{lc.state_in_idx}"
            nxt_e = self.slot_expr(lc.feedback_slot)
            if self.pol == "bitInt23":
                eq_c = f"({cur_e} == {nxt_e})"
            else:
                eq_c = f"({cur_e}.v == {nxt_e}.v && {cur_e}.x == {nxt_e}.x)"
            s.append(
                f"      if (!{eq_c}) {{ {cur_e} = {nxt_e}; _all_eq = false; }}\n"
            )
        s.append("      if (_all_eq) { _qz_conv = true; break; }\n")
        s.append("    }\n")
        s.append("    if (!_qz_conv) { ++c->comb_loop_errors; }\n")
        s.append("  }\n")
        for idx in ops_indices:
            s.append(self.emit_op_stmt(idx, self.m.stmts[idx]))
        return "".join(s)

    def emit_header(self) -> str:
        m = self.m
        guard = f"QZ_MODEL_{self.mod_id}_HPP"
        s: list[str] = [
            f"#ifndef {guard}\n",
            f"#define {guard}\n",
            '#include "qz_sim_rt.hpp"\n',
            '#include "qz_spi_helper.h"\n',
            "#include <cstring>\n",
            "#include <type_traits>\n\n",
            f"namespace {self.ns} {{\n\n",
            "struct QzModelState {\n",
        ]
        for i, p in enumerate(m.in_ports):
            if p.width > 0 and i not in self._loop_cut_in_indices:
                s.append(f"  {self.val_type(p.width)} in_{i}{{}};\n")
        for i, r in enumerate(m.regs):
            if r.width > 0:
                s.append(f"  {self.val_type(r.width)} r_{i}{{}};\n")
        for i, p in enumerate(m.out_ports):
            if p.width > 0:
                s.append(f"  {self.val_type(p.width)} out_{i}{{}};\n")
        for i in range(len(m.bad_slots)):
            s.append(f"  {self.val_type(1)} bad_{i}{{}};\n")
        s.append("  uint64_t time_fs = 0;\n};\n\n")
        s.append(
            "static_assert(std::is_trivially_copyable_v<QzModelState>, "
            '"QzModelState must be O(1) memcpy-snapshot POD");\n\n'
        )
        s.append("struct QzModelStaging {\n")
        for i, r in enumerate(m.regs):
            if r.width > 0:
                s.append(f"  {self.val_type(r.width)} nr_{i}{{}};\n")
                if self.opts.enable_cdc_fuzz and r.is_cdc_sync:
                    s.append(f"  {self.val_type(r.width)} cdc_prev_d_{i}{{}};\n")
                    s.append(f"  {self.val_type(r.width)} cdc_cur_d_{i}{{}};\n")
        for lc in m.loop_cuts:
            if lc.width > 0:
                s.append(f"  {self.val_type(lc.width)} lc_{lc.state_in_idx}{{}};\n")
        n_dom_arr = max(1, len(m.domains))
        s.append(f"  bool dom_noop[{n_dom_arr}]{{}};\n")
        s.append("  uint8_t _pad = 0;\n};\n\n")
        s.append(
            "struct QzBbEntry { qz_bb_fn_t fn = nullptr; void* user = nullptr; };\n\n"
        )
        n_bb = max(1, len(m.blackboxes))
        s.extend(
            [
                "struct QzModelCtx {\n",
                "  QzModelState st{};\n",
                "  QzModelStaging stg{};\n",
                f"  QzBbEntry bbs[{n_bb}]{{}};\n",
                "  qz::QzScheduler sched{};\n",
                "  qz::QzCdcFuzz cdc_fuzz{};\n",
                "  qz::QzVcdWriter vcd{};\n",
                "  uint64_t comb_loop_errors = 0;\n",
                "};\n\n",
                "void qz_eval_comb_impl(QzModelCtx* c);\n",
                "void qz_apply_async_resets_impl(QzModelCtx* c, const uint64_t* mask, uint32_t nw);\n",
                "void qz_refresh_cdc_wires_impl(QzModelCtx* c, bool is_init);\n",
            ]
        )
        for d in m.domains:
            s.append(f"void qz_eval_domain_next_{d.id}(QzModelCtx* c);\n")
        s.append(f"\n}}  // namespace {self.ns}\n")
        s.append(f"\n#endif /* {guard} */\n")
        return "".join(s)

    def emit_eval_comb_fn(self, comb_ops: list[int]) -> str:
        m = self.m
        s = [
            f"namespace {self.ns} {{\n\n",
            "void qz_eval_comb_impl(QzModelCtx* c) {\n  (void)c;\n",
        ]
        s.append(self._emit_delta_converge_prefix(comb_ops))
        for i, p in enumerate(m.out_ports):
            if p.width > 0:
                s.append(f"  c->st.out_{i} = {self.slot_expr(p.slot)};\n")
        for i, bs in enumerate(m.bad_slots):
            s.append(f"  c->st.bad_{i} = {self.slot_expr(bs)};\n")
        for bb in m.blackboxes:
            if not bb.is_seq:
                s.append(
                    f"  if (c->bbs[{bb.id}].fn) {{\n"
                    f"    c->bbs[{bb.id}].fn(c, {bb.id}U, c->bbs[{bb.id}].user);\n  }}\n"
                )
        s.append(f"}}\n\n}}  // namespace {self.ns}\n\n")
        return "".join(s)

    def emit_async_reset_fn(self) -> str:
        m = self.m
        rst_roots: list[int] = []
        arst_regs: list[tuple[int, RegDescIR]] = []
        for i, r in enumerate(m.regs):
            if r.width > 0 and r.async_reset is not None:
                arst_regs.append((i, r))
                rst_roots.append(r.async_reset.rst_slot)
                if r.async_reset.dyn_ad_slot is not None:
                    rst_roots.append(r.async_reset.dyn_ad_slot)
        rst_cone = m.collect_cone(rst_roots)
        s = [
            f"namespace {self.ns} {{\n\n",
            "void qz_apply_async_resets_impl("
            "QzModelCtx* c, const uint64_t* mask, uint32_t nw) {\n",
            "  (void)c; (void)mask; (void)nw;\n",
        ]
        s.append(self._emit_delta_converge_prefix(rst_cone))
        if arst_regs:
            n_words = max(1, (len(m.regs) + 63) // 64)
            s.append(f"  uint64_t rst_hit[{n_words}]{{}};\n")
            # Phase 1: evaluate all asserted async resets against pre-reset `c->st` into `c->stg.nr_i`
            for i, r in arst_regs:
                assert r.async_reset is not None
                ar = r.async_reset
                act = self.rst_active_val(ar)
                not_zero = f"!{self.is_def_zero(act)}"
                rval = (
                    self.slot_expr(ar.dyn_ad_slot)
                    if ar.dyn_ad_slot is not None
                    else self.const_expr(r.width, ar.reset_val_nat, ar.reset_xmask)
                )
                merged = self.mux_expr(r.width, act, rval, f"c->st.r_{i}")
                w_idx, b_idx = i // 64, i % 64
                s.append(
                    f"  if ((!mask || ({w_idx}U < nw && ((mask[{w_idx}U] >> {b_idx}U) & 1ULL)))"
                    f" && {not_zero}) {{\n"
                    f"    c->stg.nr_{i} = {merged};\n"
                    f"    rst_hit[{w_idx}U] |= (UINT64_C(1) << {b_idx}U);\n"
                    "  }\n"
                )
            # Phase 2: commit staged async resets simultaneously (no ordering race!)
            for i, _ in arst_regs:
                w_idx, b_idx = i // 64, i % 64
                s.append(
                    f"  if ((rst_hit[{w_idx}U] >> {b_idx}U) & 1ULL) {{\n"
                    f"    c->st.r_{i} = c->stg.nr_{i};\n"
                    "  }\n"
                )
        s.append("  qz_refresh_cdc_wires_impl(c, true);\n")
        s.append("  qz_eval_comb_impl(c);\n")
        s.append(f"}}\n\n}}  // namespace {self.ns}\n\n")
        return "".join(s)

    def emit_cdc_wires_fn(self) -> str:
        m = self.m
        cdc_regs = [
            (i, r)
            for i, r in enumerate(m.regs)
            if self.opts.enable_cdc_fuzz and r.is_cdc_sync and r.width > 0
        ]
        s = [
            f"namespace {self.ns} {{\n\n",
            "void qz_refresh_cdc_wires_impl(QzModelCtx* c, bool is_init) {\n",
            "  (void)c; (void)is_init;\n",
        ]
        if not cdc_regs:
            s.append(f"}}\n\n}}  // namespace {self.ns}\n\n")
            return "".join(s)
        roots = [r.next_slot for _, r in cdc_regs]
        cone = m.collect_cone(roots)
        s.append(self._emit_delta_converge_prefix(cone))
        for i, r in cdc_regs:
            de = self.slot_expr(r.next_slot)
            if self.pol == "bitInt23":
                eq_c = f"({de} == c->stg.cdc_cur_d_{i})"
            else:
                eq_c = f"({de}.v == c->stg.cdc_cur_d_{i}.v && {de}.x == c->stg.cdc_cur_d_{i}.x)"
            s.append(
                f"  if (is_init) {{\n"
                f"    c->stg.cdc_cur_d_{i} = {de};\n"
                f"    c->stg.cdc_prev_d_{i} = {de};\n"
                f"  }} else if (!{eq_c}) {{\n"
                f"    c->stg.cdc_prev_d_{i} = c->stg.cdc_cur_d_{i};\n"
                f"    c->stg.cdc_cur_d_{i} = {de};\n"
                f"  }}\n"
            )
        s.append(f"}}\n\n}}  // namespace {self.ns}\n\n")
        return "".join(s)

    def emit_domain_next_fn(self, dom: ClockDomainIR, dom_ops: list[int]) -> str:
        m = self.m
        s = [
            f"namespace {self.ns} {{\n\n",
            f"void qz_eval_domain_next_{dom.id}(QzModelCtx* c) {{\n",
            f"  (void)c;\n  c->stg.dom_noop[{dom.id}] = false;\n",
        ]

        guard_roots: list[int] = [lc.feedback_slot for lc in m.loop_cuts]
        if dom.icg_en_slot is not None:
            guard_roots.append(dom.icg_en_slot)
        for r in m.regs:
            if r.domain_id == dom.id and r.async_reset is not None:
                guard_roots.append(r.async_reset.rst_slot)
                if r.async_reset.dyn_ad_slot is not None:
                    guard_roots.append(r.async_reset.dyn_ad_slot)
        guard_cone = m.collect_cone(guard_roots)
        in_guard = set(guard_cone)
        s.append(self._emit_delta_converge_prefix(guard_cone))

        if dom.icg_en_slot is not None:
            en_val = self.slot_expr(dom.icg_en_slot)
            s.append(f"  const auto icg_val = {en_val};\n")
            s.append(f"  if ({self.is_def_zero('icg_val')}) {{\n")
            dom_arst_regs = [
                (i, r)
                for i, r in enumerate(m.regs)
                if r.domain_id == dom.id and r.width > 0 and r.async_reset is not None
            ]
            if not dom_arst_regs:
                s.append(f"    c->stg.dom_noop[{dom.id}] = true;\n    return;\n")
            else:
                s.append("    bool _any_arst = false;\n")
                for _, r in dom_arst_regs:
                    assert r.async_reset is not None
                    act = self.rst_active_val(r.async_reset)
                    s.append(f"    if (!{self.is_def_zero(act)}) _any_arst = true;\n")
                s.append("    if (!_any_arst) {\n")
                s.append(f"      c->stg.dom_noop[{dom.id}] = true;\n      return;\n    }}\n")
                for i, r in enumerate(m.regs):
                    if r.domain_id == dom.id and r.width > 0:
                        if r.async_reset is not None:
                            ar = r.async_reset
                            act = self.rst_active_val(ar)
                            rval = (
                                self.slot_expr(ar.dyn_ad_slot)
                                if ar.dyn_ad_slot is not None
                                else self.const_expr(
                                    r.width, ar.reset_val_nat, ar.reset_xmask
                                )
                            )
                            mux = self.mux_expr(r.width, act, rval, f"c->st.r_{i}")
                            s.append(f"    c->stg.nr_{i} = {mux};\n")
                        else:
                            s.append(f"    c->stg.nr_{i} = c->st.r_{i};\n")
                s.append("    return;\n")
            s.append("  }\n")

        for idx in dom_ops:
            if idx not in in_guard:
                s.append(self.emit_op_stmt(idx, m.stmts[idx]))

        for i, r in enumerate(m.regs):
            if r.domain_id == dom.id and r.width > 0:
                raw_nxt = self.slot_expr(r.next_slot)
                gated_nxt = (
                    self.mux_expr(r.width, "icg_val", raw_nxt, f"c->st.r_{i}")
                    if dom.icg_en_slot is not None
                    else raw_nxt
                )
                s.append("  {\n")
                s.append(f"    auto nxt_v = {gated_nxt};\n")
                if self.opts.enable_cdc_fuzz and r.is_cdc_sync:
                    rst_not_act = (
                        self.is_def_zero(self.rst_active_val(r.async_reset))
                        if r.async_reset is not None
                        else "true"
                    )
                    s.append(f"    if ({rst_not_act}) {{\n")
                    s.append("      const auto raw_d = nxt_v;\n")
                    s.append(f"      const auto prev_d = c->stg.cdc_prev_d_{i};\n")
                    s.append("      uint32_t flt = c->cdc_fuzz.sample_fault();\n")
                    s.append("      if (flt == 1U) nxt_v = prev_d;\n")
                    # Physically exact per-transitioning-bit skew / metastability
                    # across the most recent source-wire transition `prev_d -> raw_d`:
                    if self.pol == "bitInt23":
                        s.append("      else if (flt == 2U) {\n")
                        s.append(
                            f"        auto rmask = c->cdc_fuzz.random_uval<{r.width}>();\n"
                        )
                        s.append(
                            f"        nxt_v = (qz::UVal<{r.width}>)"
                            "((prev_d & (~rmask)) | (raw_d & rmask));\n"
                        )
                        s.append("      }\n")
                    else:
                        s.append("      else if (flt == 2U) {\n")
                        s.append(
                            f"        auto rmask = c->cdc_fuzz.random_bits4<{r.width}>();\n"
                        )
                        s.append(
                            f"        nxt_v = qz::b4_or<{r.width}>("
                            f"qz::b4_and<{r.width}>(prev_d, qz::b4_not<{r.width}>(rmask)), "
                            f"qz::b4_and<{r.width}>(raw_d, rmask));\n"
                        )
                        s.append("      }\n")
                    s.append(f"      c->stg.cdc_prev_d_{i} = raw_d;\n")
                    s.append(f"      c->stg.cdc_cur_d_{i} = raw_d;\n")
                    s.append("    }\n")

                if r.async_reset is not None:
                    ar = r.async_reset
                    act = self.rst_active_val(ar)
                    rval = (
                        self.slot_expr(ar.dyn_ad_slot)
                        if ar.dyn_ad_slot is not None
                        else self.const_expr(r.width, ar.reset_val_nat, ar.reset_xmask)
                    )
                    final_e = self.mux_expr(r.width, act, rval, "nxt_v")
                    s.append(f"    c->stg.nr_{i} = {final_e};\n")
                else:
                    s.append(f"    c->stg.nr_{i} = nxt_v;\n")
                s.append("  }\n")
        s.append(f"}}\n\n}}  // namespace {self.ns}\n\n")
        return "".join(s)

    def emit_abi_body(self) -> str:
        m = self.m
        s: list[str] = [
            f"using namespace {self.ns};\n\n",
            "static const qz_domain_desc_t kDomains[] = {\n",
        ]
        for d in m.domains:
            edge_n = 0 if d.edge == "pos" else 1
            icg_n = 1 if d.icg_en_slot is not None else 0
            s.append(
                f'  {{"{escape_cpp_string(d.name)}", {d.id}U, {edge_n}U, {icg_n}U}},\n'
            )
        if not m.domains:
            s.append('  {"clk", 0U, 0U, 0U},\n')
        s.append("};\n\n")

        # Hide synthetic `__qz_loopcut_*` internal feedback ports from external reflection
        vis_in = [
            (i, p)
            for i, p in enumerate(m.in_ports)
            if not p.name.startswith("__qz_loopcut_")
        ]
        n_vis_in = len(vis_in)
        n_reg = len(m.regs)
        n_out = len(m.out_ports)
        n_bad = len(m.bad_slots)
        n_tot = n_vis_in + n_reg + n_out + n_bad

        s.append("static const qz_signal_desc_t kSignals[] = {\n")
        for sig_idx, (_, p) in enumerate(vis_in):
            nm = escape_cpp_string(p.name or f"in_{sig_idx}")
            s.append(
                f'  {{"{nm}", {sig_idx}U, {p.width}U, QZ_SIG_INPUT, UINT32_MAX, 0U}},\n'
            )
        for i, r in enumerate(m.regs):
            nm = escape_cpp_string(r.name or f"reg_{i}")
            flg = (1 if r.is_cdc_sync else 0) + (2 if r.async_reset is not None else 0)
            s.append(
                f'  {{"{nm}", {n_vis_in + i}U, {r.width}U, QZ_SIG_REG, {r.domain_id}U, {flg}U}},\n'
            )
        for i, p in enumerate(m.out_ports):
            nm = escape_cpp_string(p.name or f"out_{i}")
            s.append(
                f'  {{"{nm}", {n_vis_in + n_reg + i}U, {p.width}U, QZ_SIG_OUTPUT, UINT32_MAX, 0U}},\n'
            )
        for i in range(n_bad):
            cid = n_vis_in + n_reg + n_out + i
            s.append(f'  {{"bad_{i}", {cid}U, 1U, QZ_SIG_OUTPUT, UINT32_MAX, 0U}},\n')
        if n_tot == 0:
            s.append('  {"_empty", 0U, 0U, QZ_SIG_WIRE, UINT32_MAX, 0U},\n')
        s.append("};\n\n")

        s.append('extern "C" {\n\n')
        s.append(
            "QZ_ABI_EXPORT void qz_reset_state(void* ctx) {\n"
            "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
            "  std::memset(&c->st, 0, sizeof(QzModelState));\n"
            "  std::memset(&c->stg, 0, sizeof(QzModelStaging));\n"
            "  c->sched.now_fs = 0;\n"
            "  c->comb_loop_errors = 0;\n"
        )
        for i, r in enumerate(m.regs):
            if r.width == 0:
                continue
            init_v = r.init_val
            init_x = r.init_xmask
            if init_v is None and init_x == 0 and r.async_reset is not None:
                init_v = r.async_reset.reset_val_nat
                init_x = r.async_reset.reset_xmask
            iv = init_v if init_v is not None else 0
            if self.pol == "bitInt23":
                if iv != 0:
                    ve = self.uval_const(r.width, iv)
                    s.append(f"  c->st.r_{i} = {ve};\n  c->stg.nr_{i} = {ve};\n")
            else:
                if iv != 0 or init_x != 0:
                    ve = self.uval_const(r.width, iv & ~init_x)
                    xe = self.uval_const(r.width, init_x)
                    s.append(
                        f"  c->st.r_{i} = {{{ve}, {xe}}};\n"
                        f"  c->stg.nr_{i} = c->st.r_{i};\n"
                    )
        s.append("  qz_refresh_cdc_wires_impl(c, true);\n  qz_eval_comb_impl(c);\n}\n\n")

        restore_lc_reset = "".join(
            f"  c->stg.lc_{lc.state_in_idx} = {{}};\n"
            for lc in m.loop_cuts
            if lc.width > 0
        )
        s.extend(
            [
                "QZ_ABI_EXPORT void* qz_create(void) {\n"
                "  auto* c = new QzModelCtx{};\n"
                "  qz_reset_state(c);\n  return c;\n}\n\n",
                "QZ_ABI_EXPORT void qz_destroy(void* ctx) { delete static_cast<QzModelCtx*>(ctx); }\n",
                "QZ_ABI_EXPORT size_t qz_state_bytes(const void*) { return sizeof(QzModelState); }\n",
                "QZ_ABI_EXPORT void qz_snapshot(const void* ctx, void* dst) {\n"
                "  const auto* c = static_cast<const QzModelCtx*>(ctx);\n"
                "  std::memcpy(dst, &c->st, sizeof(QzModelState));\n}\n",
                "QZ_ABI_EXPORT void qz_restore(void* ctx, const void* src) {\n"
                "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
                "  std::memcpy(&c->st, src, sizeof(QzModelState));\n"
                f"{restore_lc_reset}"
                "  c->sched.now_fs = c->st.time_fs;\n"
                "  qz_refresh_cdc_wires_impl(c, true);\n}\n\n",
                "QZ_ABI_EXPORT void qz_eval_comb(void* ctx) { qz_eval_comb_impl(static_cast<QzModelCtx*>(ctx)); }\n",
                "QZ_ABI_EXPORT void qz_apply_async_resets(void* ctx) {\n"
                "  qz_apply_async_resets_impl(static_cast<QzModelCtx*>(ctx), nullptr, 0U);\n}\n",
                "QZ_ABI_EXPORT void qz_apply_async_resets_mask(void* ctx, const uint64_t* m, uint32_t nw) {\n"
                "  qz_apply_async_resets_impl(static_cast<QzModelCtx*>(ctx), m, nw);\n}\n\n",
                "QZ_ABI_EXPORT uint64_t qz_comb_loop_errors(const void* ctx) {\n"
                "  return static_cast<const QzModelCtx*>(ctx)->comb_loop_errors;\n}\n\n",
            ]
        )

        # eval_domain_next & commit_domain
        s.append(
            "QZ_ABI_EXPORT void qz_eval_domain_next(void* ctx, uint32_t dom_id) {\n"
            "  auto* c = static_cast<QzModelCtx*>(ctx);\n  switch (dom_id) {\n"
        )
        for d in m.domains:
            s.append(f"    case {d.id}U: qz_eval_domain_next_{d.id}(c); break;\n")
        s.append("    default: break;\n  }\n}\n\n")

        s.append(
            "QZ_ABI_EXPORT void qz_commit_domain(void* ctx, uint32_t dom_id) {\n"
            "  auto* c = static_cast<QzModelCtx*>(ctx);\n  (void)c;\n  switch (dom_id) {\n"
        )
        for d in m.domains:
            s.append(f"    case {d.id}U:\n")
            s.append(f"      if (!c->stg.dom_noop[{d.id}]) {{\n")
            for i, r in enumerate(m.regs):
                if r.domain_id == d.id and r.width > 0:
                    s.append(f"        c->st.r_{i} = c->stg.nr_{i};\n")
            for bb in m.blackboxes:
                if bb.is_seq and bb.clock_dom == d.id:
                    s.append(
                        f"        if (c->bbs[{bb.id}].fn) {{\n"
                        f"          c->bbs[{bb.id}].fn(c, {bb.id}U, c->bbs[{bb.id}].user);\n"
                        "        }\n"
                    )
            s.append("      }\n      break;\n")
        s.append("    default: break;\n  }\n}\n\n")

        nd = len(m.domains)
        nd_clamped = min(nd, 64)
        s.append(
            "QZ_ABI_EXPORT void qz_tick_domains_mask(void* ctx, uint64_t dom_mask) {\n"
            f"  const uint32_t nd = {nd_clamped}U;\n"
            "  for (uint32_t d = 0; d < nd; ++d) {\n"
            "    if ((dom_mask >> d) & UINT64_C(1)) qz_eval_domain_next(ctx, d);\n  }\n"
            "  for (uint32_t d = 0; d < nd; ++d) {\n"
            "    if ((dom_mask >> d) & UINT64_C(1)) qz_commit_domain(ctx, d);\n  }\n"
            "  qz_refresh_cdc_wires_impl(static_cast<QzModelCtx*>(ctx), false);\n"
            "  qz_eval_comb(ctx);\n}\n\n"
        )

        # Reflection
        dom_info_body = (
            f"  return (idx < {nd}U) ? &kDomains[idx] : nullptr;\n"
            if nd > 0
            else "  (void)idx; return nullptr;\n"
        )
        sig_info_body = (
            f"  return (idx < {n_tot}U) ? &kSignals[idx] : nullptr;\n"
            if n_tot > 0
            else "  (void)idx; return nullptr;\n"
        )
        find_sig_body = (
            f"  if (!name) return -1;\n  for (uint32_t i = 0; i < {n_tot}U; ++i) {{\n"
            "    if (std::strcmp(kSignals[i].name, name) == 0) return (int32_t)i;\n  }\n"
            "  return -1;\n"
            if n_tot > 0
            else "  (void)name; return -1;\n"
        )
        s.extend(
            [
                f"QZ_ABI_EXPORT uint32_t qz_num_domains(const void*) {{ return {nd}U; }}\n",
                f"QZ_ABI_EXPORT const qz_domain_desc_t* qz_domain_info(const void*, uint32_t idx) {{\n{dom_info_body}}}\n",
                f"QZ_ABI_EXPORT uint32_t qz_num_signals(const void*) {{ return {n_tot}U; }}\n",
                f"QZ_ABI_EXPORT const qz_signal_desc_t* qz_signal_info(const void*, uint32_t idx) {{\n{sig_info_body}}}\n",
                f"QZ_ABI_EXPORT int32_t qz_find_signal(const void*, const char* name) {{\n{find_sig_body}}}\n\n",
            ]
        )

        def emit_get_case(cid: int, w: int, fld: str, is_x: bool) -> str:
            if self.pol == "bitInt23" and not is_x:
                return f"    case {cid}U: qz::u_to_limbs<{w}>(c->st.{fld}, dst); break;\n"
            if self.pol == "bitInt23" and is_x:
                return f"    case {cid}U: std::memset(dst, 0, {num_limbs(w)}U * 8U); break;\n"
            sub = "x" if is_x else "v"
            return f"    case {cid}U: qz::u_to_limbs<{w}>(c->st.{fld}.{sub}, dst); break;\n"

        def emit_getter(fn_name: str, is_x: bool) -> str:
            g = [
                f"QZ_ABI_EXPORT void {fn_name}(const void* ctx, uint32_t sig_id, uint64_t* dst) {{\n",
                "  const auto* c = static_cast<const QzModelCtx*>(ctx);\n",
                "  (void)c; (void)dst;\n  switch (sig_id) {\n",
            ]
            for sig_idx, (orig_i, p) in enumerate(vis_in):
                if p.width > 0:
                    g.append(emit_get_case(sig_idx, p.width, f"in_{orig_i}", is_x))
            for i, r in enumerate(m.regs):
                if r.width > 0:
                    g.append(emit_get_case(n_vis_in + i, r.width, f"r_{i}", is_x))
            for i, p in enumerate(m.out_ports):
                if p.width > 0:
                    g.append(emit_get_case(n_vis_in + n_reg + i, p.width, f"out_{i}", is_x))
            for i in range(n_bad):
                g.append(emit_get_case(n_vis_in + n_reg + n_out + i, 1, f"bad_{i}", is_x))
            g.append("    default: break;\n  }\n}\n\n")
            return "".join(g)

        def emit_set_case(cid: int, w: int, fld: str, is_x: bool) -> str:
            if self.pol == "bitInt23":
                if is_x:
                    return ""
                return f"    case {cid}U: c->st.{fld} = qz::u_from_limbs<{w}>(src); break;\n"
            if not is_x:
                # `qz_sim_abi.h` 4-state contract: `qz_set_bits` writes a known value
                # (clearing stale xmask so `X -> 1` transitions are never wiped to `0`!).
                return (
                    f"    case {cid}U: c->st.{fld} = "
                    f"qz::Bits4<{w}>::known(qz::u_from_limbs<{w}>(src)); break;\n"
                )
            return (
                f"    case {cid}U: c->st.{fld}.x = qz::u_from_limbs<{w}>(src);\n"
                f"      c->st.{fld} = c->st.{fld}.canon(); break;\n"
            )

        def emit_setter(fn_name: str, is_x: bool) -> str:
            g = [
                f"QZ_ABI_EXPORT void {fn_name}(void* ctx, uint32_t sig_id, const uint64_t* src) {{\n",
                "  auto* c = static_cast<QzModelCtx*>(ctx);\n",
                "  (void)c; (void)src;\n  switch (sig_id) {\n",
            ]
            for sig_idx, (orig_i, p) in enumerate(vis_in):
                if p.width > 0:
                    g.append(emit_set_case(sig_idx, p.width, f"in_{orig_i}", is_x))
            for i, r in enumerate(m.regs):
                if r.width > 0:
                    g.append(emit_set_case(n_vis_in + i, r.width, f"r_{i}", is_x))
            g.append("    default: break;\n  }\n}\n\n")
            return "".join(g)

        s.append(emit_getter("qz_get_bits", False))
        s.append(emit_setter("qz_set_bits", False))
        is_4s = 0 if self.pol == "bitInt23" else 1
        s.append(f"QZ_ABI_EXPORT int qz_is_4state(const void*) {{ return {is_4s}; }}\n")
        s.append(emit_getter("qz_get_xmask", True))
        s.append(emit_setter("qz_set_xmask", True))

        # Fast batch cycle runners
        has_bb = len(m.blackboxes) > 0
        has_cdc = self.opts.enable_cdc_fuzz and any(
            r.is_cdc_sync and r.width > 0 for r in m.regs
        )
        s.append(
            "QZ_ABI_EXPORT void qz_run_cycles_mask(void* ctx, uint64_t dom_mask, uint64_t n_cycles) {\n"
            f"  const uint32_t nd = {nd_clamped}U;\n"
        )
        if has_bb:
            s.append("  qz_eval_comb(ctx);\n")
        s.append(
            "  for (uint64_t k = 0; k < n_cycles; ++k) {\n"
            "    for (uint32_t d = 0; d < nd; ++d) {\n"
            "      if ((dom_mask >> d) & UINT64_C(1)) qz_eval_domain_next(ctx, d);\n"
            "    }\n"
            "    for (uint32_t d = 0; d < nd; ++d) {\n"
            "      if ((dom_mask >> d) & UINT64_C(1)) qz_commit_domain(ctx, d);\n"
            "    }\n"
        )
        if has_cdc:
            s.append("    qz_refresh_cdc_wires_impl(static_cast<QzModelCtx*>(ctx), false);\n")
        if has_bb:
            s.append("    qz_eval_comb(ctx);\n")
        s.append("  }\n")
        if not has_bb:
            s.append("  qz_eval_comb(ctx);\n")
        s.append("}\n\n")
        s.append(
            "QZ_ABI_EXPORT void qz_run_cycles(void* ctx, uint32_t dom_id, uint64_t n_cycles) {\n"
            "  uint64_t mask = (dom_id < 64U) ? (UINT64_C(1) << dom_id) : 0U;\n"
            "  qz_run_cycles_mask(ctx, mask, n_cycles);\n"
            "}\n\n"
        )

        # Scheduler, Blackboxes, CDC Fuzz, VCD
        n_bb_actual = len(m.blackboxes)
        reg_bb_body = (
            f"  auto* c = static_cast<QzModelCtx*>(ctx);\n"
            f"  if (bb_id < {n_bb_actual}U) c->bbs[bb_id] = {{cb, user}};\n"
            if n_bb_actual > 0
            else "  (void)ctx; (void)bb_id; (void)cb; (void)user;\n"
        )
        mod_esc = escape_cpp_string(m.name)
        neg_expr = f"(d < {nd}U) && (kDomains[d].edge == 1U)" if nd > 0 else "false"
        s.extend(
            [
                "QZ_ABI_EXPORT void qz_register_blackbox(void* ctx, uint32_t bb_id, qz_bb_fn_t cb, void* user) {\n"
                f"{reg_bb_body}}}\n",
                "QZ_ABI_EXPORT void qz_add_clock(void* ctx, uint32_t d, uint64_t hp, int64_t ph) {\n"
                f"  bool neg = {neg_expr};\n"
                "  static_cast<QzModelCtx*>(ctx)->sched.add_clock(d, hp, ph, neg);\n}\n",
                "QZ_ABI_EXPORT void qz_clear_clocks(void* ctx) { static_cast<QzModelCtx*>(ctx)->sched.clear(); }\n",
                "QZ_ABI_EXPORT uint64_t qz_get_time_fs(const void* ctx) {\n"
                "  return static_cast<const QzModelCtx*>(ctx)->st.time_fs;\n}\n",
                "QZ_ABI_EXPORT void qz_set_time_fs(void* ctx, uint64_t t_fs) {\n"
                "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
                "  c->st.time_fs = t_fs; c->sched.now_fs = t_fs;\n}\n",
                "QZ_ABI_EXPORT void qz_step_until_fs(void* ctx, uint64_t target, qz_analog_cb_t cb, void* u) {\n"
                "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
                "  c->sched.now_fs = c->st.time_fs;\n"
                "  c->sched.step_until(target, ctx, cb, u,\n"
                "    [&](uint64_t mask) {\n"
                "      c->st.time_fs = c->sched.now_fs;\n"
                "      qz_tick_domains_mask(ctx, mask);\n    },\n"
                "    [&]() { c->st.time_fs = c->sched.now_fs; qz_eval_comb(ctx); });\n"
                "  c->st.time_fs = c->sched.now_fs;\n}\n",
                "QZ_ABI_EXPORT void qz_set_cdc_fuzz(void* ctx, uint64_t seed, uint64_t ap, uint32_t ppm) {\n"
                "  static_cast<QzModelCtx*>(ctx)->cdc_fuzz.configure(seed, ap, ppm);\n}\n",
                "QZ_ABI_EXPORT int qz_vcd_open(void* ctx, const char* path) {\n"
                "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
                f'  return c->vcd.open(path, "{mod_esc}", kSignals, {n_tot}U);\n}}\n',
                "QZ_ABI_EXPORT void qz_vcd_dump(void* ctx, uint64_t t_fs) {\n"
                "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
                f"  c->vcd.dump(t_fs, kSignals, {n_tot}U, qz_is_4state(ctx) != 0,\n"
                "    [&](uint32_t id, uint64_t* dst) { qz_get_bits(ctx, id, dst); },\n"
                "    [&](uint32_t id, uint64_t* dst) { qz_get_xmask(ctx, id, dst); });\n}\n",
                "QZ_ABI_EXPORT void qz_vcd_close(void* ctx) { static_cast<QzModelCtx*>(ctx)->vcd.close(); }\n\n",
            ]
        )

        # Companion SPI Mode-0 C wrappers (using `qz_spi_helper.h`) for zero-overhead
        # ctypes calls (`< 1 ms` for 1,010 24-bit SPI transfers!)
        if self.opts.emit_spi_accel:
            s.extend(
                [
                    "QZ_ABI_EXPORT uint64_t qz_spi_xfer_n_host("
                    "void* ctx, const qz_spi_pins_t* p, uint64_t tx, uint32_t nb) {\n"
                    "  return qz_spi_xfer_n(ctx, p, tx, nb);\n}\n",
                    "QZ_ABI_EXPORT void qz_spi_xfer24_batch_host("
                    "void* ctx, const qz_spi_pins_t* p, const uint32_t* tx, "
                    "uint32_t* rx, size_t n) {\n"
                    "  if (!ctx || !p || (!tx && n > 0U)) return;\n"
                    "  for (size_t i = 0; i < n; ++i) {\n"
                    "    uint32_t r = qz_spi_xfer24(ctx, p, tx[i]);\n"
                    "    if (rx) rx[i] = r;\n"
                    "  }\n}\n\n",
                ]
            )

        s.append('}  // extern "C"\n')
        return "".join(s)

    def emit_bundle(self) -> CppBundle:
        mod_id = sanitize_cpp_ident(self.m.name)
        hdr_name = f"{mod_id}_sim.hpp"
        hdr_code = self.emit_header()
        comb_ops, dom_ops_list = self.m.compute_cones()
        comb_code = self.emit_eval_comb_fn(comb_ops)
        rst_code = self.emit_async_reset_fn()
        cdc_code = self.emit_cdc_wires_fn()
        abi_code = self.emit_abi_body()
        inc = f'#include "{hdr_name}"\n\n'

        if len(self.m.stmts) <= self.opts.split_tu_threshold:
            parts = [inc, comb_code, rst_code, cdc_code]
            for d in self.m.domains:
                parts.append(self.emit_domain_next_fn(d, dom_ops_list[d.id]))
            parts.append(abi_code)
            return CppBundle(
                header_name=hdr_name,
                header_code=hdr_code,
                tu_files=[(f"{mod_id}_sim.cpp", "".join(parts))],
            )

        tus: list[tuple[str, str]] = [
            (f"{mod_id}_comb.cpp", inc + comb_code + rst_code + cdc_code)
        ]
        for d in self.m.domains:
            tus.append(
                (
                    f"{mod_id}_dom_{d.id}.cpp",
                    inc + self.emit_domain_next_fn(d, dom_ops_list[d.id]),
                )
            )
        tus.append((f"{mod_id}_abi.cpp", inc + abi_code))
        return CppBundle(header_name=hdr_name, header_code=hdr_code, tu_files=tus)


# =============================================================================
# 6. Top-Level Driver Functions (Yosys Invocation, Lowering, Clang Build)
# =============================================================================


def find_runtime_dir(explicit: str | Path | None = None) -> Path:
    if explicit is not None:
        p = Path(explicit).resolve()
        if (p / "qz_sim_abi.h").is_file():
            return p
        raise FileNotFoundError(f"qz_sim_abi.h not found in {p}")
    for cand in DEFAULT_RUNTIME_DIRS:
        if (cand / "qz_sim_abi.h").is_file():
            return cand
    raise FileNotFoundError(
        "Could not locate QuartzSim runtime directory containing qz_sim_abi.h"
    )


@lru_cache(maxsize=8)
def _clangxx_stdlib_flags(cxx: str) -> tuple[str, ...]:
    """Return extra flags needed for `cxx` to locate matching libstdc++ headers."""
    probe = "#include <array>\nint main() { return 0; }\n"
    res = subprocess.run(
        [cxx, "-std=c++23", "-x", "c++", "-", "-fsyntax-only"],
        input=probe,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode == 0:
        return ()
    for triple in ("x86_64-linux-gnu", "aarch64-linux-gnu"):
        gcc_root = Path("/usr/lib/gcc") / triple
        if not gcc_root.is_dir():
            continue
        vers = sorted(
            (p.name for p in gcc_root.iterdir() if p.name.isdigit()),
            key=int,
            reverse=True,
        )
        for ver in vers:
            if not (Path("/usr/include/c++") / ver / "array").is_file():
                continue
            cand = (
                f"--gcc-install-dir={gcc_root / ver}",
                "-Wno-unknown-warning-option",
                "-Wno-gcc-install-dir-libstdcxx",
            )
            r2 = subprocess.run(
                [cxx, *cand, "-std=c++23", "-x", "c++", "-", "-fsyntax-only"],
                input=probe,
                capture_output=True,
                text=True,
                check=False,
            )
            if r2.returncode == 0:
                return cand
    return ()


def compile_cpp_bundle(
    bundle: CppBundle,
    out_dir: str | Path,
    so_path: str | Path | None = None,
    *,
    runtime_dir: str | Path | None = None,
    cxx: str = "clang++",
    opt_level: str = "-O3",
    sanitize: bool = False,
    extra_cxxflags: list[str] | None = None,
) -> tuple[list[Path], Path | None]:
    """Write C++23 files to `out_dir` and optionally compile to `so_path`."""
    od = Path(out_dir).resolve()
    od.mkdir(parents=True, exist_ok=True)
    hdr_p = od / bundle.header_name
    hdr_p.write_text(bundle.header_code, encoding="utf-8")

    written: list[Path] = [hdr_p]
    tu_paths: list[Path] = []
    for fname, fcode in bundle.tu_files:
        tp = od / fname
        tp.write_text(fcode, encoding="utf-8")
        written.append(tp)
        tu_paths.append(tp)

    if so_path is None:
        return written, None

    rt_dir = find_runtime_dir(runtime_dir)
    so_p = Path(so_path).resolve()
    so_p.parent.mkdir(parents=True, exist_ok=True)

    base_flags = [
        cxx,
        *_clangxx_stdlib_flags(cxx),
        "-std=c++23",
        opt_level,
        "-fPIC",
        "-fvisibility=hidden",
        "-Wall",
        "-Wextra",
        "-Werror",
        f"-I{rt_dir}",
        f"-I{od}",
    ]
    if sanitize:
        arch = platform.machine() or "x86_64"
        asan_so = subprocess.check_output(
            [cxx, f"-print-file-name=libclang_rt.asan-{arch}.so"], text=True
        ).strip()
        asan_dir = str(Path(asan_so).resolve().parent)
        base_flags.extend(
            [
                "-fsanitize=undefined,address",
                "-shared-libasan",
                f"-Wl,-rpath,{asan_dir}",
                "-fno-sanitize-recover=all",
                "-fno-omit-frame-pointer",
            ]
        )
    if extra_cxxflags:
        base_flags.extend(extra_cxxflags)

    link_extra = ["-Wl,-Bsymbolic-functions"] if sys.platform.startswith("linux") else []
    if len(tu_paths) == 1:
        cmd = base_flags + ["-shared"] + link_extra + [str(tu_paths[0]), "-o", str(so_p)]
        res = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if res.returncode != 0:
            raise RuntimeError(
                f"clang++ compile failed:\nCMD: {' '.join(cmd)}\n{res.stderr}"
            )
    else:
        obj_paths: list[Path] = []

        def _compile_one(tp: Path) -> Path:
            op = tp.with_suffix(".o")
            c1 = base_flags + ["-c", str(tp), "-o", str(op)]
            r1 = subprocess.run(c1, capture_output=True, text=True, check=False)
            if r1.returncode != 0:
                raise RuntimeError(
                    f"clang++ TU compile failed ({tp.name}):\n{r1.stderr}"
                )
            return op

        with ThreadPoolExecutor(max_workers=min(8, len(tu_paths))) as pool:
            obj_paths = list(pool.map(_compile_one, tu_paths))

        link_cmd = (
            base_flags
            + ["-shared"]
            + link_extra
            + [str(o) for o in obj_paths]
            + ["-o", str(so_p)]
        )
        res = subprocess.run(link_cmd, capture_output=True, text=True, check=False)
        if res.returncode != 0:
            raise RuntimeError(f"clang++ link failed:\n{res.stderr}")

    return written, so_p


# =============================================================================
