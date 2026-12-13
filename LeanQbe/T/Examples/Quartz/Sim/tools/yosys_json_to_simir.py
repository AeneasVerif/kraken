#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""QuartzSim Phase 2 Frontend: Yosys RTLIL-JSON -> SimIR, Lean 4, & C++23 `.so`.

Zero external PyPI dependencies (Python 3.13 stdlib only).

Features:
  - Ingests Yosys `write_json` RTLIL-JSON directly (`--json`) or invokes
    `/usr/bin/yosys` on `.v`/`.sv` inputs (`--verilog <files...> --top <top>`).
  - Supports word-level Yosys internal cells (`$not`, `$pos`, `$neg`, `$buf`,
    `$and`, `$or`, `$xor`, `$xnor`, `$reduce_and`, `$reduce_or`, `$reduce_xor`,
    `$reduce_xnor`, `$reduce_bool`, `$logic_not`, `$logic_and`, `$logic_or`,
    `$add`, `$sub`, `$mul`, `$shl`, `$shr`, `$sshl`, `$sshr`, `$shift`,
    `$shiftx`, `$eq`, `$ne`, `$eqx`, `$nex`, `$lt`, `$le`, `$gt`, `$ge`,
    `$mux`, `$pmux`, `$bmux`, `$bwmux`, `$slice`, `$concat`), bit-level
    `$_NOT_`, `$_BUF_`, `$_AND_`, `$_NAND_`, `$_OR_`, `$_NOR_`, `$_XOR_`,
    `$_XNOR_`, `$_ANDNOT_`, `$_ORNOT_`, `$_MUX_`, `$_NMUX_`, `$_AOI3_`,
    `$_OAI3_`, `$_AOI4_`, `$_OAI4_`, IHP `sg13g2_*` standard cells, and
    sequential cells (`$dff`, `$dffe`, `$adff`, `$adffe`, `$sdff`, `$sdffe`,
    `$sdffce`, `$aldff`, `$aldffe`, `$_DFF_*`, `$_DFFE_*`, `$_SDFF_*`,
    `$_SDFFE_*`, `$_SDFFCE_*`, `$_ALDFF_*`, `$_ALDFFE_*`).
  - Preserves word-level bit-vectors (0-op whole-bus pass-through, contiguous
    slice `extract` + `concat` CSE, constant runs with 4-state X/Z tracking).
  - Multi-clock domain extraction (`posedge` and `negedge`, plus `sg13g2_lgcp`
    ICG sub-domains), combinational async-reset cones (`spi_rst_n = rst_n & ~cs`),
    non-zero `ARST_VALUE`, and `(* cdc_sync *)` attribute detection on cells
    and wires.
  - Topological sort of the combinational DAG with cycle detection (`--strict-acyclic`
    compile-time error or bounded delta-cycle convergence loop fallback with hard
    runtime cycle-limit detection).
  - Validates lowered IR with Python equivalent of `SimModule.checkWf`.
  - Emits C++23 (`<top>_sim.hpp` + `<top>_sim.cpp`, with split-TU support above
    4,000 ops), Lean 4 `SimModule` literal (`--emit-lean`), JSON SimIR dump
    (`--emit-simir-json`), and compiles directly to `lib<top>.so` via `clang++`.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any



from simir_cpp_emit import (  # noqa: E402,F401
    AsyncResetIR,
    BlackboxPortIR,
    ClockDomainIR,
    CombinationalLoopError,
    CppBundle,
    CppEmitOptions,
    CppSimEmitter,
    DEFAULT_RUNTIME_DIRS,
    LoopCutIR,
    PortDescIR,
    RegDescIR,
    SimIRLoweringError,
    SimModuleIR,
    WordOp,
    compile_cpp_bundle,
    escape_cpp_string,
    escape_lean_string,
    find_runtime_dir,
    num_limbs,
    parse_yosys_param,
    parse_yosys_param_4state,
    sanitize_cpp_ident,
)

# 3. Sequential & Standard-Cell Classification Tables
# =============================================================================


SEQ_WORD_CELLS: frozenset[str] = frozenset(
    {
        "$dff",
        "$dffe",
        "$adff",
        "$adffe",
        "$sdff",
        "$sdffe",
        "$sdffce",
        "$aldff",
        "$aldffe",
    }
)

_RE_GATE_DFF = re.compile(
    r"^"
    r"(?:"
    r"\$_DFF_(?P<c0>[PN])_"
    r"|\$_DFF_(?P<c1>[PN])(?P<ar1>[PN])(?P<av1>[01])_"
    r"|\$_DFFE_(?P<c2>[PN])(?P<en2>[PN])_"
    r"|\$_DFFE_(?P<c3>[PN])(?P<ar3>[PN])(?P<av3>[01])(?P<en3>[PN])_"
    r"|\$_SDFF_(?P<c4>[PN])(?P<sr4>[PN])(?P<sv4>[01])_"
    r"|\$_SDFFE_(?P<c5>[PN])(?P<sr5>[PN])(?P<sv5>[01])(?P<en5>[PN])_"
    r"|\$_SDFFCE_(?P<c6>[PN])(?P<sr6>[PN])(?P<sv6>[01])(?P<en6>[PN])_"
    r"|\$_ALDFF_(?P<c7>[PN])(?P<al7>[PN])_"
    r"|\$_ALDFFE_(?P<c8>[PN])(?P<al8>[PN])(?P<en8>[PN])_"
    r")$"
)


def is_sg13g2_seq_cell(ctype: str) -> bool:
    return ctype.startswith(
        (
            "sg13g2_dfrbp_",
            "sg13g2_dfrbpq_",
            "sg13g2_sdfrbp_",
            "sg13g2_sdfrbpq_",
            "sg13g2_dfstp_",
            "sg13g2_dfbbp_",
            "sg13g2_sdfbbp_",
        )
    )


def is_sg13g2_icg_cell(ctype: str) -> bool:
    return ctype.startswith(("sg13g2_lgcp_", "sg13g2_slgcp_"))


def is_sg13g2_phys_cell(ctype: str) -> bool:
    return ctype.startswith(
        (
            "sg13g2_fill_",
            "sg13g2_decap_",
            "sg13g2_antennanp",
            "sg13g2_sighold",
            "sg13g2_tap",
        )
    )


def is_seq_cell(ctype: str) -> bool:
    return (
        ctype in SEQ_WORD_CELLS
        or _RE_GATE_DFF.match(ctype) is not None
        or is_sg13g2_seq_cell(ctype)
    )


# =============================================================================
# 4. Yosys RTLIL-JSON Importer & WordOp Builder
# =============================================================================


@dataclass
class _SeqRecord:
    cell_name: str
    cell_type: str
    cell: dict[str, Any]
    reg_idx: int
    reg_name: str
    width: int
    q_bits: list[Any]
    qn_bits: list[Any]  # Optional complementary Q_N output on standard-cell FFs
    clk_bit: Any
    clk_edge: str  # "pos" | "neg"
    is_cdc_sync: bool
    init_val: int | None
    init_xmask: int


class YosysJsonBuilder:
    """Lowers one flattened Yosys RTLIL-JSON module into `SimModuleIR`."""

    def __init__(
        self,
        mod_name: str,
        mod_json: dict[str, Any],
        *,
        strict_acyclic: bool = False,
    ) -> None:
        self.mod_name = mod_name
        self.mod_json = mod_json
        self.strict_acyclic = strict_acyclic

        self.in_ports: list[PortDescIR] = []
        self.out_ports_raw: list[tuple[str, list[Any]]] = []
        self.stmts: list[WordOp] = []
        self.widths: list[int] = []

        # Map each integer Yosys bit ID -> (slot_id, bit_offset, slot_width)
        self.bit_to_slot: dict[int, tuple[int, int, int]] = {}
        # CSE caches
        self._const_cache: dict[tuple[int, int, int], int] = {}
        self._op_cache: dict[tuple[str, tuple[int, ...]], int] = {}

        # Netname metadata maps
        self.net_by_exact_bits: dict[tuple[Any, ...], list[tuple[str, dict[str, Any]]]] = {}
        self.bit_net_names: dict[int, list[tuple[str, int, dict[str, Any]]]] = {}
        self.bit_cdc_sync: set[int] = set()
        self.bit_init_val: dict[int, str] = {}  # '0', '1', 'x'

    # ---- WordOp Emission with CSE ----

    def _push_op(self, op: WordOp) -> int:
        if op.op == "const":
            key_c = (op.out_width, op.args[1], op.const_xmask)
            if key_c in self._const_cache:
                return self._const_cache[key_c]
            slot = len(self.widths)
            self.stmts.append(op)
            self.widths.append(op.out_width)
            self._const_cache[key_c] = slot
            return slot

        key = (op.op, op.args)
        if key in self._op_cache:
            return self._op_cache[key]
        slot = len(self.widths)
        self.stmts.append(op)
        self.widths.append(op.out_width)
        self._op_cache[key] = slot
        return slot

    def emit_const(self, w: int, val: int, xmask: int = 0) -> int:
        mask = (1 << w) - 1 if w > 0 else 0
        xm = xmask & mask
        v = (val & mask) & ~xm
        return self._push_op(WordOp("const", (w, v), w, const_xmask=xm))

    def emit_not(self, w: int, a: int) -> int:
        return self._push_op(WordOp("not", (w, a), w))

    def emit_bin(self, kind: str, w: int, a: int, b: int) -> int:
        out_w = 1 if kind in ("eq", "eqx", "ult", "slt") else w
        return self._push_op(WordOp(kind, (w, a, b), out_w))

    def emit_shift(self, kind: str, w: int, nw: int, a: int, s: int) -> int:
        return self._push_op(WordOp(kind, (w, nw, a, s), w))

    def emit_extract(self, aw: int, lo: int, length: int, a: int) -> int:
        if lo == 0 and length == aw:
            return a
        return self._push_op(WordOp("extract", (aw, lo, length, a), length))

    def emit_concat(self, w_hi: int, w_lo: int, hi: int, lo: int) -> int:
        return self._push_op(WordOp("concat", (w_hi, w_lo, hi, lo), w_hi + w_lo))

    def emit_ext(self, signed: bool, aw: int, target_w: int, a: int) -> int:
        if target_w == aw:
            return a
        if target_w < aw:
            return self.emit_extract(aw, 0, target_w, a)
        kind = "sext" if signed else "zext"
        return self._push_op(WordOp(kind, (aw, target_w, a), target_w))

    def emit_ite(self, w: int, c: int, t: int, f: int) -> int:
        if t == f:
            return t
        return self._push_op(WordOp("ite", (w, c, t, f), w))

    def _register_bus_bits(self, bits: list[Any], slot: int, width: int) -> None:
        for i, b in enumerate(bits):
            if isinstance(b, int):
                # Keep first driver registration if identical
                if b not in self.bit_to_slot:
                    self.bit_to_slot[b] = (slot, i, width)

    def resolve_bits(self, bits: list[Any]) -> int:
        """Reconstruct a multi-bit vector `[lsb, ..., msb]` with minimal WordOps."""
        k = len(bits)
        if k == 0:
            return self.emit_const(1, 0)

        # Fast path 1: whole source bus match (0 WordOps!)
        first = bits[0]
        if isinstance(first, int) and first in self.bit_to_slot:
            s0, off0, w0 = self.bit_to_slot[first]
            if off0 == 0 and w0 == k:
                whole = True
                for idx in range(1, k):
                    bi = bits[idx]
                    if not isinstance(bi, int):
                        whole = False
                        break
                    info = self.bit_to_slot.get(bi)
                    if info is None or info[0] != s0 or info[1] != idx:
                        whole = False
                        break
                if whole:
                    return s0

        # Fast path 2: group contiguous slices and constant runs from LSB to MSB
        chunks: list[tuple[int, int]] = []  # (slot, width)
        i = 0
        while i < k:
            b = bits[i]
            # Constant or undriven bit run
            if isinstance(b, str) or (isinstance(b, int) and b not in self.bit_to_slot):
                val_acc = 0
                x_acc = 0
                run_len = 0
                while i < k:
                    bi = bits[i]
                    if isinstance(bi, str):
                        ch = bi
                    elif isinstance(bi, int) and bi not in self.bit_to_slot:
                        # Undriven net bit defaults to '0' (or 'x' in 4-state if 'x')
                        ch = self.bit_init_val.get(bi, "0")
                    else:
                        break
                    if ch == "1":
                        val_acc |= 1 << run_len
                    elif ch in "xXzZ?":
                        x_acc |= 1 << run_len
                    run_len += 1
                    i += 1
                c_slot = self.emit_const(run_len, val_acc, x_acc)
                chunks.append((c_slot, run_len))
            else:
                assert isinstance(b, int)
                src_slot, start_off, src_w = self.bit_to_slot[b]
                run_len = 1
                i += 1
                while i < k:
                    bi = bits[i]
                    if not isinstance(bi, int) or bi not in self.bit_to_slot:
                        break
                    s2, off2, _ = self.bit_to_slot[bi]
                    if s2 == src_slot and off2 == start_off + run_len:
                        run_len += 1
                        i += 1
                    else:
                        break
                sl_slot = self.emit_extract(src_w, start_off, run_len, src_slot)
                chunks.append((sl_slot, run_len))

        cur_slot, cur_w = chunks[0]
        for nxt_slot, nxt_w in chunks[1:]:
            # nxt_slot is higher bits, cur_slot is lower bits
            cur_slot = self.emit_concat(nxt_w, cur_w, nxt_slot, cur_slot)
            cur_w += nxt_w
        return cur_slot

    # ---- Metadata Indexing ----

    def _index_netnames(self) -> None:
        netnames = self.mod_json.get("netnames", {})
        for nname, ndata in netnames.items():
            bits = ndata.get("bits", [])
            attrs = ndata.get("attributes", {})
            hide = int(ndata.get("hide_name", 0))
            key = tuple(bits)
            entry_list = self.net_by_exact_bits.setdefault(key, [])
            if hide == 0:
                entry_list.insert(0, (nname, attrs))
            else:
                entry_list.append((nname, attrs))

            is_cdc = parse_yosys_param(attrs.get("cdc_sync"), 0) != 0
            init_str = attrs.get("init")
            # Yosys "init" attribute is MSB-first string of length len(bits)
            init_lsb_first: str | None = None
            if isinstance(init_str, str) and init_str:
                init_lsb_first = init_str[::-1]

            for idx, b in enumerate(bits):
                if isinstance(b, int):
                    b_list = self.bit_net_names.setdefault(b, [])
                    if hide == 0:
                        b_list.insert(0, (nname, idx, attrs))
                    else:
                        b_list.append((nname, idx, attrs))
                    if is_cdc:
                        self.bit_cdc_sync.add(b)
                    if init_lsb_first is not None and idx < len(init_lsb_first):
                        self.bit_init_val[b] = init_lsb_first[idx]

    def _name_for_bits(self, bits: list[Any], fallback: str) -> str:
        key = tuple(bits)
        if key in self.net_by_exact_bits and self.net_by_exact_bits[key]:
            return self.net_by_exact_bits[key][0][0]
        if len(bits) == 1 and isinstance(bits[0], int):
            b = bits[0]
            if b in self.bit_net_names and self.bit_net_names[b]:
                nm, bit_off, _ = self.bit_net_names[b][0]
                return nm if bit_off == 0 else f"{nm}[{bit_off}]"
        if bits and all(isinstance(b, int) for b in bits):
            b0 = bits[0]
            if b0 in self.bit_net_names and self.bit_net_names[b0]:
                nm, lo, _ = self.bit_net_names[b0][0]
                return f"{nm}[{lo + len(bits) - 1}:{lo}]"
        return fallback

    # ---- Main Lowering Pipeline ----

    def build(self) -> SimModuleIR:
        self._index_netnames()

        ports = self.mod_json.get("ports", {})
        in_port_names: set[str] = set()
        out_port_names: set[str] = set()
        bit_to_inport_name: dict[int, str] = {}

        # 1. Partition top-level ports (reject unsplit bidirectional `inout` ports cleanly)
        for pname, pdata in ports.items():
            direction = pdata.get("direction", "input")
            bits = list(pdata.get("bits", []))
            w = len(bits)
            if w == 0:
                continue
            if direction == "inout":
                raise SimIRLoweringError(
                    f"Unsupported unsplit top-level inout port '{pname}' in module "
                    f"'{self.mod_name}'; split bidirectional pads into explicit "
                    f"_in/_out/_oe signals before lowering."
                )
            if direction == "input":
                in_port_names.add(pname)
                if len(bits) == 1 and isinstance(bits[0], int):
                    bit_to_inport_name[bits[0]] = pname
                self.in_ports.append(PortDescIR(name=pname, width=w, slot=len(self.in_ports)))
            elif direction == "output":
                out_port_names.add(pname)
                self.out_ports_raw.append((pname, bits))
            else:
                raise SimIRLoweringError(
                    f"Unsupported port direction '{direction}' on port '{pname}' "
                    f"in module '{self.mod_name}'"
                )

        # 2. Separate sequential cells, ICG cells, physical cells, and combinational cells
        cells = self.mod_json.get("cells", {})
        seq_records: list[_SeqRecord] = []
        # gclk_bit -> (parent_clk_bit, gate_bit, sce_bit)
        icg_map: dict[int, tuple[Any, Any, Any]] = {}
        # Single-bit clock-buffer pass-throughs (for CTS trees around ICGs)
        clk_buf_map: dict[int, Any] = {}
        comb_cells: list[tuple[str, dict[str, Any]]] = []

        for cname, cdata in cells.items():
            ctype = cdata.get("type", "")
            if is_sg13g2_phys_cell(ctype):
                continue
            if is_sg13g2_icg_cell(ctype):
                conns = cdata.get("connections", {})
                gclk_b = conns.get("GCLK", [None])[0]
                clk_b = conns.get("CLK", [None])[0]
                gate_b = conns.get("GATE", ["1"])[0]
                sce_b = (
                    conns.get("SCE", ["0"])[0]
                    if ctype.startswith("sg13g2_slgcp_")
                    else "0"
                )
                if isinstance(gclk_b, int) and clk_b is not None:
                    icg_map[gclk_b] = (clk_b, gate_b, sce_b)
                continue

            if is_seq_cell(ctype):
                rec = self._extract_seq_record(
                    cname, ctype, cdata, len(seq_records), in_port_names | out_port_names
                )
                seq_records.append(rec)
            else:
                conns = cdata.get("connections", {})
                if ctype == "$_BUF_":
                    a_l = conns.get("A", [])
                    y_l = conns.get("Y", [])
                    if len(a_l) == 1 and len(y_l) == 1 and isinstance(y_l[0], int):
                        clk_buf_map[y_l[0]] = a_l[0]
                elif ctype == "$buf":
                    a_l = conns.get("A", [])
                    y_l = conns.get("Y", [])
                    if len(a_l) == len(y_l):
                        for ab, yb in zip(a_l, y_l):
                            if isinstance(yb, int):
                                clk_buf_map[yb] = ab
                elif ctype.startswith(
                    ("sg13g2_buf_", "sg13g2_clkbuf_", "sg13g2_dlygate")
                ):
                    a_l = conns.get("A", [])
                    x_l = conns.get("X", [])
                    if len(a_l) == 1 and len(x_l) == 1 and isinstance(x_l[0], int):
                        clk_buf_map[x_l[0]] = a_l[0]
                comb_cells.append((cname, cdata))

        # 3. Analyze combinational cell dependencies & topologically sort
        # Map net bit -> comb cell index driving it
        comb_driver_of_bit: dict[int, int] = {}
        comb_in_bits: list[list[int]] = []
        comb_out_bits: list[list[int]] = []

        for idx, (cname, cdata) in enumerate(comb_cells):
            in_b, out_b = self._cell_io_bits(cname, cdata)
            comb_in_bits.append(in_b)
            comb_out_bits.append(out_b)
            for b in out_b:
                comb_driver_of_bit[b] = idx

        topo_order, cycles, cut_bits = self._topo_sort_comb(
            comb_cells, comb_in_bits, comb_out_bits, comb_driver_of_bit
        )

        if cycles and self.strict_acyclic:
            cyc_desc = " -> ".join(cycles[0] + [cycles[0][0]])
            raise CombinationalLoopError(
                f"Combinational loop detected in module '{self.mod_name}': {cyc_desc}"
            )

        # If combinational loop fallback is needed, allocate synthetic loop-cut
        # input slots ONLY in internal feedback mode? Wait: to avoid polluting
        # primary `in_ports` reflection while keeping `SimModule.checkWf == true`,
        # loop-cut feedback state is stored as synthetic internal input ports
        # prefixed with `__qz_loopcut_` ONLY when `cut_bits` is non-empty!
        loop_cut_records: list[tuple[str, list[int], int]] = []
        for c_idx, b in enumerate(cut_bits):
            nm = f"__qz_loopcut_{c_idx}_{self._name_for_bits([b], str(b))}"
            p_idx = len(self.in_ports)
            self.in_ports.append(PortDescIR(name=nm, width=1, slot=p_idx))
            loop_cut_records.append((nm, [b], p_idx))

        # 4. Initialize slot width table for `In ++ Reg` and register bus bit maps!
        for p in self.in_ports:
            self.widths.append(p.width)
        for rec in seq_records:
            self.widths.append(rec.width)

        # Register primary input port bits
        for p in self.in_ports:
            if p.name in ports:
                pbits = list(ports[p.name].get("bits", []))
                self._register_bus_bits(pbits, p.slot, p.width)

        # Register loop-cut feedback bits BEFORE evaluating combinational cells
        cut_bit_set = set(cut_bits)
        for nm, b_list, p_idx in loop_cut_records:
            self.bit_to_slot[b_list[0]] = (p_idx, 0, 1)

        # Register sequential cell Q bits (slots `len(in_ports) + rec.reg_idx`)
        n_in = len(self.in_ports)
        for rec in seq_records:
            reg_slot = n_in + rec.reg_idx
            if rec.q_bits:
                self._register_bus_bits(rec.q_bits, reg_slot, rec.width)

        # Emit complementary Q_N wires for standard-cell FFs (`dfrbp`, `dfstp`, `dfbbp`)
        for rec in seq_records:
            if rec.qn_bits:
                reg_slot = n_in + rec.reg_idx
                qn_slot = self.emit_not(rec.width, reg_slot)
                self._register_bus_bits(rec.qn_bits, qn_slot, rec.width)

        # 5. Lower all combinational cells in topological order!
        loop_cut_feedback_driver: dict[int, int] = {}
        for c_idx in topo_order:
            cname, cdata = comb_cells[c_idx]
            out_map = self._lower_comb_cell(cname, cdata)
            for out_bits_list, out_slot, out_w in out_map:
                for off, b in enumerate(out_bits_list):
                    if isinstance(b, int):
                        if b in cut_bit_set:
                            # Capture real feedback driver slot for delta convergence!
                            fb_bit_slot = self.emit_extract(out_w, off, 1, out_slot)
                            loop_cut_feedback_driver[b] = fb_bit_slot
                        else:
                            self.bit_to_slot[b] = (out_slot, off, out_w)

        loop_cuts_ir: list[LoopCutIR] = []
        for nm, b_list, p_idx in loop_cut_records:
            fb_slot = loop_cut_feedback_driver.get(b_list[0], p_idx)
            loop_cuts_ir.append(
                LoopCutIR(
                    name=nm,
                    width=1,
                    state_in_idx=p_idx,
                    feedback_slot=fb_slot,
                )
            )

        # 6. Build ClockDomain table (`posedge` & `negedge`, plus chained ICG sub-domains)
        domains_ir, dom_key_to_id = self._build_clock_domains(
            seq_records, icg_map, clk_buf_map, bit_to_inport_name, ports
        )

        # 7. Lower sequential cell next-state & async-reset cones into `RegDescIR`
        regs_ir: list[RegDescIR] = []
        latch_reset: list[str] = []

        for rec in seq_records:
            raw_clk, icg_en_terms = self._unwrap_clk(rec.clk_bit, icg_map, clk_buf_map)
            dom_id = dom_key_to_id[(raw_clk, rec.clk_edge, icg_en_terms)]
            reg_slot = n_in + rec.reg_idx
            next_slot, async_rst = self._lower_seq_logic(rec, reg_slot)

            regs_ir.append(
                RegDescIR(
                    name=rec.reg_name,
                    width=rec.width,
                    domain_id=dom_id,
                    next_slot=next_slot,
                    async_reset=async_rst,
                    is_cdc_sync=rec.is_cdc_sync,
                    init_val=rec.init_val,
                    init_xmask=rec.init_xmask,
                )
            )

            # Populate per-bit `latchReset` matching `Reg.sum`
            eff_init = rec.init_val
            eff_x = rec.init_xmask
            if eff_init is None and eff_x == 0 and async_rst is not None:
                eff_init = async_rst.reset_val_nat
                eff_x = async_rst.reset_xmask
            v_bits = eff_init if eff_init is not None else 0
            for bit_i in range(rec.width):
                if (eff_x >> bit_i) & 1:
                    latch_reset.append("undef")
                elif (v_bits >> bit_i) & 1:
                    latch_reset.append("one")
                else:
                    latch_reset.append("zero")

        # 8. Resolve primary output ports
        out_ports_ir: list[PortDescIR] = []
        for pname, pbits in self.out_ports_raw:
            oslot = self.resolve_bits(pbits)
            out_ports_ir.append(PortDescIR(name=pname, width=len(pbits), slot=oslot))

        sim_mod = SimModuleIR(
            name=self.mod_name,
            latch_reset=latch_reset,
            stmts=self.stmts,
            domains=domains_ir,
            regs=regs_ir,
            in_ports=self.in_ports,
            out_ports=out_ports_ir,
            bad_slots=[],
            blackboxes=[],
            loop_cuts=loop_cuts_ir,
            comb_cycles_detected=cycles,
        )
        sim_mod.check_wf()
        return sim_mod

    # ---- Sequential Cell Extraction & Next-State Lowering ----

    def _extract_seq_record(
        self,
        cname: str,
        ctype: str,
        cdata: dict[str, Any],
        reg_idx: int,
        reserved_port_names: set[str],
    ) -> _SeqRecord:
        conns = cdata.get("connections", {})
        params = cdata.get("parameters", {})
        attrs = cdata.get("attributes", {})

        q_bits = list(conns.get("Q", []))
        qn_bits = list(conns.get("Q_N", []))
        w = len(q_bits) if q_bits else len(qn_bits)
        if w == 0:
            raise SimIRLoweringError(
                f"Sequential cell {cname} ({ctype}) has empty Q and Q_N"
            )

        m_gate = _RE_GATE_DFF.match(ctype)
        if ctype in SEQ_WORD_CELLS:
            clk_list = conns.get("CLK", [])
            clk_bit = clk_list[0] if clk_list else "0"
            clk_pol = parse_yosys_param(params.get("CLK_POLARITY"), 1)
            clk_edge = "pos" if clk_pol != 0 else "neg"
        elif m_gate is not None:
            clk_list = conns.get("C", [])
            clk_bit = clk_list[0] if clk_list else "0"
            c_ch = next(v for k, v in m_gate.groupdict().items() if k.startswith("c") and v)
            clk_edge = "pos" if c_ch == "P" else "neg"
        elif is_sg13g2_seq_cell(ctype):
            clk_list = conns.get("CLK", [])
            clk_bit = clk_list[0] if clk_list else "0"
            clk_edge = "pos"
        else:
            raise SimIRLoweringError(f"Unhandled sequential cell {ctype}")

        name_bits = q_bits if q_bits else qn_bits
        raw_name = self._name_for_bits(name_bits, cname)
        if not q_bits and qn_bits and raw_name != cname:
            raw_name = f"{raw_name}$q"
        if raw_name in reserved_port_names:
            reg_name = f"{raw_name}$reg"
        else:
            reg_name = raw_name

        # Detect `(* cdc_sync *)` on either the cell OR any wire bit of Q / Q_N!
        cell_cdc = parse_yosys_param(attrs.get("cdc_sync"), 0) != 0
        wire_cdc = any(
            isinstance(b, int) and b in self.bit_cdc_sync for b in (q_bits or qn_bits)
        )
        is_cdc = cell_cdc or wire_cdc

        # Extract initial value (`init` attribute on netnames) if present
        has_init = False
        iv = 0
        ix = 0
        init_src = q_bits if q_bits else qn_bits
        invert_init = not bool(q_bits) and bool(qn_bits)
        for idx, b in enumerate(init_src):
            if isinstance(b, int) and b in self.bit_init_val:
                ch = self.bit_init_val[b]
                if ch == "1":
                    has_init = True
                    if not invert_init:
                        iv |= 1 << idx
                elif ch == "0":
                    has_init = True
                    if invert_init:
                        iv |= 1 << idx
                elif ch in "xXzZ?":
                    has_init = True
                    ix |= 1 << idx

        return _SeqRecord(
            cell_name=cname,
            cell_type=ctype,
            cell=cdata,
            reg_idx=reg_idx,
            reg_name=reg_name,
            width=w,
            q_bits=q_bits,
            qn_bits=qn_bits,
            clk_bit=clk_bit,
            clk_edge=clk_edge,
            is_cdc_sync=is_cdc,
            init_val=(iv if has_init else None),
            init_xmask=ix,
        )

    def _cond_1bit(self, bit_list: list[Any], polarity_high: bool) -> int:
        s = self.resolve_bits(bit_list[:1])
        return s if polarity_high else self.emit_not(1, s)

    def _lower_seq_logic(
        self, rec: _SeqRecord, q_slot: int
    ) -> tuple[int, AsyncResetIR | None]:
        ctype = rec.cell_type
        conns = rec.cell.get("connections", {})
        params = rec.cell.get("parameters", {})
        w = rec.width

        m_gate = _RE_GATE_DFF.match(ctype)

        # 1. Word-level sequential cells
        if ctype in SEQ_WORD_CELLS:
            d_slot = self.resolve_bits(list(conns.get("D", [])))
            nxt = d_slot
            arst: AsyncResetIR | None = None

            if ctype in ("$dffe", "$adffe"):
                en_pol = parse_yosys_param(params.get("EN_POLARITY"), 1) != 0
                en_act = self._cond_1bit(list(conns.get("EN", ["1"])), en_pol)
                nxt = self.emit_ite(w, en_act, d_slot, q_slot)

            if ctype in ("$sdff", "$sdffe", "$sdffce"):
                sr_pol = parse_yosys_param(params.get("SRST_POLARITY"), 1) != 0
                sr_val, sr_x = parse_yosys_param_4state(params.get("SRST_VALUE"), w)
                sr_const = self.emit_const(w, sr_val, sr_x)
                sr_act = self._cond_1bit(list(conns.get("SRST", ["0"])), sr_pol)
                if ctype == "$sdff":
                    nxt = self.emit_ite(w, sr_act, sr_const, d_slot)
                elif ctype == "$sdffe":
                    # SRST has priority over EN!
                    en_pol = parse_yosys_param(params.get("EN_POLARITY"), 1) != 0
                    en_act = self._cond_1bit(list(conns.get("EN", ["1"])), en_pol)
                    en_mux = self.emit_ite(w, en_act, d_slot, q_slot)
                    nxt = self.emit_ite(w, sr_act, sr_const, en_mux)
                else:  # $sdffce: EN gates SRST!
                    en_pol = parse_yosys_param(params.get("EN_POLARITY"), 1) != 0
                    en_act = self._cond_1bit(list(conns.get("EN", ["1"])), en_pol)
                    sr_mux = self.emit_ite(w, sr_act, sr_const, d_slot)
                    nxt = self.emit_ite(w, en_act, sr_mux, q_slot)

            if ctype in ("$adff", "$adffe"):
                ar_pol = parse_yosys_param(params.get("ARST_POLARITY"), 1)
                ar_val, ar_x = parse_yosys_param_4state(params.get("ARST_VALUE"), w)
                ar_slot = self.resolve_bits(list(conns.get("ARST", ["0"]))[:1])
                arst = AsyncResetIR(
                    rst_slot=ar_slot,
                    active_low=(ar_pol == 0),
                    reset_val_nat=ar_val,
                    reset_xmask=ar_x,
                )

            if ctype in ("$aldff", "$aldffe"):
                if ctype == "$aldffe":
                    en_pol = parse_yosys_param(params.get("EN_POLARITY"), 1) != 0
                    en_act = self._cond_1bit(list(conns.get("EN", ["1"])), en_pol)
                    nxt = self.emit_ite(w, en_act, d_slot, q_slot)
                al_pol = parse_yosys_param(params.get("ALOAD_POLARITY"), 1)
                al_bits = list(conns.get("ALOAD", ["0"]))[:1]
                al_slot = self.resolve_bits(al_bits)
                ad_bits = list(conns.get("AD", []))
                if all(isinstance(b, str) for b in ad_bits):
                    cval = sum(
                        (1 << i) for i, b in enumerate(ad_bits) if b == "1"
                    )
                    cxmask = sum(
                        (1 << i) for i, b in enumerate(ad_bits) if b in "xXzZ?"
                    )
                    arst = AsyncResetIR(
                        rst_slot=al_slot,
                        active_low=(al_pol == 0),
                        reset_val_nat=cval & ~cxmask,
                        reset_xmask=cxmask,
                    )
                else:
                    ad_slot = self.resolve_bits(ad_bits)
                    al_act = al_slot if al_pol != 0 else self.emit_not(1, al_slot)
                    nxt = self.emit_ite(w, al_act, ad_slot, nxt)
                    arst = AsyncResetIR(
                        rst_slot=al_slot,
                        active_low=(al_pol == 0),
                        reset_val_nat=0,
                        dyn_ad_slot=ad_slot,
                    )

            return nxt, arst

        # 2. Bit-level `$_DFF*` / `$_SDFF*` / `$_ALDFF*` cells
        if m_gate is not None:
            gd = m_gate.groupdict()
            d_slot = self.resolve_bits(list(conns.get("D", ["0"]))[:1])
            nxt = d_slot
            arst = None

            en_ch = gd.get("en2") or gd.get("en3") or gd.get("en5") or gd.get("en6") or gd.get("en8")
            ar_ch = gd.get("ar1") or gd.get("ar3")
            av_ch = gd.get("av1") or gd.get("av3")
            sr_ch = gd.get("sr4") or gd.get("sr5") or gd.get("sr6")
            sv_ch = gd.get("sv4") or gd.get("sv5") or gd.get("sv6")
            al_ch = gd.get("al7") or gd.get("al8")

            if ctype.startswith("$_SDFFCE_"):
                assert sr_ch and sv_ch and en_ch
                sr_act = self._cond_1bit(list(conns.get("R", ["0"])), sr_ch == "P")
                en_act = self._cond_1bit(list(conns.get("E", ["1"])), en_ch == "P")
                sr_c = self.emit_const(1, 1 if sv_ch == "1" else 0)
                nxt = self.emit_ite(1, en_act, self.emit_ite(1, sr_act, sr_c, d_slot), q_slot)
            else:
                if en_ch is not None:
                    en_act = self._cond_1bit(list(conns.get("E", ["1"])), en_ch == "P")
                    nxt = self.emit_ite(1, en_act, d_slot, q_slot)
                if sr_ch is not None and sv_ch is not None:
                    sr_act = self._cond_1bit(list(conns.get("R", ["0"])), sr_ch == "P")
                    sr_c = self.emit_const(1, 1 if sv_ch == "1" else 0)
                    nxt = self.emit_ite(1, sr_act, sr_c, nxt)

            if ar_ch is not None and av_ch is not None:
                r_slot = self.resolve_bits(list(conns.get("R", ["0"]))[:1])
                arst = AsyncResetIR(
                    rst_slot=r_slot,
                    active_low=(ar_ch == "N"),
                    reset_val_nat=(1 if av_ch == "1" else 0),
                )

            if al_ch is not None:
                l_slot = self.resolve_bits(list(conns.get("L", ["0"]))[:1])
                ad_bits = list(conns.get("AD", ["0"]))[:1]
                if all(isinstance(b, str) for b in ad_bits):
                    arst = AsyncResetIR(
                        rst_slot=l_slot,
                        active_low=(al_ch == "N"),
                        reset_val_nat=(1 if ad_bits[0] == "1" else 0),
                    )
                else:
                    ad_slot = self.resolve_bits(ad_bits)
                    l_act = l_slot if al_ch == "P" else self.emit_not(1, l_slot)
                    nxt = self.emit_ite(1, l_act, ad_slot, nxt)
                    arst = AsyncResetIR(
                        rst_slot=l_slot,
                        active_low=(al_ch == "N"),
                        reset_val_nat=0,
                        dyn_ad_slot=ad_slot,
                    )

            return nxt, arst

        # 3. IHP `sg13g2_*` standard-cell flip-flops
        if is_sg13g2_seq_cell(ctype):
            d_slot = self.resolve_bits(list(conns.get("D", ["0"]))[:1])
            if ctype.startswith(("sg13g2_sdfbbp_", "sg13g2_sdfrbp_", "sg13g2_sdfrbpq_")):
                scd = self.resolve_bits(list(conns.get("SCD", ["0"]))[:1])
                sce = self.resolve_bits(list(conns.get("SCE", ["0"]))[:1])
                d_slot = self.emit_ite(1, sce, scd, d_slot)

            if ctype.startswith(
                ("sg13g2_dfrbp_", "sg13g2_dfrbpq_", "sg13g2_sdfrbp_", "sg13g2_sdfrbpq_")
            ):
                rb = self.resolve_bits(list(conns.get("RESET_B", ["1"]))[:1])
                return d_slot, AsyncResetIR(rst_slot=rb, active_low=True, reset_val_nat=0)

            if ctype.startswith("sg13g2_dfstp_"):
                sb = self.resolve_bits(list(conns.get("SET_B", ["1"]))[:1])
                return d_slot, AsyncResetIR(rst_slot=sb, active_low=True, reset_val_nat=1)

            if ctype.startswith(("sg13g2_dfbbp_", "sg13g2_sdfbbp_")):
                rb = self.resolve_bits(list(conns.get("RESET_B", ["1"]))[:1])
                sb = self.resolve_bits(list(conns.get("SET_B", ["1"]))[:1])
                # Both RESET_B=0 or SET_B=0 act asynchronously; RESET_B dominates or SET_B presets
                any_n = self.emit_bin("and", 1, rb, sb)
                set_act = self.emit_not(1, sb)
                one = self.emit_const(1, 1)
                nxt = self.emit_ite(1, set_act, one, d_slot)
                return nxt, AsyncResetIR(
                    rst_slot=any_n,
                    active_low=True,
                    reset_val_nat=0,
                    dyn_ad_slot=self.emit_ite(1, self.emit_not(1, rb), self.emit_const(1, 0), one),
                )

        raise SimIRLoweringError(f"Unhandled sequential cell {ctype}")

    # ---- Clock Domain Extraction ----

    @staticmethod
    def _unwrap_clk(
        raw_clk: Any,
        icg_map: dict[int, tuple[Any, Any, Any]],
        clk_buf_map: dict[int, Any],
    ) -> tuple[Any, tuple[tuple[Any, Any], ...]]:
        """Iteratively unwrap chained ICGs and CTS clock buffers."""
        en_terms: list[tuple[Any, Any]] = []
        visited: set[int] = set()
        cur = raw_clk
        while isinstance(cur, int) and cur not in visited:
            if cur in icg_map:
                visited.add(cur)
                parent_clk, gate_b, sce_b = icg_map[cur]
                en_terms.append((gate_b, sce_b))
                cur = parent_clk
            elif cur in clk_buf_map:
                visited.add(cur)
                cur = clk_buf_map[cur]
            else:
                break
        return cur, tuple(en_terms)

    def _build_clock_domains(
        self,
        seq_records: list[_SeqRecord],
        icg_map: dict[int, tuple[Any, Any, Any]],
        clk_buf_map: dict[int, Any],
        bit_to_inport_name: dict[int, str],
        ports: dict[str, Any],
    ) -> tuple[
        list[ClockDomainIR],
        dict[tuple[Any, str, tuple[tuple[Any, Any], ...]], int],
    ]:
        raw_keys: set[tuple[Any, str, tuple[tuple[Any, Any], ...]]] = set()
        for rec in seq_records:
            cb, en_terms = self._unwrap_clk(rec.clk_bit, icg_map, clk_buf_map)
            raw_keys.add((cb, rec.clk_edge, en_terms))

        if not raw_keys:
            # Purely combinational module: add default `clk` domain if `clk` port exists
            dom0_name = "clk" if "clk" in ports else "comb_clk"
            return [ClockDomainIR(id=0, name=dom0_name, edge="pos", icg_en_slot=None)], {}

        def dom_name_of(clk_b: Any, en_terms: tuple[tuple[Any, Any], ...]) -> str:
            if isinstance(clk_b, int) and clk_b in bit_to_inport_name:
                base = bit_to_inport_name[clk_b]
            elif isinstance(clk_b, int):
                base = self._name_for_bits([clk_b], f"clk_{clk_b}")
            else:
                base = f"const_clk_{clk_b}"
            if en_terms:
                if len(en_terms) == 1 and en_terms[0][1] == "0":
                    return f"{base}$icg_{en_terms[0][0]}"
                suffix = "_".join(
                    f"{g}" if s == "0" else f"{g}or{s}" for g, s in en_terms
                )
                return f"{base}$icg_{suffix}"
            return base

        # Sort deterministically: `("clk", "pos", ())` first if present, then
        # primary input clocks before derived clocks, then alphabetical by `(name, edge)`.
        def sort_key(
            item: tuple[Any, str, tuple[tuple[Any, Any], ...]]
        ) -> tuple[int, int, str, int, str]:
            cb, edge, en_terms = item
            nm = dom_name_of(cb, en_terms)
            is_sys_clk = 0 if (nm == "clk" and edge == "pos" and not en_terms) else 1
            is_in_port = 0 if (isinstance(cb, int) and cb in bit_to_inport_name) else 1
            edge_ord = 0 if edge == "pos" else 1
            return (is_sys_clk, is_in_port, nm, edge_ord, str(en_terms))

        sorted_keys = sorted(raw_keys, key=sort_key)
        domains: list[ClockDomainIR] = []
        key_to_id: dict[tuple[Any, str, tuple[tuple[Any, Any], ...]], int] = {}

        for idx, k in enumerate(sorted_keys):
            cb, edge, en_terms = k
            nm = dom_name_of(cb, en_terms)
            icg_slot: int | None = None
            if en_terms:
                term_slots: list[int] = []
                for gate_b, sce_b in en_terms:
                    g_slot = self.resolve_bits([gate_b])
                    if sce_b != "0":
                        s_slot = self.resolve_bits([sce_b])
                        term_slots.append(self.emit_bin("or", 1, g_slot, s_slot))
                    else:
                        term_slots.append(g_slot)
                acc_en = term_slots[0]
                for ts in term_slots[1:]:
                    acc_en = self.emit_bin("and", 1, acc_en, ts)
                icg_slot = acc_en
            domains.append(
                ClockDomainIR(id=idx, name=nm, edge=edge, icg_en_slot=icg_slot)
            )
            key_to_id[k] = idx

        return domains, key_to_id

    # ---- Combinational Cell Dependency & Topological Sort ----

    def _cell_io_bits(
        self, cname: str, cdata: dict[str, Any]
    ) -> tuple[list[int], list[int]]:
        conns = cdata.get("connections", {})
        pdirs = cdata.get("port_directions", {})
        ctype = cdata.get("type", "")
        in_b: list[int] = []
        out_b: list[int] = []
        for pname, blist in conns.items():
            d = pdirs.get(pname)
            if d is None:
                # Infer direction for standard gate ports if port_directions omitted
                if pname in ("Y", "X", "Q", "Q_N", "LO", "HI", "L_HI", "L_LO", "GCLK"):
                    d = "output"
                else:
                    d = "input"
            int_bits = [b for b in blist if isinstance(b, int)]
            if d == "output":
                out_b.extend(int_bits)
            elif d == "input":
                in_b.extend(int_bits)
            else:
                raise SimIRLoweringError(
                    f"Unsupported inout port '{pname}' on cell '{cname}' ({ctype})"
                )
        return in_b, out_b

    def _topo_sort_comb(
        self,
        comb_cells: list[tuple[str, dict[str, Any]]],
        comb_in_bits: list[list[int]],
        comb_out_bits: list[list[int]],
        comb_driver_of_bit: dict[int, int],
    ) -> tuple[list[int], list[list[str]], list[int]]:
        """Kahn topological sort + exact cycle finder & loop-cut breaker."""
        n = len(comb_cells)
        adj: list[set[int]] = [set() for _ in range(n)]
        indeg = [0] * n

        for u in range(n):
            preds: set[int] = set()
            for b in comb_in_bits[u]:
                v = comb_driver_of_bit.get(b)
                if v is not None:
                    preds.add(v)
            indeg[u] = len(preds)
            for v in preds:
                adj[v].add(u)

        # Min-heap / deque in deterministic index order
        ready = [i for i in range(n) if indeg[i] == 0]
        order: list[int] = []
        head = 0
        while head < len(ready):
            u = ready[head]
            head += 1
            order.append(u)
            for w in sorted(adj[u]):
                indeg[w] -= 1
                if indeg[w] == 0:
                    ready.append(w)

        if len(order) == n:
            return order, [], []

        # Cycles exist! Find feedback cycles & minimal cut bits to break all cycles.
        in_order = set(order)
        rem = [i for i in range(n) if i not in in_order]
        cycles: list[list[str]] = []
        cut_bits: list[int] = []
        cut_set: set[int] = set()

        # Iteratively peel cycles until DAG is acyclic
        cur_driver = dict(comb_driver_of_bit)
        while True:
            # Find one cycle in remaining subgraph
            state = {u: 0 for u in rem}  # 0=unvisited, 1=visiting, 2=done
            parent: dict[int, int] = {}
            found_cycle: list[int] | None = None

            for start in rem:
                if state[start] != 0:
                    continue
                stack: list[tuple[int, list[int], int]] = []
                state[start] = 1
                succs0 = [
                    w
                    for w in sorted(adj[start])
                    if w not in in_order
                ]
                stack.append((start, succs0, 0))
                while stack and found_cycle is None:
                    u, succs, idx = stack[-1]
                    if idx >= len(succs):
                        state[u] = 2
                        stack.pop()
                        continue
                    stack[-1] = (u, succs, idx + 1)
                    w = succs[idx]
                    # Verify edge u -> w is still active (not already cut)
                    still_active = any(
                        cur_driver.get(b) == u and b not in cut_set
                        for b in comb_in_bits[w]
                    )
                    if not still_active:
                        continue
                    if state.get(w, 2) == 1:
                        # Reconstruct cycle w -> ... -> u
                        cyc_nodes = [u]
                        cur = u
                        while cur != w:
                            cur = parent[cur]
                            cyc_nodes.append(cur)
                        cyc_nodes.reverse()
                        found_cycle = cyc_nodes
                        break
                    if state.get(w, 2) == 0:
                        parent[w] = u
                        state[w] = 1
                        w_succs = [x for x in sorted(adj[w]) if x not in in_order]
                        stack.append((w, w_succs, 0))
                if found_cycle is not None:
                    break

            if found_cycle is None:
                break

            cycles.append([comb_cells[u][0] for u in found_cycle])
            # Cut the back-edge `found_cycle[-1] -> found_cycle[0]`
            u_back = found_cycle[-1]
            w_head = found_cycle[0]
            for b in comb_in_bits[w_head]:
                if cur_driver.get(b) == u_back and b not in cut_set:
                    cut_set.add(b)
                    cut_bits.append(b)

            # Re-run Kahn with `cut_set` edges removed
            adj2: list[set[int]] = [set() for _ in range(n)]
            indeg2 = [0] * n
            for u in range(n):
                preds2: set[int] = set()
                for b in comb_in_bits[u]:
                    if b in cut_set:
                        continue
                    v = cur_driver.get(b)
                    if v is not None:
                        preds2.add(v)
                indeg2[u] = len(preds2)
                for v in preds2:
                    adj2[v].add(u)
            ready2 = [i for i in range(n) if indeg2[i] == 0]
            order2: list[int] = []
            h2 = 0
            while h2 < len(ready2):
                u = ready2[h2]
                h2 += 1
                order2.append(u)
                for w in sorted(adj2[u]):
                    indeg2[w] -= 1
                    if indeg2[w] == 0:
                        ready2.append(w)
            if len(order2) == n:
                return order2, cycles, cut_bits
            order = order2
            in_order = set(order2)
            rem = [i for i in range(n) if i not in in_order]

        return order + rem, cycles, cut_bits

    # ---- Combinational Cell Lowering (Yosys Word, Gate & SG13G2 Cells) ----

    def _reduce_xor_slot(self, w: int, a_slot: int) -> int:
        """O(log W) balanced XOR reduction tree."""
        cur_w = w
        cur_s = a_slot
        carry_bit: int | None = None
        while cur_w > 1:
            half = cur_w // 2
            lo = self.emit_extract(cur_w, 0, half, cur_s)
            hi = self.emit_extract(cur_w, half, half, cur_s)
            folded = self.emit_bin("xor", half, lo, hi)
            if cur_w % 2 == 1:
                top_b = self.emit_extract(cur_w, 2 * half, 1, cur_s)
                carry_bit = (
                    top_b
                    if carry_bit is None
                    else self.emit_bin("xor", 1, carry_bit, top_b)
                )
            cur_s = folded
            cur_w = half
        if carry_bit is not None:
            cur_s = self.emit_bin("xor", 1, cur_s, carry_bit)
        return cur_s

    def _lower_comb_cell(
        self, cname: str, cdata: dict[str, Any]
    ) -> list[tuple[list[Any], int, int]]:
        ctype = cdata.get("type", "")
        conns = cdata.get("connections", {})
        params = cdata.get("parameters", {})

        # Helper for standard `A` (, `B`) -> `Y` word-level parameters
        def p_int(k: str, d: int = 0) -> int:
            return parse_yosys_param(params.get(k), d)

        # ---- 1. Unary Word-Level Cells ----
        if ctype in ("$not", "$pos", "$neg", "$buf"):
            a_bits = list(conns["A"])
            y_bits = list(conns["Y"])
            aw = len(a_bits)
            yw = len(y_bits)
            if yw == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            a_signed = p_int("A_SIGNED") != 0
            a_ext = (
                self.emit_const(yw, 0)
                if aw == 0
                else self.emit_ext(a_signed, aw, yw, self.resolve_bits(a_bits))
            )
            if ctype in ("$pos", "$buf"):
                y_s = a_ext
            elif ctype == "$not":
                y_s = self.emit_not(yw, a_ext)
            else:  # $neg
                z = self.emit_const(yw, 0)
                y_s = self.emit_bin("sub", yw, z, a_ext)
            return [(y_bits, y_s, yw)]

        # ---- 2. Reduction & Logical Unary Cells ----
        if ctype in (
            "$reduce_and",
            "$reduce_or",
            "$reduce_bool",
            "$reduce_xor",
            "$reduce_xnor",
            "$logic_not",
        ):
            a_bits = list(conns["A"])
            y_bits = list(conns["Y"])
            aw = len(a_bits)
            yw = len(y_bits)
            if yw == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            if aw == 0:
                b1 = self.emit_const(
                    1, 1 if ctype in ("$reduce_and", "$reduce_xnor", "$logic_not") else 0
                )
            else:
                a_s = self.resolve_bits(a_bits)
                if ctype == "$reduce_and":
                    ones = self.emit_const(aw, (1 << aw) - 1)
                    b1 = self.emit_bin("eq", aw, a_s, ones)
                elif ctype in ("$reduce_or", "$reduce_bool"):
                    z = self.emit_const(aw, 0)
                    b1 = self.emit_not(1, self.emit_bin("eq", aw, a_s, z))
                elif ctype == "$logic_not":
                    z = self.emit_const(aw, 0)
                    b1 = self.emit_bin("eq", aw, a_s, z)
                elif ctype == "$reduce_xor":
                    b1 = self._reduce_xor_slot(aw, a_s)
                else:  # $reduce_xnor
                    b1 = self.emit_not(1, self._reduce_xor_slot(aw, a_s))
            y_s = self.emit_ext(False, 1, yw, b1)
            return [(y_bits, y_s, yw)]

        # ---- 3. Logical Binary Cells (`$logic_and`, `$logic_or`) ----
        if ctype in ("$logic_and", "$logic_or"):
            a_bits = list(conns["A"])
            b_bits = list(conns["B"])
            y_bits = list(conns["Y"])
            aw, bw, yw = len(a_bits), len(b_bits), len(y_bits)
            if yw == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            a_nz = (
                self.emit_const(1, 0)
                if aw == 0
                else self.emit_not(
                    1, self.emit_bin("eq", aw, self.resolve_bits(a_bits), self.emit_const(aw, 0))
                )
            )
            b_nz = (
                self.emit_const(1, 0)
                if bw == 0
                else self.emit_not(
                    1, self.emit_bin("eq", bw, self.resolve_bits(b_bits), self.emit_const(bw, 0))
                )
            )
            op_k = "and" if ctype == "$logic_and" else "or"
            b1 = self.emit_bin(op_k, 1, a_nz, b_nz)
            return [(y_bits, self.emit_ext(False, 1, yw, b1), yw)]

        # ---- 4. Binary Bitwise & Arithmetic Word-Level Cells ----
        if ctype in ("$and", "$or", "$xor", "$xnor", "$add", "$sub", "$mul"):
            a_bits = list(conns["A"])
            b_bits = list(conns["B"])
            y_bits = list(conns["Y"])
            aw, bw, yw = len(a_bits), len(b_bits), len(y_bits)
            if yw == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            # IEEE 1364 & Yosys simlib.v: binary operands sign-extend IFF BOTH are signed!
            is_signed = (p_int("A_SIGNED") != 0) and (p_int("B_SIGNED") != 0)
            cw = max(aw, bw, yw)
            a_ext = (
                self.emit_const(cw, 0)
                if aw == 0
                else self.emit_ext(is_signed, aw, cw, self.resolve_bits(a_bits))
            )
            b_ext = (
                self.emit_const(cw, 0)
                if bw == 0
                else self.emit_ext(is_signed, bw, cw, self.resolve_bits(b_bits))
            )
            if ctype == "$xnor":
                res = self.emit_not(cw, self.emit_bin("xor", cw, a_ext, b_ext))
            else:
                res = self.emit_bin(ctype[1:], cw, a_ext, b_ext)
            y_s = self.emit_ext(False, cw, yw, res)
            return [(y_bits, y_s, yw)]

        # ---- 5. Shift Word-Level Cells (`$shl`, `$shr`, `$sshl`, `$sshr`, `$shift`, `$shiftx`) ----
        if ctype in ("$shl", "$sshl", "$shr", "$sshr", "$shift", "$shiftx"):
            a_bits = list(conns["A"])
            b_bits = list(conns["B"])
            y_bits = list(conns["Y"])
            aw, bw, yw = len(a_bits), len(b_bits), len(y_bits)
            if yw == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            a_signed = p_int("A_SIGNED") != 0
            b_signed = p_int("B_SIGNED") != 0
            cw = max(aw, yw)

            if ctype == "$shiftx":
                if aw == 0:
                    a_ext = self.emit_shift(
                        "shiftx", cw, 32, self.emit_const(cw, 0), self.emit_const(32, cw)
                    )
                else:
                    a_s = self.resolve_bits(a_bits)
                    if aw < cw:
                        pad_w = cw - aw
                        pad_x = self.emit_shift(
                            "shiftx",
                            pad_w,
                            32,
                            self.emit_const(pad_w, 0),
                            self.emit_const(32, pad_w),
                        )
                        a_ext = self.emit_concat(pad_w, aw, pad_x, a_s)
                    else:
                        a_ext = a_s
            else:
                a_ext = (
                    self.emit_const(cw, 0)
                    if aw == 0
                    else self.emit_ext(a_signed, aw, cw, self.resolve_bits(a_bits))
                )

            if bw == 0:
                return [(y_bits, self.emit_ext(False, cw, yw, a_ext), yw)]
            b_s = self.resolve_bits(b_bits)

            if ctype in ("$shl", "$sshl"):
                sh = self.emit_shift("shl", cw, bw, a_ext, b_s)
                return [(y_bits, self.emit_ext(False, cw, yw, sh), yw)]

            if ctype == "$shr":
                # In Yosys simlib.v: `A_SIGNED ? ($signed(A) >> B) : (A >> B)`
                sh = self.emit_shift("lshr", cw, bw, a_ext, b_s)
                return [(y_bits, self.emit_ext(False, cw, yw, sh), yw)]

            if ctype == "$sshr":
                kind = "ashr" if a_signed else "lshr"
                sh = self.emit_shift(kind, cw, bw, a_ext, b_s)
                return [(y_bits, self.emit_ext(False, cw, yw, sh), yw)]

            if ctype == "$shiftx":
                rsh = self.emit_shift("shiftx", cw, bw, a_ext, b_s)
                if b_signed:
                    b_neg_cond = self.emit_extract(bw, bw - 1, 1, b_s)
                    neg_b = self.emit_bin("sub", bw, self.emit_const(bw, 0), b_s)
                    lsh = self.emit_shift("shl", cw, bw, a_ext, neg_b)
                    all_x_cw = self.emit_shift(
                        "shiftx", cw, 32, self.emit_const(cw, 0), self.emit_const(32, cw)
                    )
                    low_mask = self.emit_not(
                        cw,
                        self.emit_shift(
                            "shl", cw, bw, self.emit_const(cw, (1 << cw) - 1), neg_b
                        ),
                    )
                    lsh_x = self.emit_bin(
                        "or", cw, lsh, self.emit_bin("and", cw, all_x_cw, low_mask)
                    )
                    res = self.emit_ite(cw, b_neg_cond, lsh_x, rsh)
                else:
                    res = rsh
                return [(y_bits, self.emit_ext(False, cw, yw, res), yw)]

            # `$shift`: right shift by B (if B_SIGNED and B < 0, left shift by -B)
            rsh = self.emit_shift("lshr", cw, bw, a_ext, b_s)
            if b_signed:
                b_neg_cond = self.emit_extract(bw, bw - 1, 1, b_s)
                neg_b = self.emit_bin("sub", bw, self.emit_const(bw, 0), b_s)
                lsh = self.emit_shift("shl", cw, bw, a_ext, neg_b)
                res = self.emit_ite(cw, b_neg_cond, lsh, rsh)
            else:
                res = rsh
            return [(y_bits, self.emit_ext(False, cw, yw, res), yw)]

        # ---- 6. Comparison Word-Level Cells ----
        if ctype in ("$eq", "$ne", "$eqx", "$nex", "$lt", "$le", "$gt", "$ge"):
            a_bits = list(conns["A"])
            b_bits = list(conns["B"])
            y_bits = list(conns["Y"])
            aw, bw, yw = len(a_bits), len(b_bits), len(y_bits)
            if yw == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            is_signed = (p_int("A_SIGNED") != 0) and (p_int("B_SIGNED") != 0)
            cw = max(aw, bw)
            if cw == 0:
                b1 = self.emit_const(
                    1, 1 if ctype in ("$eq", "$eqx", "$le", "$ge") else 0
                )
                return [(y_bits, self.emit_ext(False, 1, yw, b1), yw)]
            a_ext = (
                self.emit_const(cw, 0)
                if aw == 0
                else self.emit_ext(is_signed, aw, cw, self.resolve_bits(a_bits))
            )
            b_ext = (
                self.emit_const(cw, 0)
                if bw == 0
                else self.emit_ext(is_signed, bw, cw, self.resolve_bits(b_bits))
            )
            lt_op = "slt" if is_signed else "ult"

            if ctype == "$eq":
                b1 = self.emit_bin("eq", cw, a_ext, b_ext)
            elif ctype == "$ne":
                b1 = self.emit_not(1, self.emit_bin("eq", cw, a_ext, b_ext))
            elif ctype == "$eqx":
                b1 = self.emit_bin("eqx", cw, a_ext, b_ext)
            elif ctype == "$nex":
                b1 = self.emit_not(1, self.emit_bin("eqx", cw, a_ext, b_ext))
            elif ctype == "$lt":
                b1 = self.emit_bin(lt_op, cw, a_ext, b_ext)
            elif ctype == "$gt":
                b1 = self.emit_bin(lt_op, cw, b_ext, a_ext)
            elif ctype == "$le":
                b1 = self.emit_not(1, self.emit_bin(lt_op, cw, b_ext, a_ext))
            else:  # $ge
                b1 = self.emit_not(1, self.emit_bin(lt_op, cw, a_ext, b_ext))
            return [(y_bits, self.emit_ext(False, 1, yw, b1), yw)]

        # ---- 7. Multiplexers & Slice/Concat ----
        if ctype == "$mux":
            a_bits = list(conns["A"])
            b_bits = list(conns["B"])
            s_bits = list(conns["S"])
            y_bits = list(conns["Y"])
            w = len(y_bits)
            if w == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            y_s = self.emit_ite(
                w,
                self.resolve_bits(s_bits[:1]),
                self.resolve_bits(b_bits),
                self.resolve_bits(a_bits),
            )
            return [(y_bits, y_s, w)]

        if ctype == "$pmux":
            a_bits = list(conns["A"])
            b_bits = list(conns["B"])
            s_bits = list(conns["S"])
            y_bits = list(conns["Y"])
            w = len(y_bits)
            sw = len(s_bits)
            if w == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            attrs = cdata.get("attributes", {})
            full_case_x_def = (
                parse_yosys_param(attrs.get("full_case"), 0) != 0
                and sw > 0
                and all(isinstance(b, str) and b in "xXzZ?" for b in a_bits)
            )
            acc = self.emit_const(w, 0) if full_case_x_def else self.resolve_bits(a_bits)
            if sw == 0:
                return [(y_bits, acc, w)]
            for idx in range(sw):
                si = self.resolve_bits([s_bits[idx]])
                bi = self.resolve_bits(b_bits[idx * w : (idx + 1) * w])
                acc = self.emit_ite(w, si, bi, acc)
            # Match Yosys `simlib.v:1712-1727`: in 4-state (`Bits4X`), propagate
            # all-X whenever ANY select bit is X, S is multi-hot (`(S & (S-1)) != 0`),
            # or a `full_case` all-X default is selected (`S == 0`), while keeping
            # 2-state clean (`ambig_ok == 1`) with zero spurious `const_xmask` ops!
            s_vec = self.resolve_bits(s_bits)
            s_known = self.emit_bin("eq", sw, s_vec, s_vec)
            bad_cond: int | None = None
            if sw >= 2:
                s_m1 = self.emit_bin("sub", sw, s_vec, self.emit_const(sw, 1))
                s_mh_bits = self.emit_bin("and", sw, s_vec, s_m1)
                bad_cond = self.emit_not(
                    1, self.emit_bin("eq", sw, s_mh_bits, self.emit_const(sw, 0))
                )
            if full_case_x_def:
                s_zero = self.emit_bin("eq", sw, s_vec, self.emit_const(sw, 0))
                bad_cond = (
                    s_zero
                    if bad_cond is None
                    else self.emit_bin("or", 1, bad_cond, s_zero)
                )
            if bad_cond is not None:
                bad_x = self.emit_shift("shiftx", 1, 1, self.emit_const(1, 0), bad_cond)
                ambig_ok = self.emit_bin("and", 1, s_known, self.emit_not(1, bad_x))
            else:
                ambig_ok = s_known
            acc = self.emit_ite(w, ambig_ok, acc, self.emit_not(w, acc))
            return [(y_bits, acc, w)]

        if ctype == "$bwmux":
            a_bits = list(conns["A"])
            b_bits = list(conns["B"])
            s_bits = list(conns["S"])
            y_bits = list(conns["Y"])
            w = len(y_bits)
            if w == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            a_s = self.resolve_bits(a_bits)
            b_s = self.resolve_bits(b_bits)
            s_s = self.resolve_bits(s_bits)
            # IEEE 1364 consensus term `(A & B)` keeps `X ? 1 : 1 == 1` in Bits4X!
            t_part = self.emit_bin("and", w, s_s, b_s)
            f_part = self.emit_bin("and", w, self.emit_not(w, s_s), a_s)
            cons = self.emit_bin("and", w, a_s, b_s)
            res = self.emit_bin("or", w, self.emit_bin("or", w, t_part, f_part), cons)
            return [(y_bits, res, w)]

        if ctype == "$bmux":
            a_bits = list(conns["A"])
            s_bits = list(conns["S"])
            y_bits = list(conns["Y"])
            w = len(y_bits)
            sw = len(s_bits)
            if w == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            chunks = [
                self.resolve_bits(a_bits[i * w : (i + 1) * w])
                for i in range(1 << sw)
            ]
            for bit_i in range(sw):
                si = self.resolve_bits([s_bits[bit_i]])
                nxt_chunks: list[int] = []
                for j in range(0, len(chunks), 2):
                    nxt_chunks.append(self.emit_ite(w, si, chunks[j + 1], chunks[j]))
                chunks = nxt_chunks
            return [(y_bits, chunks[0], w)]

        if ctype == "$slice":
            a_bits = list(conns["A"])
            y_bits = list(conns["Y"])
            off = max(0, p_int("OFFSET", 0))
            yw = len(y_bits)
            if yw == 0:
                return [(y_bits, self.emit_const(0, 0), 0)]
            sliced = list(a_bits[off : off + yw])
            if len(sliced) < yw:
                sliced.extend(["0"] * (yw - len(sliced)))
            return [(y_bits, self.resolve_bits(sliced), yw)]

        if ctype == "$concat":
            a_bits = list(conns["A"])
            b_bits = list(conns["B"])
            y_bits = list(conns["Y"])
            return [(y_bits, self.resolve_bits(a_bits + b_bits), len(y_bits))]

        # ---- 8. Bit-Level Yosys Gate Cells (`$_*`) ----
        if ctype in (
            "$_BUF_",
            "$_NOT_",
            "$_AND_",
            "$_NAND_",
            "$_OR_",
            "$_NOR_",
            "$_XOR_",
            "$_XNOR_",
            "$_ANDNOT_",
            "$_ORNOT_",
            "$_MUX_",
            "$_NMUX_",
            "$_AOI3_",
            "$_OAI3_",
            "$_AOI4_",
            "$_OAI4_",
        ):
            y_bits = list(conns["Y"])
            a = self.resolve_bits(list(conns["A"])[:1])
            if ctype == "$_BUF_":
                return [(y_bits, a, 1)]
            if ctype == "$_NOT_":
                return [(y_bits, self.emit_not(1, a), 1)]
            b = self.resolve_bits(list(conns["B"])[:1])
            if ctype == "$_AND_":
                return [(y_bits, self.emit_bin("and", 1, a, b), 1)]
            if ctype == "$_NAND_":
                return [(y_bits, self.emit_not(1, self.emit_bin("and", 1, a, b)), 1)]
            if ctype == "$_OR_":
                return [(y_bits, self.emit_bin("or", 1, a, b), 1)]
            if ctype == "$_NOR_":
                return [(y_bits, self.emit_not(1, self.emit_bin("or", 1, a, b)), 1)]
            if ctype == "$_XOR_":
                return [(y_bits, self.emit_bin("xor", 1, a, b), 1)]
            if ctype == "$_XNOR_":
                return [(y_bits, self.emit_not(1, self.emit_bin("xor", 1, a, b)), 1)]
            if ctype == "$_ANDNOT_":
                return [(y_bits, self.emit_bin("and", 1, a, self.emit_not(1, b)), 1)]
            if ctype == "$_ORNOT_":
                return [(y_bits, self.emit_bin("or", 1, a, self.emit_not(1, b)), 1)]
            if ctype in ("$_MUX_", "$_NMUX_"):
                s = self.resolve_bits(list(conns["S"])[:1])
                m = self.emit_ite(1, s, b, a)
                return [(y_bits, m if ctype == "$_MUX_" else self.emit_not(1, m), 1)]
            c = self.resolve_bits(list(conns["C"])[:1])
            if ctype == "$_AOI3_":
                ab = self.emit_bin("and", 1, a, b)
                return [(y_bits, self.emit_not(1, self.emit_bin("or", 1, ab, c)), 1)]
            if ctype == "$_OAI3_":
                ab = self.emit_bin("or", 1, a, b)
                return [(y_bits, self.emit_not(1, self.emit_bin("and", 1, ab, c)), 1)]
            d = self.resolve_bits(list(conns["D"])[:1])
            if ctype == "$_AOI4_":
                ab = self.emit_bin("and", 1, a, b)
                cd = self.emit_bin("and", 1, c, d)
                return [(y_bits, self.emit_not(1, self.emit_bin("or", 1, ab, cd)), 1)]
            # $_OAI4_
            ab = self.emit_bin("or", 1, a, b)
            cd = self.emit_bin("or", 1, c, d)
            return [(y_bits, self.emit_not(1, self.emit_bin("and", 1, ab, cd)), 1)]

        # ---- 9. IHP `sg13g2_*` Combinational Standard Cells ----
        if ctype.startswith("sg13g2_"):
            return self._lower_sg13g2_comb(cname, ctype, conns)

        raise SimIRLoweringError(
            f"Unsupported cell type '{ctype}' (instance '{cname}') in '{self.mod_name}'"
        )

    def _lower_sg13g2_comb(
        self, cname: str, ctype: str, conns: dict[str, Any]
    ) -> list[tuple[list[Any], int, int]]:
        def b1(pin: str) -> int:
            return self.resolve_bits(list(conns[pin])[:1])

        if ctype == "sg13g2_tiehi":
            pin = "L_HI" if "L_HI" in conns else next(iter(conns))
            return [(list(conns[pin]), self.emit_const(1, 1), 1)]
        if ctype == "sg13g2_tielo":
            pin = "L_LO" if "L_LO" in conns else next(iter(conns))
            return [(list(conns[pin]), self.emit_const(1, 0), 1)]
        if ctype.startswith("sg13g2_inv_"):
            return [(list(conns["Y"]), self.emit_not(1, b1("A")), 1)]
        if ctype.startswith(("sg13g2_buf_", "sg13g2_clkbuf_", "sg13g2_dlygate")):
            return [(list(conns["X"]), b1("A"), 1)]
        if ctype.startswith(("sg13g2_and2_", "sg13g2_and3_", "sg13g2_and4_")):
            pins = [p for p in ("A", "B", "C", "D") if p in conns]
            acc = b1(pins[0])
            for p in pins[1:]:
                acc = self.emit_bin("and", 1, acc, b1(p))
            return [(list(conns["X"]), acc, 1)]
        if ctype.startswith("sg13g2_nand2b_"):
            v = self.emit_bin("and", 1, self.emit_not(1, b1("A_N")), b1("B"))
            return [(list(conns["Y"]), self.emit_not(1, v), 1)]
        if ctype.startswith("sg13g2_nand3b_"):
            v = self.emit_bin("and", 1, self.emit_not(1, b1("A_N")), b1("B"))
            v = self.emit_bin("and", 1, v, b1("C"))
            return [(list(conns["Y"]), self.emit_not(1, v), 1)]
        if ctype.startswith(("sg13g2_nand2_", "sg13g2_nand3_", "sg13g2_nand4_")):
            pins = [p for p in ("A", "B", "C", "D") if p in conns]
            acc = b1(pins[0])
            for p in pins[1:]:
                acc = self.emit_bin("and", 1, acc, b1(p))
            return [(list(conns["Y"]), self.emit_not(1, acc), 1)]
        if ctype.startswith(("sg13g2_or2_", "sg13g2_or3_", "sg13g2_or4_")):
            pins = [p for p in ("A", "B", "C", "D") if p in conns]
            acc = b1(pins[0])
            for p in pins[1:]:
                acc = self.emit_bin("or", 1, acc, b1(p))
            return [(list(conns["X"]), acc, 1)]
        if ctype.startswith("sg13g2_nor2b_"):
            v = self.emit_bin("or", 1, b1("A"), self.emit_not(1, b1("B_N")))
            return [(list(conns["Y"]), self.emit_not(1, v), 1)]
        if ctype.startswith(("sg13g2_nor2_", "sg13g2_nor3_", "sg13g2_nor4_")):
            pins = [p for p in ("A", "B", "C", "D") if p in conns]
            acc = b1(pins[0])
            for p in pins[1:]:
                acc = self.emit_bin("or", 1, acc, b1(p))
            return [(list(conns["Y"]), self.emit_not(1, acc), 1)]
        if ctype.startswith("sg13g2_xor2_"):
            return [(list(conns["X"]), self.emit_bin("xor", 1, b1("A"), b1("B")), 1)]
        if ctype.startswith("sg13g2_xnor2_"):
            v = self.emit_bin("xor", 1, b1("A"), b1("B"))
            return [(list(conns["Y"]), self.emit_not(1, v), 1)]
        if ctype.startswith("sg13g2_mux2_"):
            return [(list(conns["X"]), self.emit_ite(1, b1("S"), b1("A1"), b1("A0")), 1)]
        if ctype.startswith("sg13g2_mux4_"):
            lo = self.emit_ite(1, b1("S0"), b1("A1"), b1("A0"))
            hi = self.emit_ite(1, b1("S0"), b1("A3"), b1("A2"))
            return [(list(conns["X"]), self.emit_ite(1, b1("S1"), hi, lo), 1)]
        if ctype.startswith(("sg13g2_a21o_", "sg13g2_a21oi_")):
            v = self.emit_bin("or", 1, self.emit_bin("and", 1, b1("A1"), b1("A2")), b1("B1"))
            if "oi_" in ctype:
                return [(list(conns["Y"]), self.emit_not(1, v), 1)]
            return [(list(conns["X"]), v, 1)]
        if ctype.startswith(("sg13g2_a22o_", "sg13g2_a22oi_")):
            a = self.emit_bin("and", 1, b1("A1"), b1("A2"))
            b = self.emit_bin("and", 1, b1("B1"), b1("B2"))
            v = self.emit_bin("or", 1, a, b)
            if "oi_" in ctype:
                return [(list(conns["Y"]), self.emit_not(1, v), 1)]
            return [(list(conns["X"]), v, 1)]
        if ctype.startswith(("sg13g2_a211o_", "sg13g2_a211oi_")):
            v = self.emit_bin("and", 1, b1("A1"), b1("A2"))
            v = self.emit_bin("or", 1, self.emit_bin("or", 1, v, b1("B1")), b1("C1"))
            if "oi_" in ctype:
                return [(list(conns["Y"]), self.emit_not(1, v), 1)]
            return [(list(conns["X"]), v, 1)]
        if ctype.startswith(("sg13g2_a221o_", "sg13g2_a221oi_")):
            a = self.emit_bin("and", 1, b1("A1"), b1("A2"))
            b = self.emit_bin("and", 1, b1("B1"), b1("B2"))
            v = self.emit_bin("or", 1, self.emit_bin("or", 1, a, b), b1("C1"))
            if "oi_" in ctype:
                return [(list(conns["Y"]), self.emit_not(1, v), 1)]
            return [(list(conns["X"]), v, 1)]
        if ctype.startswith(("sg13g2_o21a_", "sg13g2_o21ai_")):
            v = self.emit_bin("and", 1, self.emit_bin("or", 1, b1("A1"), b1("A2")), b1("B1"))
            if "ai_" in ctype:
                return [(list(conns["Y"]), self.emit_not(1, v), 1)]
            return [(list(conns["X"]), v, 1)]
        if ctype.startswith("sg13g2_o22ai_"):
            a = self.emit_bin("or", 1, b1("A1"), b1("A2"))
            b = self.emit_bin("or", 1, b1("B1"), b1("B2"))
            v = self.emit_bin("and", 1, a, b)
            return [(list(conns["Y"]), self.emit_not(1, v), 1)]

        raise SimIRLoweringError(
            f"Unsupported sg13g2 cell '{ctype}' (instance '{cname}')"
        )


# =============================================================================
def _escape_yosys_tcl_arg(arg: str) -> str:
    """Safely quote a single argument for Yosys TCL (`-c`) invocation."""
    if any(ch in arg for ch in ("\x00", "\n", "\r")):
        raise ValueError(f"Illegal control character in Yosys argument: {arg!r}")
    escaped = (
        arg.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("$", "\\$")
        .replace("[", "\\[")
        .replace("]", "\\]")
    )
    return f'"{escaped}"'


def run_yosys_to_json(
    verilog_files: list[str | Path],
    top_module: str,
    out_json_path: str | Path,
    *,
    yosys_bin: str = "/usr/bin/yosys",
    flatten: bool = True,
) -> Path:
    """Synthesize `.v`/`.sv` files through Yosys into RTLIL-JSON."""
    out_p = Path(out_json_path)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    tcl_lines = [
        f"yosys read_verilog -sv {_escape_yosys_tcl_arg(str(Path(vf).resolve()))}"
        for vf in verilog_files
    ]
    tcl_lines.extend(
        [
            f"yosys hierarchy -check -top {_escape_yosys_tcl_arg(top_module)}",
            "yosys proc",
        ]
    )
    if flatten:
        tcl_lines.append("yosys flatten")
    tcl_lines.extend(
        [
            "yosys opt_expr",
            "yosys opt_clean",
            "yosys memory_map",
            "yosys opt",
            f"yosys write_json {_escape_yosys_tcl_arg(str(out_p.resolve()))}",
        ]
    )
    with tempfile.TemporaryDirectory(prefix="qz_yosys_tcl_") as td:
        tcl_path = Path(td) / "synth.tcl"
        tcl_path.write_text("\n".join(tcl_lines) + "\n", encoding="utf-8")
        res = subprocess.run(
            [yosys_bin, "-q", "-c", str(tcl_path)],
            capture_output=True,
            text=True,
            check=False,
        )
    if res.returncode != 0:
        raise RuntimeError(
            f"Yosys synthesis failed (rc={res.returncode}):\n{res.stderr}\n{res.stdout}"
        )
    return out_p


def load_simir_from_yosys_json(
    json_path: str | Path,
    top_module: str | None = None,
    *,
    strict_acyclic: bool = False,
) -> SimModuleIR:
    data = json.loads(Path(json_path).read_text(encoding="utf-8"))
    modules: dict[str, Any] = data.get("modules", {})
    if not modules:
        raise SimIRLoweringError(f"No modules found in {json_path}")

    chosen_top = top_module
    if chosen_top is None:
        for mname, mdata in modules.items():
            attrs = mdata.get("attributes", {})
            if parse_yosys_param(attrs.get("top"), 0) != 0:
                chosen_top = mname
                break
        if chosen_top is None:
            chosen_top = next(iter(modules))

    if chosen_top not in modules:
        raise SimIRLoweringError(
            f"Top module '{chosen_top}' not found in {list(modules.keys())}"
        )

    builder = YosysJsonBuilder(
        chosen_top, modules[chosen_top], strict_acyclic=strict_acyclic
    )
    return builder.build()


# 7. Command-Line Interface
# =============================================================================


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="QuartzSim Yosys RTLIL-JSON -> SimIR / C++23 / Lean 4 Frontend"
    )
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("--json", type=str, help="Input Yosys write_json file")
    src.add_argument(
        "--verilog",
        nargs="+",
        type=str,
        help="Input Verilog/SystemVerilog source files (synthesized via Yosys)",
    )
    p.add_argument("--top", type=str, default=None, help="Top module name")
    p.add_argument(
        "--yosys-bin", type=str, default="/usr/bin/yosys", help="Path to yosys binary"
    )
    p.add_argument(
        "--no-flatten",
        action="store_true",
        help="Skip Yosys flatten pass before write_json",
    )
    p.add_argument(
        "--out-dir",
        type=str,
        default=".",
        help="Output directory for generated C++ / IR artifacts",
    )
    p.add_argument(
        "--policy",
        choices=("bitInt23", "bits4X"),
        default="bitInt23",
        help="C++ value representation policy (2-state _BitInt(N) or 4-state Bits4<N>)",
    )
    p.add_argument(
        "--cdc-fuzz",
        action="store_true",
        help="Enable CDC synchronizer fault injection on (* cdc_sync *) registers",
    )
    p.add_argument(
        "--split-tu-threshold",
        type=int,
        default=4000,
        help="WordOp count threshold for multi-TU split compilation",
    )
    p.add_argument(
        "--strict-acyclic",
        action="store_true",
        help="Fail immediately on combinational feedback loops instead of delta fallback",
    )
    p.add_argument(
        "--max-delta-iters",
        type=int,
        default=32,
        help="Maximum delta-cycle iterations when combinational loops are present",
    )
    p.add_argument(
        "--compile-so",
        type=str,
        default=None,
        help="Compile generated C++23 directly to the specified shared library (.so)",
    )
    p.add_argument(
        "--runtime-dir",
        type=str,
        default=None,
        help="Path to QuartzSim runtime headers (qz_sim_abi.h, qz_sim_rt.hpp)",
    )
    p.add_argument(
        "--sanitize",
        action="store_true",
        help="Compile C++ with -fsanitize=undefined,address",
    )
    p.add_argument(
        "--emit-lean",
        type=str,
        default=None,
        help="Write Lean 4 SimModule definition to path",
    )
    p.add_argument(
        "--emit-simir-json",
        type=str,
        default=None,
        help="Write lowered SimIR JSON dump to path",
    )
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    out_dir = Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    if args.verilog:
        if not args.top:
            raise SystemExit("--top <module> is required when using --verilog")
        with tempfile.TemporaryDirectory() as tmpd:
            jpath = Path(tmpd) / f"{args.top}.json"
            run_yosys_to_json(
                args.verilog,
                args.top,
                jpath,
                yosys_bin=args.yosys_bin,
                flatten=not args.no_flatten,
            )
            sim_mod = load_simir_from_yosys_json(
                jpath, args.top, strict_acyclic=args.strict_acyclic
            )
    else:
        sim_mod = load_simir_from_yosys_json(
            args.json, args.top, strict_acyclic=args.strict_acyclic
        )

    if args.emit_lean:
        Path(args.emit_lean).write_text(sim_mod.to_lean(), encoding="utf-8")
    if args.emit_simir_json:
        Path(args.emit_simir_json).write_text(
            json.dumps(sim_mod.to_json_dict(), indent=2), encoding="utf-8"
        )

    opts = CppEmitOptions(
        policy=args.policy,
        enable_cdc_fuzz=args.cdc_fuzz,
        split_tu_threshold=args.split_tu_threshold,
        max_delta_iters=args.max_delta_iters,
    )
    emitter = CppSimEmitter(sim_mod, opts)
    bundle = emitter.emit_bundle()
    compile_cpp_bundle(
        bundle,
        out_dir,
        so_path=args.compile_so,
        runtime_dir=args.runtime_dir,
        sanitize=args.sanitize,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
