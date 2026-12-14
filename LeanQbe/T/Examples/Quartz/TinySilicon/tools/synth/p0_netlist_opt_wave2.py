#!/usr/bin/env python3
"""
Unified PDK-Parameterized Zero-Gap-CEC-Preserving Netlist Optimizer (`p0_netlist_opt_wave2.py`).
Supports BOTH `ihp-sg13cmos5l` (TTIHP27a 4-metal) AND `ihp-sg13g2` (5-metal):
  1. P0-A2: Flattens ALL 2-level cascaded `*_lgcp_1` ICGs behind `u_icg_main` directly onto root
     `clk` with `GATE = icg_clk_en & sub_en` (configurable `and2_1` or `and2_2`), and splits
     `u_icg_main` across `split_main_icg` parallel 1-level `*_lgcp_1` banks with fence-aware
     spatial clustering + `_fmt_net()` on EVERY net reference (0 escaped-id syntax bugs).
  2. P0-B: Balanced 3-level `rst_n` tree (`buf_8 -> buf_4 -> buf_2`, fanout <= 8) with
     fence-aware serpentine clustering and >=95% DEF coordinate-match assertion.
  3. P0-C: Shields `u_sram/A_DOUT[31:0]` (`32 x buf_2`) and splits `u_sram/A_BM[31:0]`
     (`8 x buf_4`), guarding against both literals and tie-cell outputs.
  4. Optional `--dfrbp-fuse`: Bit-exact post-ABC fusion of `dfrbpq_1` + `inv_1` (when an FF's `Q`
     drives an `inv_1` cell) into `dfrbp_1` using native `Q` & `Q_N` pins (cuts 1 inverter delay
     and saves 1.81 um2 per fused FF).
"""
import argparse
import math
import re
from pathlib import Path


def _fmt_net(name: str) -> str:
    return (name + " ") if name.startswith("\\") else name


def _split_verilog_concat(expr: str):
    s = expr.strip()
    if s.startswith("{") and s.endswith("}"):
        s = s[1:-1]
    return [tok.strip() for tok in s.split(",") if tok.strip()]


def _norm_inst(name: str) -> str:
    s = name.strip()
    if s.startswith("\\"):
        s = s[1:]
    return s.replace("\\[", "[").replace("\\]", "]").replace("\\/", "/")


def fuse_dfrbp_inv(txt: str, pfx: str):
    """Bit-exact fusion: if `dfrbpq_1` output Q drives one or more `inv_1` cells, upgrade the flop
    to `dfrbp_1` and connect the first `inv_1`'s output directly to `.Q_N(...)` (deleting that `inv_1`).
    100% bit- & reset-exact: RESET_B=0 => Q=0, Q_N=1 == ~0.
    """
    inv_pat = re.compile(rf"\s*{pfx}_inv_1\s+(\S+)\s*\((.*?)\);", re.S)
    inv_by_in = {}
    for m in inv_pat.finditer(txt):
        body = m.group(2)
        ma = re.search(r"\.A\(\s*([^)]+)\s*\)", body)
        my = re.search(r"\.Y\(\s*([^)]+)\s*\)", body)
        if ma and my:
            a_net = ma.group(1).strip()
            y_net = my.group(1).strip()
            if a_net not in inv_by_in:
                inv_by_in[a_net] = (m.start(), m.end(), m.group(1), y_net)

    ff_pat = re.compile(rf"({pfx}_dfrbpq_1)(\s+\S+\s*\()(.*?)(\);)", re.S)
    to_delete_invs = set()
    fused_count = 0

    def repl_ff(m):
        nonlocal fused_count
        body = m.group(3)
        mq = re.search(r"\.Q\(\s*([^)]+)\s*\)", body)
        if not mq:
            return m.group(0)
        q_net = mq.group(1).strip()
        if q_net not in inv_by_in:
            return m.group(0)
        _inv_s, _inv_e, inv_name, y_net = inv_by_in[q_net]
        if inv_name in to_delete_invs:
            return m.group(0)
        to_delete_invs.add(inv_name)
        fused_count += 1
        new_body = body[:mq.end()] + f",\n    .Q_N({_fmt_net(y_net)})" + body[mq.end():]
        return f"{pfx}_dfrbp_1{m.group(2)}{new_body}{m.group(4)}"

    txt2 = ff_pat.sub(repl_ff, txt)
    if to_delete_invs:
        def del_inv(m):
            if m.group(1) in to_delete_invs:
                return ""
            return m.group(0)
        txt2 = inv_pat.sub(del_inv, txt2)
    return txt2, fused_count


def optimize_netlist(
    in_path: Path,
    out_path: Path,
    pdk: str = "sg13cmos5l",
    split_main_icg: int = 4,
    and_cell: str = "and2_2",
    spatial_def: Path = None,
    fence_x: float = 432.48,
    dfrbp_fuse: bool = False,
):
    pfx = pdk  # "sg13cmos5l" or "sg13g2"
    txt = in_path.read_text()

    n_dfrbp_fused = 0
    if dfrbp_fuse:
        txt, n_dfrbp_fused = fuse_dfrbp_inv(txt, pfx)

    ff_coords = {}
    if spatial_def and spatial_def.exists():
        in_comp = False
        for line in spatial_def.read_text().splitlines():
            s = line.strip()
            if s.startswith("COMPONENTS "):
                in_comp = True
                continue
            if s.startswith("END COMPONENTS"):
                break
            if in_comp and ("PLACED" in s or "FIXED" in s):
                mc = re.match(r"-\s+(\S+)\s+\S+.*?\(\s*(-?\d+)\s+(-?\d+)\s*\)", s)
                if mc:
                    xy = (int(mc.group(2)) / 1000.0, int(mc.group(3)) / 1000.0)
                    ff_coords[mc.group(1)] = xy
                    ff_coords[_norm_inst(mc.group(1))] = xy

    # Collect tie-cell output nets so P0-C A_BM guard never buffers a constant tie net
    tie_nets = set()
    for tm in re.finditer(rf"{pfx}_tie(?:hi|lo)\s+\S+\s*\((.*?)\);", txt, re.S):
        mp = re.search(r"\.L_(?:HI|LO)\(\s*([^)]+)\s*\)", tm.group(1))
        if mp:
            tie_nets.add(mp.group(1).strip())

    # 1. Verify u_icg_main
    m_main = re.search(rf"{pfx}_lgcp_1\s+u_icg_main\s*\((.*?)\);", txt, re.S)
    if not m_main:
        raise RuntimeError(f"Could not find {pfx}_lgcp_1 u_icg_main")
    main_gate = re.search(r"\.GATE\(([^)]+)\)", m_main.group(1)).group(1).strip()
    main_gclk = re.search(r"\.GCLK\(([^)]+)\)", m_main.group(1)).group(1).strip()
    main_clk = re.search(r"\.CLK\(([^)]+)\)", m_main.group(1)).group(1).strip()

    # 2. P0-A: Flatten every downstream lgcp_1 whose .CLK is main_gclk directly onto main_clk
    child_idx = 0
    extra_wires = []
    extra_cells = []

    def repl_child_icg(m):
        nonlocal child_idx
        inst_name = m.group(1)
        body = m.group(2)
        if inst_name == "u_icg_main":
            return m.group(0)
        clk_m = re.search(r"\.CLK\(([^)]+)\)", body)
        gate_m = re.search(r"\.GATE\(([^)]+)\)", body)
        gclk_m = re.search(r"\.GCLK\(([^)]+)\)", body)
        if not (clk_m and gate_m and gclk_m):
            return m.group(0)
        if clk_m.group(1).strip() != main_gclk:
            return m.group(0)
        sub_en = gate_m.group(1).strip()
        out_gclk = gclk_m.group(1).strip()
        k = child_idx
        child_idx += 1
        gate_w = f"_p0a_gate_{k}_"
        buf_g = k // 7
        extra_wires.append(f"  wire {gate_w};")
        extra_cells.append(
            f"  {pfx}_{and_cell} _p0a_and_{k}_ (\n"
            f"    .A(_p0a_en_b_{buf_g}_),\n"
            f"    .B({_fmt_net(sub_en)}),\n"
            f"    .X({gate_w})\n"
            f"  );"
        )
        return (
            f"{pfx}_lgcp_1 {inst_name} (\n"
            f"    .CLK({_fmt_net(main_clk)}),\n"
            f"    .GATE({gate_w}),\n"
            f"    .GCLK({_fmt_net(out_gclk)})\n"
            f"  );"
        )

    txt = re.sub(rf"{pfx}_lgcp_1\s+(\S+)\s*\((.*?)\);", repl_child_icg, txt, flags=re.S)

    # 2b. P0-A2: Split remaining main_gclk sinks across split_main_icg banks
    gclk_pat = re.compile(rf"(\.CLK\(\s*){re.escape(main_gclk)}(\s*\))")
    all_gclk_sinks = list(gclk_pat.finditer(txt))
    n_main_sinks = len(all_gclk_sinks)
    max_bank_sinks = n_main_sinks
    if split_main_icg > 1 and n_main_sinks > 0:
        assert split_main_icg <= 8, f"split_main_icg={split_main_icg} > 8 exceeds clone buffer fanout!"
        chunk = math.ceil(n_main_sinks / split_main_icg)
        for b in range(1, split_main_icg):
            bank_net = f"_p0a_gclk_b{b}_"
            extra_wires.append(f"  wire {bank_net};")
            en_src = "_p0a_en_main_clones_" if child_idx > 0 else _fmt_net(main_gate)
            extra_cells.append(
                f"  {pfx}_lgcp_1 _p0a_icg_main_b{b}_ (\n"
                f"    .CLK({_fmt_net(main_clk)}),\n"
                f"    .GATE({en_src}),\n"
                f"    .GCLK({bank_net})\n"
                f"  );"
            )
        if ff_coords:
            inst_spans_g = [
                (mi.start(), mi.end(), mi.group(1))
                for mi in re.finditer(rf"{pfx}_\w+\s+(\S+)\s*\((.*?)\);", txt, re.S)
            ]
            left_sinks, right_sinks = [], []
            idx_g = 0
            matched_g = 0
            for k_g, m in enumerate(all_gclk_sinks):
                pos = m.start()
                while idx_g + 1 < len(inst_spans_g) and inst_spans_g[idx_g][1] < pos:
                    idx_g += 1
                iname = (
                    inst_spans_g[idx_g][2]
                    if (idx_g < len(inst_spans_g) and inst_spans_g[idx_g][0] <= pos <= inst_spans_g[idx_g][1])
                    else ""
                )
                xy = ff_coords.get(iname) or ff_coords.get(_norm_inst(iname))
                if xy is not None:
                    matched_g += 1
                    x, y = xy
                else:
                    x, y = (0.0, 0.0)
                if x < fence_x:
                    left_sinks.append(((y, x), k_g))
                else:
                    right_sinks.append(((y, x), k_g))
            assert matched_g >= 0.95 * n_main_sinks, f"Spatial coord match failed: {matched_g}/{n_main_sinks}"
            left_sinks.sort()
            right_sinks.sort()
            if not left_sinks:
                n_left_b, n_right_b = 0, split_main_icg
            elif not right_sinks:
                n_left_b, n_right_b = split_main_icg, 0
            else:
                n_left_b = max(1, min(split_main_icg - 1, round(split_main_icg * len(left_sinks) / n_main_sinks)))
                n_right_b = split_main_icg - n_left_b
            bank_for_match = {}
            bank_counts = {}
            if n_left_b > 0:
                l_chunk = math.ceil(len(left_sinks) / n_left_b)
                for rank, (_, k_g) in enumerate(left_sinks):
                    bk = min(n_left_b - 1, rank // l_chunk)
                    bank_for_match[k_g] = bk
                    bank_counts[bk] = bank_counts.get(bk, 0) + 1
            if n_right_b > 0:
                r_chunk = math.ceil(len(right_sinks) / n_right_b)
                for rank, (_, k_g) in enumerate(right_sinks):
                    bk = n_left_b + min(n_right_b - 1, rank // r_chunk)
                    bank_for_match[k_g] = bk
                    bank_counts[bk] = bank_counts.get(bk, 0) + 1
            max_bank_sinks = max(bank_counts.values()) if bank_counts else 0
            sink_k = 0

            def repl_main_gclk_spatial(m):
                nonlocal sink_k
                bank = bank_for_match[sink_k]
                sink_k += 1
                if bank == 0:
                    return m.group(0)
                return f"{m.group(1)}_p0a_gclk_b{bank}_{m.group(2)}"

            txt = gclk_pat.sub(repl_main_gclk_spatial, txt)
            assert sink_k == n_main_sinks
        else:
            sink_k = 0
            max_bank_sinks = chunk

            def repl_main_gclk(m):
                nonlocal sink_k
                bank = sink_k // chunk
                sink_k += 1
                if bank == 0:
                    return m.group(0)
                return f"{m.group(1)}_p0a_gclk_b{bank}_{m.group(2)}"

            txt = gclk_pat.sub(repl_main_gclk, txt)
            assert sink_k == n_main_sinks

    # Build enable buffer tree for child ICGs & main clones
    n_en_bufs = math.ceil(child_idx / 7) if child_idx > 0 else 0
    if split_main_icg > 1 and n_en_bufs > 0:
        extra_wires.append("  wire _p0a_en_main_clones_;")
    total_en_roots = n_en_bufs + (1 if (split_main_icg > 1 and n_en_bufs > 0) else 0)
    if n_en_bufs > 0:
        if total_en_roots <= 7:
            for b in range(n_en_bufs):
                extra_wires.append(f"  wire _p0a_en_b_{b}_;")
                extra_cells.append(
                    f"  {pfx}_buf_4 _p0a_en_buf_{b}_ (\n"
                    f"    .A({_fmt_net(main_gate)}),\n"
                    f"    .X(_p0a_en_b_{b}_)\n"
                    f"  );"
                )
            if split_main_icg > 1:
                extra_cells.append(
                    f"  {pfx}_buf_4 _p0a_en_buf_clones_ (\n"
                    f"    .A({_fmt_net(main_gate)}),\n"
                    f"    .X(_p0a_en_main_clones_)\n"
                    f"  );"
                )
        else:
            n_mid = math.ceil(total_en_roots / 7)
            for m_i in range(n_mid):
                extra_wires.append(f"  wire _p0a_en_m_{m_i}_;")
                extra_cells.append(
                    f"  {pfx}_buf_4 _p0a_en_mbuf_{m_i}_ (\n"
                    f"    .A({_fmt_net(main_gate)}),\n"
                    f"    .X(_p0a_en_m_{m_i}_)\n"
                    f"  );"
                )
            for b in range(n_en_bufs):
                extra_wires.append(f"  wire _p0a_en_b_{b}_;")
                extra_cells.append(
                    f"  {pfx}_buf_4 _p0a_en_buf_{b}_ (\n"
                    f"    .A(_p0a_en_m_{b // 7}_),\n"
                    f"    .X(_p0a_en_b_{b}_)\n"
                    f"  );"
                )
            if split_main_icg > 1:
                extra_cells.append(
                    f"  {pfx}_buf_4 _p0a_en_buf_clones_ (\n"
                    f"    .A(_p0a_en_m_{n_en_bufs // 7}_),\n"
                    f"    .X(_p0a_en_main_clones_)\n"
                    f"  );"
                )

    # 3. P0-C: Shield u_sram/A_DOUT[31:0] (32 x buf_2) & split u_sram/A_BM[31:0] (8 x buf_4)
    n_dout_bufs = 0
    n_bm_bufs = 0
    m_sram = re.search(r"(RM_IHPSG13_1P_256x32_c2_bm_bist\s+u_sram\s*\()(.*?)(\);)", txt, re.S)
    if m_sram:
        sram_body = m_sram.group(2)
        m_dout = re.search(r"\.A_DOUT\(\s*([^)]+)\s*\)", sram_body)
        if m_dout:
            dout_bits = _split_verilog_concat(m_dout.group(1).strip())
            if len(dout_bits) == 32:
                extra_wires.append("  wire [31:0] _p0c_sram_dout_raw_;")
                for idx_msb, net_name in enumerate(dout_bits):
                    bit_i = 31 - idx_msb
                    extra_cells.append(
                        f"  {pfx}_buf_2 _p0c_sram_dout_buf_{bit_i}_ (\n"
                        f"    .A(_p0c_sram_dout_raw_[{bit_i}]),\n"
                        f"    .X({_fmt_net(net_name)})\n"
                        f"  );"
                    )
                sram_body = sram_body[:m_dout.start()] + ".A_DOUT(_p0c_sram_dout_raw_)" + sram_body[m_dout.end():]
                n_dout_bufs = 32
        m_bm = re.search(r"\.A_BM\(\s*([^)]+)\s*\)", sram_body)
        if m_bm:
            bm_bits = _split_verilog_concat(m_bm.group(1).strip())
            if len(bm_bits) == 32:
                new_bm_bits = []
                for nib in range(8):
                    grp = bm_bits[nib * 4:(nib + 1) * 4]
                    if (
                        len(set(grp)) == 1
                        and grp[0] not in ("1'b0", "1'b1", "1'h0", "1'h1")
                        and grp[0] not in tie_nets
                    ):
                        bn = f"_p0c_sram_bm_n{nib}_"
                        extra_wires.append(f"  wire {bn};")
                        extra_cells.append(
                            f"  {pfx}_buf_4 _p0c_sram_bm_buf_{nib}_ (\n"
                            f"    .A({_fmt_net(grp[0])}),\n"
                            f"    .X({bn})\n"
                            f"  );"
                        )
                        new_bm_bits.extend([bn] * 4)
                        n_bm_bufs += 1
                    else:
                        new_bm_bits.extend([_fmt_net(x) for x in grp])
                if n_bm_bufs > 0:
                    sram_body = (
                        sram_body[:m_bm.start()]
                        + ".A_BM({ " + ", ".join(new_bm_bits) + " })"
                        + sram_body[m_bm.end():]
                    )
        txt = txt[:m_sram.start()] + m_sram.group(1) + sram_body + m_sram.group(3) + txt[m_sram.end():]

    # 4. P0-B: Balanced 3-level rst_n tree (buf_8 -> buf_4 -> buf_2)
    hdr_end = txt.find(");") + 2
    hdr = txt[:hdr_end]
    body = txt[hdr_end:]

    all_rst = list(re.finditer(r"(\.([A-Za-z0-9_]+)\(\s*)rst_n(\s*\))", body))
    n_comb = sum(1 for m in all_rst if m.group(2) != "RESET_B")
    n_rst = sum(1 for m in all_rst if m.group(2) == "RESET_B")

    n_comb_bufs = math.ceil(n_comb / 8) if n_comb > 0 else 0
    if n_comb_bufs <= 4:
        n_comb_roots = n_comb_bufs
        for i in range(n_comb_bufs):
            extra_wires.append(f"  wire _p0b_rst_comb_{i}_;")
            extra_cells.append(
                f"  {pfx}_buf_4 _p0b_rst_cbuf_{i}_ (\n"
                f"    .A(rst_n),\n"
                f"    .X(_p0b_rst_comb_{i}_)\n"
                f"  );"
            )
    else:
        n_comb_roots = math.ceil(n_comb_bufs / 8)
        for i in range(n_comb_roots):
            extra_wires.append(f"  wire _p0b_rst_cr_{i}_;")
            extra_cells.append(
                f"  {pfx}_buf_8 _p0b_rst_crbuf_{i}_ (\n"
                f"    .A(rst_n),\n"
                f"    .X(_p0b_rst_cr_{i}_)\n"
                f"  );"
            )
        for i in range(n_comb_bufs):
            extra_wires.append(f"  wire _p0b_rst_comb_{i}_;")
            extra_cells.append(
                f"  {pfx}_buf_4 _p0b_rst_cbuf_{i}_ (\n"
                f"    .A(_p0b_rst_cr_{i // 8}_),\n"
                f"    .X(_p0b_rst_comb_{i}_)\n"
                f"  );"
            )

    n_l2 = math.ceil(n_rst / 8)
    n_l1 = math.ceil(n_l2 / 8)
    n_l0 = math.ceil(n_l1 / 8)
    assert n_l0 + n_comb_roots <= 8, f"Unexpectedly huge reset tree: {n_rst} + {n_comb}"

    for i in range(n_l0):
        extra_wires.append(f"  wire _p0b_rst_l0_{i}_;")
        extra_cells.append(
            f"  {pfx}_buf_8 _p0b_rst_b0_{i}_ (\n"
            f"    .A(rst_n),\n"
            f"    .X(_p0b_rst_l0_{i}_)\n"
            f"  );"
        )
    for i in range(n_l1):
        extra_wires.append(f"  wire _p0b_rst_l1_{i}_;")
        extra_cells.append(
            f"  {pfx}_buf_4 _p0b_rst_b1_{i}_ (\n"
            f"    .A(_p0b_rst_l0_{i // 8}_),\n"
            f"    .X(_p0b_rst_l1_{i}_)\n"
            f"  );"
        )
    for i in range(n_l2):
        extra_wires.append(f"  wire _p0b_rst_l2_{i}_;")
        extra_cells.append(
            f"  {pfx}_buf_2 _p0b_rst_b2_{i}_ (\n"
            f"    .A(_p0b_rst_l1_{i // 8}_),\n"
            f"    .X(_p0b_rst_l2_{i}_)\n"
            f"  );"
        )

    if ff_coords and n_rst > 0:
        inst_spans = [
            (mi.start(), mi.end(), mi.group(1))
            for mi in re.finditer(rf"{pfx}_\w+\s+(\S+)\s*\((.*?)\);", body, re.S)
        ]
        rst_entries = []
        idx_i = 0
        matched_r = 0
        for k_m, m in enumerate(all_rst):
            if m.group(2) != "RESET_B":
                continue
            pos = m.start()
            while idx_i + 1 < len(inst_spans) and inst_spans[idx_i][1] < pos:
                idx_i += 1
            iname = (
                inst_spans[idx_i][2]
                if (idx_i < len(inst_spans) and inst_spans[idx_i][0] <= pos <= inst_spans[idx_i][1])
                else ""
            )
            xy = ff_coords.get(iname) or ff_coords.get(_norm_inst(iname))
            if xy is not None:
                matched_r += 1
                x, y = xy
            else:
                x, y = (0.0, 0.0)
            side = 0 if x < fence_x else 1
            band = int(y // 40.0)
            key = (side, band, x if (band % 2 == 0) else -x)
            rst_entries.append((key, k_m))
        assert matched_r >= 0.95 * n_rst, f"Spatial coord match failed for rst_n: {matched_r}/{n_rst}"
        rst_entries.sort()
        rst_leaf_for_match = {k_m: f"_p0b_rst_l2_{rank // 8}_" for rank, (_, k_m) in enumerate(rst_entries)}
        comb_i = 0
        match_i = 0

        def repl_rst_sink_spatial(m):
            nonlocal comb_i, match_i
            k_m = match_i
            match_i += 1
            if m.group(2) != "RESET_B":
                leaf = f"_p0b_rst_comb_{comb_i // 8}_"
                comb_i += 1
            else:
                leaf = rst_leaf_for_match[k_m]
            return f"{m.group(1)}{leaf}{m.group(3)}"

        body = re.sub(r"(\.([A-Za-z0-9_]+)\(\s*)rst_n(\s*\))", repl_rst_sink_spatial, body)
        assert comb_i == n_comb and len(rst_leaf_for_match) == n_rst
    else:
        sink_i = 0
        comb_i = 0

        def repl_rst_sink(m):
            nonlocal sink_i, comb_i
            if m.group(2) != "RESET_B":
                leaf = f"_p0b_rst_comb_{comb_i // 8}_"
                comb_i += 1
            else:
                leaf = f"_p0b_rst_l2_{sink_i // 8}_"
                sink_i += 1
            return f"{m.group(1)}{leaf}{m.group(3)}"

        body = re.sub(r"(\.([A-Za-z0-9_]+)\(\s*)rst_n(\s*\))", repl_rst_sink, body)
        assert sink_i == n_rst and comb_i == n_comb

    end_idx = body.rfind("endmodule")
    assert end_idx != -1
    new_txt = (
        hdr + "\n"
        + "\n".join(extra_wires) + "\n"
        + body[:end_idx]
        + "\n".join(extra_cells) + "\n"
        + body[end_idx:]
    )
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(new_txt)

    # Strict post-opt verification: ZERO cascaded ICGs!
    icgs = re.findall(rf"{pfx}_lgcp_1\s+(\S+)\s*\((.*?)\);", new_txt, re.S)
    clks = {}
    for _, b in icgs:
        c = re.search(r"\.CLK\(([^)]+)\)", b).group(1).strip()
        clks[c] = clks.get(c, 0) + 1
    assert set(clks.keys()) == {main_clk}, f"Cascaded ICG detected! clks={clks}"
    rst_root_loads = len(re.findall(r"\.[A-Za-z0-9_]+\(\s*rst_n\s*\)", new_txt))
    return {
        "child_icgs_flattened": child_idx,
        "split_main_icg": split_main_icg,
        "main_icg_sinks_total": n_main_sinks,
        "main_icg_sinks_per_bank": max_bank_sinks,
        "total_1lvl_icgs": len(icgs),
        "cascaded_icgs": sum(v for k, v in clks.items() if k != main_clk),
        "and_cell": f"{pfx}_{and_cell}",
        "rst_ffs": n_rst,
        "rst_comb": n_comb,
        "rst_root_fanout": rst_root_loads,
        "dout_bufs": n_dout_bufs,
        "bm_bufs": n_bm_bufs,
        "dfrbp_fused": n_dfrbp_fused,
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--in", dest="inp", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--pdk", default="sg13cmos5l", choices=["sg13cmos5l", "sg13g2"])
    ap.add_argument("--split-main-icg", type=int, default=4)
    ap.add_argument("--and-cell", default="and2_2", choices=["and2_1", "and2_2"])
    ap.add_argument("--spatial-def", default=None)
    ap.add_argument("--fence-x", type=float, default=432.48)
    ap.add_argument("--dfrbp-fuse", action="store_true")
    args = ap.parse_args()
    info = optimize_netlist(
        Path(args.inp), Path(args.out), pdk=args.pdk,
        split_main_icg=args.split_main_icg, and_cell=args.and_cell,
        spatial_def=Path(args.spatial_def) if args.spatial_def else None,
        fence_x=args.fence_x, dfrbp_fuse=args.dfrbp_fuse,
    )
    print(f"[P0-OPT-W2:{args.pdk}] {info}", flush=True)
