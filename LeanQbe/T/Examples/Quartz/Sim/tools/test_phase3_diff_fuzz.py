#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Three-Way Differential CI Fuzz Gate for QuartzSim Phases 3 & 4.

Audits bit-exact equivalence across three compiled C++23 backends:
  1. `QuartzSim (BitInt23)` — Clang 21 C++23 native `unsigned _BitInt(W)` fast path
  2. `QuartzSim (QBitsLimb / -DQZ_FORCE_QBITS)` — Pure C++ `QBits<W>` `uint64_t`-limb
     implementation matching `Quartz.Sim.LimbSpec` limb algebra (note: does not
     execute a `LeanQbe`-compiled native binary; those are certified directly in
     `SimCertX64`/`SimCertArm64`/`SimDualArchTest`)
  3. `QuartzSim (Bits4X)` — Compiled IEEE 1364 4-state model on 2-state inputs

Covers:
  - 20 random multi-width topological `SimModuleIR` DAGs exercising all 20 `WordOp`s
    (including odd widths `1b/5b/7b/13b/31b/63b/64b/65b/127b/128b/193b`, shift saturation
    `s >= w`, signed `ashr`/`slt`/`sext`, `rep`, `extract`, `concat`, `ite`, non-zero
    async resets, and multi-clock coincident NBA masks)
  - `tt_um_sigelink_canary_mock.v` (multi-clock SerDes + SPI + `safe_kill` + `ber_latch`)
  - `prbs31_128b.v` (`128b` ITU-T O.150 PRBS-31)
"""

from __future__ import annotations

import atexit
from pathlib import Path
import random
import shutil
import sys
import tempfile

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from quartz_ctypes import QuartzSimModel  # noqa: E402
from simir_cpp_emit import (  # noqa: E402
    AsyncResetIR,
    ClockDomainIR,
    CppEmitOptions,
    CppSimEmitter,
    PortDescIR,
    RegDescIR,
    SimModuleIR,
    WordOp,
    compile_cpp_bundle,
)
from yosys_json_to_simir import (  # noqa: E402
    load_simir_from_yosys_json,
    run_yosys_to_json,
)


def make_random_sim_module(seed: int, n_ops: int = 80) -> SimModuleIR:
    """Generate a well-formed random multi-domain SimModuleIR covering all 20 WordOps."""
    rng = random.Random(seed)
    widths_pool = [1, 2, 5, 7, 8, 13, 16, 24, 31, 32, 48, 63, 64, 65, 96, 127, 128, 193]

    in_ports = [
        PortDescIR("rst_n", 1, 0),
        PortDescIR("icg_en", 1, 1),
    ]
    for i in range(4):
        w = rng.choice(widths_pool)
        in_ports.append(PortDescIR(f"in_{i}", w, 2 + i))

    reg_widths = [rng.choice(widths_pool) for _ in range(6)]
    slot_widths: list[int] = [p.width for p in in_ports] + list(reg_widths)
    by_width: dict[int, list[int]] = {}
    for idx, w in enumerate(slot_widths):
        by_width.setdefault(w, []).append(idx)

    stmts: list[WordOp] = []

    def add_op(op: WordOp) -> int:
        s = len(slot_widths)
        stmts.append(op)
        w = op.out_width
        slot_widths.append(w)
        by_width.setdefault(w, []).append(s)
        return s

    def pick_any() -> tuple[int, int]:
        s = rng.randrange(len(slot_widths))
        return s, slot_widths[s]

    def pick_w(w: int) -> int:
        cands = by_width.get(w)
        if cands:
            return rng.choice(cands)
        val = rng.getrandbits(w)
        return add_op(WordOp("const", (w, val), w))

    op_kinds = [
        "const", "not", "and", "or", "xor", "add", "sub", "mul",
        "shl", "lshr", "ashr", "eq", "ult", "slt",
        "extract", "concat", "zext", "sext", "rep", "ite",
    ]
    for k in range(n_ops):
        kind = op_kinds[k % len(op_kinds)] if k < len(op_kinds) else rng.choice(op_kinds)
        if kind == "const":
            w = rng.choice(widths_pool)
            add_op(WordOp("const", (w, rng.getrandbits(w)), w))
        elif kind == "not":
            a, w = pick_any()
            add_op(WordOp("not", (w, a), w))
        elif kind in ("and", "or", "xor", "add", "sub", "mul"):
            a, w = pick_any()
            b = pick_w(w)
            add_op(WordOp(kind, (w, a, b), w))
        elif kind in ("eq", "ult", "slt"):
            a, w = pick_any()
            b = pick_w(w)
            add_op(WordOp(kind, (w, a, b), 1))
        elif kind in ("shl", "lshr", "ashr"):
            a, w = pick_any()
            s_slot, nw = pick_any()
            if nw > 16:
                s_slot = add_op(WordOp("extract", (nw, 0, 8, s_slot), 8))
                nw = 8
            add_op(WordOp(kind, (w, nw, a, s_slot), w))
        elif kind == "extract":
            a, aw = pick_any()
            lo = rng.randrange(aw)
            ln = rng.randint(1, max(1, min(64, aw - lo)))
            add_op(WordOp("extract", (aw, lo, ln, a), ln))
        elif kind == "concat":
            hi, w1 = pick_any()
            lo, w2 = pick_any()
            if w1 + w2 <= 256:
                add_op(WordOp("concat", (w1, w2, hi, lo), w1 + w2))
            else:
                add_op(WordOp("not", (w1, hi), w1))
        elif kind in ("zext", "sext"):
            a, aw = pick_any()
            w2 = min(256, aw + rng.randint(1, 33))
            add_op(WordOp(kind, (aw, w2, a), w2))
        elif kind == "rep":
            a, ew = pick_any()
            if ew <= 32:
                n = rng.randint(2, max(2, min(4, 128 // ew)))
                add_op(WordOp("rep", (ew, n, a), ew * n))
            else:
                add_op(WordOp("not", (ew, a), ew))
        elif kind == "ite":
            c = pick_w(1)
            t, w = pick_any()
            f = pick_w(w)
            add_op(WordOp("ite", (w, c, t, f), w))

    domains = [
        ClockDomainIR(0, "clk_a", "pos", None),
        ClockDomainIR(1, "clk_b_icg", "pos", 1),
    ]
    regs: list[RegDescIR] = []
    latch_reset: list[str] = []
    for i, rw in enumerate(reg_widths):
        nxt = pick_w(rw)
        dom = i % 2
        rst_val = rng.getrandbits(rw)
        ar = (
            AsyncResetIR(rst_slot=0, active_low=True, reset_val_nat=rst_val)
            if (i % 2 == 0)
            else None
        )
        init_v = rst_val if ar is not None else rng.getrandbits(rw)
        for b in range(rw):
            latch_reset.append("one" if ((init_v >> b) & 1) else "zero")
        regs.append(
            RegDescIR(
                name=f"r_{i}",
                width=rw,
                domain_id=dom,
                next_slot=nxt,
                async_reset=ar,
                is_cdc_sync=False,
                init_val=init_v,
            )
        )

    out_ports: list[PortDescIR] = []
    for i in range(4):
        s, ow = pick_any()
        out_ports.append(PortDescIR(f"out_{i}", ow, s))

    mod = SimModuleIR(
        name=f"fuzz_mod_{seed}",
        latch_reset=latch_reset,
        stmts=stmts,
        domains=domains,
        regs=regs,
        in_ports=in_ports,
        out_ports=out_ports,
    )
    assert mod.check_wf(), f"fuzz_mod_{seed} failed check_wf!"
    return mod


def compare_three_policies(mod: SimModuleIR, work_dir: Path, n_steps: int, seed: int) -> None:
    """Compile `mod` under BitInt23, QBitsLimb (-DQZ_FORCE_QBITS), and Bits4X and diff traces."""
    b_fast = CppSimEmitter(mod, CppEmitOptions(policy="bitInt23")).emit_bundle()
    b_x4 = CppSimEmitter(mod, CppEmitOptions(policy="bits4X")).emit_bundle()

    _, so_bitint = compile_cpp_bundle(
        b_fast, work_dir / f"{mod.name}_bitint", work_dir / f"lib{mod.name}_bitint.so",
        opt_level="-O2",
    )
    _, so_limb = compile_cpp_bundle(
        b_fast, work_dir / f"{mod.name}_limb", work_dir / f"lib{mod.name}_limb.so",
        opt_level="-O2", extra_cxxflags=["-DQZ_FORCE_QBITS"],
    )
    _, so_x4 = compile_cpp_bundle(
        b_x4, work_dir / f"{mod.name}_x4", work_dir / f"lib{mod.name}_x4.so",
        opt_level="-O2",
    )
    assert so_bitint and so_limb and so_x4

    m_bi = QuartzSimModel(so_bitint)
    m_lm = QuartzSimModel(so_limb)
    m_x4 = QuartzSimModel(so_x4)
    models = [m_bi, m_lm, m_x4]
    try:
        rng = random.Random(seed ^ 0xA5A55A5A)
        in_sigs = [(p.name, p.width) for p in mod.in_ports]
        obs_sigs = [r.name for r in mod.regs] + [p.name for p in mod.out_ports]
        nd = max(1, len(mod.domains))

        for step in range(n_steps):
            for nm, w in in_sigs:
                v = rng.getrandbits(w)
                if nm == "rst_n" and step > 2 and rng.random() < 0.85:
                    v = 1
                for mdl in models:
                    mdl.set(nm, v)
            for mdl in models:
                mdl.apply_async_resets()
                mdl.eval_comb()
            mask = rng.randrange(1, (1 << nd))
            for mdl in models:
                mdl.tick_domains_mask(mask)

            for sig in obs_sigs:
                v_bi = m_bi.get(sig)
                v_lm = m_lm.get(sig)
                v_x4 = m_x4.get(sig)
                x_x4 = m_x4.get_xmask(sig)
                if not (v_bi == v_lm == v_x4 and x_x4 == 0):
                    raise AssertionError(
                        f"[{mod.name} step={step} sig={sig}] mismatch: "
                        f"BitInt23=0x{v_bi:x} QBitsLimb=0x{v_lm:x} Bits4X=0x{v_x4:x} (x=0x{x_x4:x})"
                    )
    finally:
        for mdl in models:
            mdl.close()


def main() -> int:
    work_dir = Path(tempfile.mkdtemp(prefix="qz_diff_fuzz_"))
    atexit.register(lambda: shutil.rmtree(work_dir, ignore_errors=True))

    print("=== [1/3] 20 Random All-20-WordOp Multi-Clock DAGs (BitInt23 vs QBitsLimb vs Bits4X) ===")
    for s in range(20):
        mod = make_random_sim_module(1000 + s, n_ops=80)
        compare_three_policies(mod, work_dir, n_steps=40, seed=1000 + s)
    print("  [OK] 20/20 random DAGs x 40 cycles = 800 multi-domain steps bit-exact!")

    print("=== [2/3] Multi-Clock SerDes Canary Verilog (BitInt23 vs QBitsLimb vs Bits4X) ===")
    v_canary = TOOLS_DIR / "tt_um_sigelink_canary_mock.v"
    j_canary = work_dir / "canary.json"
    run_yosys_to_json([v_canary], "tt_um_sigelink_canary_mock", j_canary)
    m_canary = load_simir_from_yosys_json(j_canary, "tt_um_sigelink_canary_mock")
    compare_three_policies(m_canary, work_dir, n_steps=200, seed=4242)
    print("  [OK] SerDes canary 200 multi-domain steps bit-exact across all 3 policies!")

    print("=== [3/3] 128-Bit Parallel PRBS-31 Verilog (BitInt23 vs QBitsLimb vs Bits4X) ===")
    v_prbs = TOOLS_DIR / "prbs31_128b.v"
    j_prbs = work_dir / "prbs.json"
    run_yosys_to_json([v_prbs], "prbs31_128b", j_prbs)
    m_prbs = load_simir_from_yosys_json(j_prbs, "prbs31_128b")
    compare_three_policies(m_prbs, work_dir, n_steps=200, seed=7777)
    print("  [OK] 128b PRBS-31 200 steps (25,600 bits) bit-exact across all 3 policies!")

    print("ALL_THREE_WAY_DIFFERENTIAL_FUZZ_GATES_PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
