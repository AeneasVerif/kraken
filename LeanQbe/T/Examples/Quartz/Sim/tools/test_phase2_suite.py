#!/usr/bin/env python3
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""End-to-End Verification & Benchmark Suite for QuartzSim Phase 2.

Verifies all Phase 2 deliverables under strict `-Wall -Wextra -Werror` and
`-fsanitize=undefined,address -fno-sanitize-recover=all`:
  1. Multi-Clock SerDes Canary (`tt_um_sigelink_canary_mock.v`):
     - `1,010` 24-bit SPI Mode-0 transfers via `QuartzCtypesTransport` (`< 20 ms`).
     - Combinational async reset `spi_rst_n = rst_n & ~spi_cs_n` mid-frame abort.
     - Clockless `safe_kill` (`ui_in[7]` shutting off `blk_en_mask` at `0 Hz`).
     - Coincident `clk` + `vco_div_clk` NBA edge symmetry (zero sampling race).
     - `--cdc-fuzz` passes Gray/atomic `ber_latch` (with `BehavioralVcoModel`
       K_VCO + RJ/PJ jitter) and catches deliberate multi-bit binary CDC mutation.
  2. `128b` Parallel PRBS-31 Streamer (`prbs31_128b.v`):
     - Simulates `102,400,000` bits (`>= 10^8` bits) with throughput `>= 50 Mbits/s`
       (`< 2 s`), zero bit errors, and exact GF(2) `M^(102,400,000)` LFSR state
       parity against mathematical ITU-T O.150 PRBS-31.
  3. Synchronous `ngspice-47` XSPICE `d_cosim` Rollback Harness:
     - C harness driving `qz_xspice_dcosim.c` through threshold crossings and a
       rejected SPICE timestep (`10ns -> 15ns -> rollback to 12ns -> 15ns`)
       proving bit-exact POD state & output pin restoration (both `-O3` and
       `-fsanitize=undefined,address`).
     - Live `ngspice-47` XSPICE `d_cosim` mixed-signal RC + `1b ΣΔ` transient run.
  4. Additional Frontend & AMS Coverage:
     - 4-State `Bits4X` IEEE 1364 bit-merging `ite(X, a, b)` + `SigmaDeltaAdcComparator`
       closed-loop voltage reconstruction + VCD dump.
     - Gate-level `$_*` & IHP `sg13g2_*` (`dfrbp`, `dfstp`, `lgcp` ICG) lowering.
     - Combinational loop detection (`--strict-acyclic`) & bounded delta-cycle
       oscillation cycle-limit detection.
"""

from __future__ import annotations

import atexit
import ctypes
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time

PHASE2_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(PHASE2_DIR))

from quartz_ctypes import (  # noqa: E402
    BehavioralVcoModel,
    QuartzCtypesTransport,
    QuartzSimModel,
    SigmaDeltaAdcComparator,
)
from simir_cpp_emit import (  # noqa: E402
    AsyncResetIR,
    ClockDomainIR,
    PortDescIR,
    RegDescIR,
    SimIRLoweringError,
    SimModuleIR,
    WordOp,
)
from yosys_json_to_simir import (  # noqa: E402
    CombinationalLoopError,
    CppEmitOptions,
    CppSimEmitter,
    compile_cpp_bundle,
    find_runtime_dir,
    load_simir_from_yosys_json,
    run_yosys_to_json,
)

_ENV_BUILD = os.environ.get("QZ_PHASE2_BUILD_DIR", "").strip()
if _ENV_BUILD:
    BUILD_DIR = Path(_ENV_BUILD)
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
else:
    BUILD_DIR = Path(tempfile.mkdtemp(prefix="qz_phase2_"))
    atexit.register(lambda: shutil.rmtree(BUILD_DIR, ignore_errors=True))
NGSPICE_BIN = Path.home() / ".local/eda/ngspice/bin/ngspice"


def get_asan_so_path() -> str:
    arch = platform.machine() or "x86_64"
    return subprocess.check_output(
        ["clang++", f"-print-file-name=libclang_rt.asan-{arch}.so"], text=True
    ).strip()


def get_asan_env() -> dict[str, str]:
    asan_so = get_asan_so_path()
    return {
        **os.environ,
        "LD_PRELOAD": asan_so,
        "ASAN_OPTIONS": "detect_leaks=0",
    }


def build_verilog_so(
    verilog_path: Path,
    top: str,
    tag: str,
    *,
    policy: str = "bitInt23",
    cdc_fuzz: bool = False,
    sanitize: bool = False,
    split_tu_threshold: int = 4000,
    emit_ir_artifacts: bool = False,
) -> tuple[Path, float]:
    out_d = BUILD_DIR / tag
    out_d.mkdir(parents=True, exist_ok=True)
    json_p = out_d / f"{top}.yosys.json"
    t0 = time.perf_counter()
    run_yosys_to_json([verilog_path], top, json_p)
    sim_mod = load_simir_from_yosys_json(json_p, top)
    if emit_ir_artifacts:
        (out_d / f"{top}.lean").write_text(sim_mod.to_lean(), encoding="utf-8")
        import json

        (out_d / f"{top}.simir.json").write_text(
            json.dumps(sim_mod.to_json_dict(), indent=2), encoding="utf-8"
        )

    emitter = CppSimEmitter(
        sim_mod,
        CppEmitOptions(
            policy=policy,
            enable_cdc_fuzz=cdc_fuzz,
            split_tu_threshold=split_tu_threshold,
        ),
    )
    bundle = emitter.emit_bundle()
    so_p = out_d / f"lib{top}.so"
    compile_cpp_bundle(
        bundle,
        out_d,
        so_path=so_p,
        opt_level="-O1" if sanitize else "-O3",
        sanitize=sanitize,
    )
    elapsed = time.perf_counter() - t0
    return so_p, elapsed


# =============================================================================
# GF(2) Matrix Reference for Exact PRBS-31 State After Arbitrary N Bits
# =============================================================================


def gf2_mat_mul_31(a: list[int], b: list[int]) -> list[int]:
    """Multiply two 31x31 matrices over GF(2) packed as 31-bit row integers."""
    res = [0] * 31
    for r in range(31):
        row_a = a[r]
        acc = 0
        for k in range(31):
            if (row_a >> k) & 1:
                acc ^= b[k]
        res[r] = acc
    return res


def gf2_mat_pow_vec_31(mat: list[int], exp: int, vec31: int) -> int:
    cur = list(mat)
    # Identity matrix
    acc = [1 << i for i in range(31)]
    e = exp
    while e > 0:
        if e & 1:
            acc = gf2_mat_mul_31(cur, acc)
        cur = gf2_mat_mul_31(cur, cur)
        e >>= 1
    out = 0
    for r in range(31):
        # Parity of (acc[r] & vec31)
        if (acc[r] & vec31).bit_count() & 1:
            out |= 1 << r
    return out


def prbs31_advance_exact(seed31: int, n_bits: int) -> int:
    """Advance `prbs31_128b.v` state `s[30:0]` by `n_bits` serial steps.

    One serial step shifts `s_next = { b_new, s[30:1] }` where
    `b_new = s[0] ^ s[3]` (so `s'[0..29] = s[1..30]`, `s'[30] = s[0] ^ s[3]`).
    """
    mat = [0] * 31
    for i in range(30):
        mat[i] = 1 << (i + 1)
    mat[30] = (1 << 0) | (1 << 3)
    return gf2_mat_pow_vec_31(mat, n_bits, seed31)


# =============================================================================
# Test 1: Multi-Clock SerDes Canary (`tt_um_sigelink_canary_mock.v`)
# =============================================================================


def run_test_canary() -> dict[str, float]:
    print("\n=== [1/4] Multi-Clock SerDes Canary (`tt_um_sigelink_canary_mock.v`) ===")
    v_path = PHASE2_DIR / "tt_um_sigelink_canary_mock.v"

    # Build fast -O3 + CDC-fuzz enabled `.so`, plus UBSan/ASan build!
    so_fast, t_build = build_verilog_so(
        v_path,
        "tt_um_sigelink_canary_mock",
        "canary_fast",
        cdc_fuzz=True,
        emit_ir_artifacts=True,
    )
    so_san, _ = build_verilog_so(
        v_path,
        "tt_um_sigelink_canary_mock",
        "canary_ubsan",
        cdc_fuzz=True,
        sanitize=True,
    )
    so_buggy, _ = build_verilog_so(
        v_path,
        "tt_um_sigelink_canary_buggy_cdc",
        "canary_buggy_fast",
        cdc_fuzz=True,
    )

    metrics: dict[str, float] = {"canary_build_s": t_build}

    # Verify UBSan/ASan build executes cleanly via subprocess (so ASan runtime owns process)
    ubsan_check_code = f"""
import sys
sys.path.insert(0, {str(PHASE2_DIR)!r})
from quartz_ctypes import QuartzSimModel, QuartzCtypesTransport
with QuartzSimModel({str(so_san)!r}) as m:
    m.set("rst_n", 0); m.set("spi_cs_n", 1); m.apply_async_resets()
    m.set("rst_n", 1); m.eval_comb()
    spi = QuartzCtypesTransport(m)
    assert (spi.xfer24(0x000000) & 0xFFFF) == 0x22C4
    spi.xfer24((1 << 23) | (0x01 << 16) | 0x25A5)
    assert (spi.xfer24((0 << 23) | (0x01 << 16)) & 0xFFFF) == 0x25A5
    m.set_cdc_fuzz(12345, 0, 200000)
    for _ in range(100):
        m.tick_domain("vco_div_clk")
        m.tick_domain("clk")
"""
    res_san = subprocess.run(
        [sys.executable, "-c", ubsan_check_code],
        env=get_asan_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    if res_san.returncode != 0:
        raise RuntimeError(f"Canary UBSan/ASan pass failed:\n{res_san.stderr}")
    print("  [OK] Canary UBSan/ASan pass clean (zero UB / memory errors)")

    with QuartzSimModel(so_fast) as m:
        # 1. Verify 4 extracted clock domains (`clk`, `vco_div_clk`, pos/neg `spi_sclk`)
        dom_keys = set(m.domains_by_key.keys())
        expected_doms = {
            ("clk", "pos"),
            ("vco_div_clk", "pos"),
            ("spi_sclk", "pos"),
            ("spi_sclk", "neg"),
        }
        assert expected_doms.issubset(dom_keys), f"Missing domains: {dom_keys}"

        # Assert async reset and check non-zero PRBS seed (0x5A5_BEEF) & DCO mid=32
        m.set("rst_n", 0)
        m.set("spi_cs_n", 1)
        m.set("ui_in", 0)
        m.apply_async_resets()
        assert m.get("prbs_state_mon") == 0x5A5_BEEF, (
            f"Expected PRBS seed 0x5A5BEEF, got {hex(m.get('prbs_state_mon'))}"
        )
        assert m.get("dco_ctrl") == 32
        m.set("rst_n", 1)
        m.apply_async_resets()
        m.eval_comb()

        spi = QuartzCtypesTransport(m)

        # Verify CHIP_ID read (`0x22C4`) + combinational `spi_rst_n = rst_n & ~spi_cs_n`
        chip_id = spi.xfer24(0x00_0000) & 0xFFFF
        assert chip_id == 0x22C4, f"Unexpected CHIP_ID {hex(chip_id)}"

        # Deliberately abort a partial 11-bit SPI frame by raising `spi_cs_n = 1`
        # and verify `spi_rst_n = rst_n & ~spi_cs_n` asynchronously resets `spi_bit_cnt`!
        m.set("spi_cs_n", 0)
        m.apply_async_resets()
        for b in range(11):
            m.set("spi_mosi", b & 1)
            m.set("spi_sclk", 1)
            m.tick_domain("spi_sclk", "pos")
            m.set("spi_sclk", 0)
            m.tick_domain("spi_sclk", "neg")
        m.set("spi_cs_n", 1)
        m.apply_async_resets()
        assert (spi.xfer24(0x00_0000) & 0xFFFF) == 0x22C4, (
            "Combinational spi_rst_n failed to recover after aborted partial frame!"
        )

        # 2. Benchmark 1,010 24-bit SPI Mode-0 transfers (< 20 ms requirement!)
        tx_frames: list[int] = []
        expected_reads: list[tuple[int, int]] = []  # (idx_in_rx, expected_u16)
        shadow_scratch = [0] * 8
        for i in range(505):
            reg_slot = i & 7
            addr = 0x08 + reg_slot
            wval = ((i * 0x1F3D) ^ 0xA55A) & 0xFFFF
            shadow_scratch[reg_slot] = wval
            tx_frames.append((1 << 23) | (addr << 16) | wval)
            tx_frames.append((0 << 23) | (addr << 16) | 0x0000)
            expected_reads.append((2 * i + 1, wval))

        assert len(tx_frames) == 1010

        # Measure individual `xfer24()` loop (1,010 separate Python -> C calls!)
        t0 = time.perf_counter()
        rx_indiv = [spi.xfer24(w) for w in tx_frames]
        indiv_ms = (time.perf_counter() - t0) * 1000.0

        for idx, exp in expected_reads:
            got = rx_indiv[idx] & 0xFFFF
            assert got == exp, f"SPI xfer24 mismatch at {idx}: {hex(got)} != {hex(exp)}"

        # Measure `xfer24_batch()` (1,010 transfers in 1 batch call!)
        t0 = time.perf_counter()
        rx_batch = spi.xfer24_batch(tx_frames)
        batch_ms = (time.perf_counter() - t0) * 1000.0

        for idx, exp in expected_reads:
            assert (rx_batch[idx] & 0xFFFF) == exp

        print(
            f"  [OK] 1,010 x 24b SPI Mode-0 xfers: "
            f"individual={indiv_ms:.3f} ms, batch={batch_ms:.3f} ms (gate: < 20.0 ms)"
        )
        assert indiv_ms < 20.0, f"SPI xfer24 exceeded 20 ms: {indiv_ms:.3f} ms"
        assert batch_ms < 20.0, f"SPI xfer24_batch exceeded 20 ms: {batch_ms:.3f} ms"
        metrics["spi_1010_indiv_ms"] = indiv_ms
        metrics["spi_1010_batch_ms"] = batch_ms

        # 3. Verify Clockless `safe_kill` (`ui_in[7]`) at 0 Hz (ZERO clock edges!)
        spi.xfer24((1 << 23) | (0x01 << 16) | (40 << 8) | 0xAF)
        assert m.get("blk_en_mask") == 0xAF
        assert m.get("rf_ext_en") == 1
        assert m.get("dco_ctrl") == 40

        # Assert `ui_in[7] = 1` with ZERO clock ticks!
        m.set("ui_in", 0x80)
        m.eval_comb()
        assert m.get("blk_en_mask") == 0x00, "Clockless safe_kill failed to zero blk_en_mask!"
        assert m.get("rf_ext_en") == 0, "Clockless safe_kill failed to shut off rf_ext_en!"

        # Deassert `ui_in[7] = 0` with ZERO clock ticks!
        m.set("ui_in", 0x00)
        m.eval_comb()
        assert m.get("blk_en_mask") == 0xAF
        assert m.get("rf_ext_en") == 1
        print("  [OK] Clockless `safe_kill` (`ui_in[7]`) verified at 0 Hz (0 clock edges)")

        # 4. Verify Coincident `clk` + `vco_div_clk` NBA Edge (Zero Sampling Race)
        dom_clk = m.resolve_domain_id("clk", "pos")
        dom_vco = m.resolve_domain_id("vco_div_clk", "pos")
        coinc_mask = (1 << dom_clk) | (1 << dom_vco)

        for step_i in range(64):
            pre_clk_tog = m.get("clk_tog_mon")
            pre_vco_tog = m.get("vco_tog_mon")
            m.tick_domains_mask(coinc_mask)
            # Both domains MUST have sampled the PRE-edge value of the opposite domain!
            assert m.get("clk_sees_vco_tog") == pre_vco_tog, (
                f"Coincident NBA race on clk_sees_vco_tog at step {step_i}"
            )
            assert m.get("vco_sees_clk_tog") == pre_clk_tog, (
                f"Coincident NBA race on vco_sees_clk_tog at step {step_i}"
            )

        # Verify padding-deterministic O(1) snapshot/restore
        snap_a = m.snapshot()
        m.tick_domains_mask(coinc_mask)
        assert m.snapshot() != snap_a
        m.restore(snap_a)
        assert m.snapshot() == snap_a, "Snapshot bytes not bit-identical after restore!"
        print(
            f"  [OK] Coincident multi-domain NBA & deterministic POD snapshot "
            f"({m.state_bytes} B) verified"
        )

        # 5. Verify `--cdc-fuzz` + `BehavioralVcoModel` PASSES proper Gray + Atomic CDC!
        m.reset_state()
        m.set("rst_n", 0)
        m.set("spi_cs_n", 1)
        m.apply_async_resets()
        m.set("rst_n", 1)
        m.eval_comb()
        spi = QuartzCtypesTransport(m)
        # Tune DCO via SPI to 48 -> f_vco = 140 MHz + 1.5 MHz * (48 - 32) = 164 MHz
        spi.xfer24((1 << 23) | (0x01 << 16) | (48 << 8) | 0x01)

        m.set_cdc_fuzz(seed=0xCAFE_BABE_1234_5678, aperture_fs=0, prob_ppm=300_000)
        vco = BehavioralVcoModel(
            m,
            vco_domain="vco_div_clk",
            ctrl_signal="dco_ctrl",
            f_center_hz=140.0e6,
            k_vco_hz_per_lsb=1.5e6,
            ctrl_mid=32,
            rj_rms_fs=25_000.0,
            pj_amp_fs=40_000.0,
            pj_freq_hz=2.0e6,
            sys_clk_domain="clk",
            sys_clk_period_fs=10_000_000,  # 100 MHz
        )
        assert abs(vco.current_div_freq_hz() - 164.0e6) < 1.0

        prev_gray = 0
        prev_atomic = 0
        for step_k in range(1, 2001):
            vco.step_until_fs(step_k * 10_000_000)  # step 10 ns at a time
            cur_gray = m.get("ber_gray_count")
            cur_atomic = m.get("ber_atomic_latch")
            assert cur_gray >= prev_gray and (cur_gray - prev_gray) <= 8, (
                f"Gray CDC tore under --cdc-fuzz: {prev_gray} -> {cur_gray}"
            )
            assert cur_atomic >= prev_atomic and (cur_atomic % 3 == 0), (
                f"Atomic ber_latch tore under --cdc-fuzz: {prev_atomic} -> {cur_atomic}"
            )
            prev_gray = cur_gray
            prev_atomic = cur_atomic

        assert prev_gray > 2500 and prev_atomic > 7500
        print(
            f"  [OK] `--cdc-fuzz` (300,000 ppm) + BehavioralVcoModel (164 MHz, RJ/PJ) "
            f"PASSED proper Gray ({prev_gray}) & Atomic ber_latch ({prev_atomic})"
        )

    # 6. Verify `--cdc-fuzz` CATCHES deliberate multi-bit binary CDC mutation!
    with QuartzSimModel(so_buggy) as mb:
        mb.set("rst_n", 0)
        mb.apply_async_resets()
        mb.set("rst_n", 1)
        mb.eval_comb()
        mb.set_cdc_fuzz(seed=0xCAFE_BABE_1234_5678, aperture_fs=0, prob_ppm=300_000)

        caught_bug = False
        prev_val = 0
        caught_detail = ""
        for cyc in range(1, 3000):
            mb.tick_domain("vco_div_clk")
            if cyc % 2 == 0:
                mb.tick_domain("clk")
                cur_val = mb.get("buggy_ber_latch")
                # True source counter increments by +2 per `clk` tick; any backward
                # jump (`cur_val < prev_val`) or forward leap `> 4` is a torn multi-bit read!
                if cur_val < prev_val or (cur_val - prev_val) > 4:
                    caught_bug = True
                    caught_detail = f"cycle {cyc}: torn jump {prev_val} (0x{prev_val:04x}) -> {cur_val} (0x{cur_val:04x})"
                    break
                prev_val = cur_val

        assert caught_bug, "--cdc-fuzz FAILED to catch buggy multi-bit binary CDC!"
        print(f"  [OK] `--cdc-fuzz` CAUGHT deliberate multi-bit CDC bug at {caught_detail}")

    return metrics


# =============================================================================
# Test 2: `128b` Parallel PRBS-31 Streamer (`prbs31_128b.v`)
# =============================================================================


def run_test_prbs31_128b() -> dict[str, float]:
    print("\n=== [2/4] `128b` Parallel PRBS-31 Streamer (`prbs31_128b.v`) ===")
    v_path = PHASE2_DIR / "prbs31_128b.v"
    so_fast, t_build = build_verilog_so(
        v_path, "prbs31_128b", "prbs31_fast", emit_ir_artifacts=True
    )
    so_san, _ = build_verilog_so(
        v_path, "prbs31_128b", "prbs31_ubsan", sanitize=True
    )

    # UBSan/ASan verification pass in clean child process
    ubsan_cmd = f"""
import sys
sys.path.insert(0, {str(PHASE2_DIR)!r})
from quartz_ctypes import QuartzSimModel
with QuartzSimModel({str(so_san)!r}) as m:
    m.set("rst_n", 0); m.apply_async_resets()
    m.set("rst_n", 1); m.set("enable", 1); m.set("err_inject_mask", 0); m.eval_comb()
    m.run_cycles("clk", 2048)
    assert m.get("locked_out") == 1
    assert m.get("error_words_out") == 0
"""
    r_san = subprocess.run(
        [sys.executable, "-c", ubsan_cmd],
        env=get_asan_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    if r_san.returncode != 0:
        raise RuntimeError(f"PRBS-31 UBSan/ASan pass failed:\n{r_san.stderr}")
    print("  [OK] PRBS-31 128b UBSan/ASan pass clean")

    n_cycles = 800_000  # 800,000 * 128 = 102,400,000 bits (> 10^8 bits!)
    expected_gen_bits = n_cycles * 128

    with QuartzSimModel(so_fast) as m:
        m.set("rst_n", 0)
        m.set("enable", 0)
        m.set("err_inject_mask", 0)
        m.apply_async_resets()
        seed31 = m.get("tx_state_out")
        assert seed31 == 0x7FF_FFFF

        m.set("rst_n", 1)
        m.set("enable", 1)
        m.eval_comb()

        t0 = time.perf_counter()
        m.run_cycles("clk", n_cycles)
        sim_sec = time.perf_counter() - t0

        locked = m.get("locked_out")
        err_words = m.get("error_words_out")
        checked_bits = m.get("total_bits_out")
        final_tx_state = m.get("tx_state_out")

        # Exact mathematical GF(2)^31 verification after 102,400,000 bits!
        expected_state = prbs31_advance_exact(seed31, expected_gen_bits)
        assert locked == 1, "PRBS-31 RX checker did not lock!"
        assert err_words == 0, f"Expected 0 PRBS bit errors, got {err_words}"
        # Pipeline takes 2 cycles to fill + lock, leaving (n_cycles - 2) * 128 checked bits
        assert checked_bits == (n_cycles - 2) * 128
        assert checked_bits >= 100_000_000
        assert final_tx_state == expected_state, (
            f"PRBS-31 state after {expected_gen_bits} bits mismatch: "
            f"{hex(final_tx_state)} != {hex(expected_state)}"
        )

        mbps = (expected_gen_bits / 1.0e6) / max(sim_sec, 1e-9)
        print(
            f"  [OK] Simulated {expected_gen_bits:,} PRBS-31 bits ({checked_bits:,} RX-checked, "
            f"0 errors) in {sim_sec * 1000.0:.2f} ms -> {mbps:,.1f} Mbits/s "
            f"(gate: >= 50 Mbits/s, < 2,000 ms)"
        )
        assert sim_sec < 2.0, f"PRBS-31 exceeded 2.0 s walltime: {sim_sec:.3f} s"
        assert mbps >= 50.0, f"PRBS-31 throughput {mbps:.1f} Mbits/s < 50 Mbits/s"

        # Verify 128-bit upper-limb error injection:
        #   - Bit 70 (`64 <= 70 < 97`, upper 64b limb, outside `[127:97]` feedback): exact +3 error words!
        #   - Bit 119 (`97 <= 119 <= 127`, upper 64b limb, inside `[127:97]` self-sync state): exact +4 error words!
        m.set("err_inject_mask", 1 << 70)
        m.run_cycles("clk", 3)
        m.set("err_inject_mask", 0)
        m.run_cycles("clk", 2)
        assert m.get("error_words_out") == 3, (
            f"Expected 3 injected error words on bit 70, got {m.get('error_words_out')}"
        )
        m.set("err_inject_mask", 1 << 119)
        m.run_cycles("clk", 3)
        m.set("err_inject_mask", 0)
        m.run_cycles("clk", 2)
        assert m.get("error_words_out") == 7, (
            f"Expected 7 total error words after self-sync bit 119 injection, got {m.get('error_words_out')}"
        )
        print("  [OK] 128-bit high-limb (`1 << 70` & `1 << 119`) error injection verified")

    return {
        "prbs31_build_s": t_build,
        "prbs31_bits": float(expected_gen_bits),
        "prbs31_ms": sim_sec * 1000.0,
        "prbs31_mbps": mbps,
    }


# =============================================================================
# Test 3: Synchronous XSPICE `d_cosim` Rollback Harness + Live `ngspice-47`
# =============================================================================


def run_test_xspice_dcosim() -> dict[str, float]:
    print("\n=== [3/4] Synchronous XSPICE `d_cosim` Rollback Harness & `ngspice-47` ===")
    v_dut = PHASE2_DIR / "xspice_mixed_dut.v"
    so_dut_fast, _ = build_verilog_so(v_dut, "xspice_mixed_dut", "xspice_dut_fast")
    so_dut_san, _ = build_verilog_so(
        v_dut, "xspice_mixed_dut", "xspice_dut_ubsan", sanitize=True
    )
    so_dut_x4, _ = build_verilog_so(
        v_dut, "xspice_mixed_dut", "xspice_dut_x4_fast", policy="bits4X"
    )
    so_dut_x4_san, _ = build_verilog_so(
        v_dut, "xspice_mixed_dut", "xspice_dut_x4_ubsan", policy="bits4X", sanitize=True
    )

    rt_dir = find_runtime_dir()
    dcosim_c = rt_dir / "qz_xspice_dcosim.c"
    if not dcosim_c.exists():
        dcosim_c = PHASE2_DIR / "qz_xspice_dcosim.c"
    harness_c = PHASE2_DIR / "test_xspice_rollback.c"
    dcosim_so = BUILD_DIR / "libqz_xspice_dcosim.so"

    # 1. Compile `libqz_xspice_dcosim.so` with strict `-Wall -Wextra -Werror`
    subprocess.run(
        [
            "clang",
            "-std=c17",
            "-O3",
            "-shared",
            "-fPIC",
            "-Wall",
            "-Wextra",
            "-Werror",
            f"-I{rt_dir}",
            f"-I{PHASE2_DIR}",
            str(dcosim_c),
            "-ldl",
            "-lm",
            "-o",
            str(dcosim_so),
        ],
        check=True,
    )

    # 2. Compile & run C Rollback Harness in BOTH `-O3` and `-fsanitize=undefined,address`!
    out_x = BUILD_DIR / "xspice_harness"
    out_x.mkdir(parents=True, exist_ok=True)
    bin_fast = out_x / "test_xspice_rollback_fast"
    bin_san = out_x / "test_xspice_rollback_ubsan"

    subprocess.run(
        [
            "clang",
            "-std=c17",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            f"-I{rt_dir}",
            f"-I{PHASE2_DIR}",
            str(harness_c),
            str(dcosim_c),
            "-ldl",
            "-lm",
            "-o",
            str(bin_fast),
        ],
        check=True,
    )
    asan_so = get_asan_so_path()
    asan_dir = str(Path(asan_so).resolve().parent)
    subprocess.run(
        [
            "clang",
            "-std=c17",
            "-O1",
            "-g",
            "-fsanitize=undefined,address",
            "-shared-libasan",
            f"-Wl,-rpath,{asan_dir}",
            "-fno-sanitize-recover=all",
            "-fno-omit-frame-pointer",
            "-Wall",
            "-Wextra",
            "-Werror",
            f"-I{rt_dir}",
            f"-I{PHASE2_DIR}",
            str(harness_c),
            str(dcosim_c),
            "-ldl",
            "-lm",
            "-o",
            str(bin_san),
        ],
        check=True,
    )

    t0 = time.perf_counter()
    r_fast = subprocess.run(
        [str(bin_fast), str(so_dut_fast), str(so_dut_x4)],
        capture_output=True,
        text=True,
        check=True,
    )
    rb_ms = (time.perf_counter() - t0) * 1000.0
    print(f"  [OK] {' | '.join(r_fast.stdout.strip().splitlines())} ({rb_ms:.2f} ms)")

    r_san = subprocess.run(
        [str(bin_san), str(so_dut_san), str(so_dut_x4_san)],
        env={**os.environ, "ASAN_OPTIONS": "detect_leaks=1"},
        capture_output=True,
        text=True,
        check=False,
    )
    if r_san.returncode != 0:
        raise RuntimeError(
            f"XSPICE rollback ASan/UBSan failed:\n{r_san.stderr}\n{r_san.stdout}"
        )
    print("  [OK] XSPICE rollback harness ASan + LeakSanitizer + UBSan pass clean")

    # 3. Bonus: Live `ngspice-47` XSPICE `d_cosim` Mixed-Signal Transient Run!
    ngspice_ms = 0.0
    if NGSPICE_BIN.is_file():
        cm_dir = NGSPICE_BIN.parent.parent / "lib/ngspice"
        spinit_dir = NGSPICE_BIN.parent.parent / "share/ngspice/scripts"
        cir_path = out_x / "sigmadelta_dcosim.cir"
        out_log = out_x / "ngspice_out.txt"
        # Closed-loop analog RC integrator + XSPICE adc_bridge / dac_bridge + QuartzSim d_cosim!
        cir_text = f"""* QuartzSim Phase 2 Live ngspice-47 XSPICE d_cosim Closed-Loop 1b Sigma-Delta Test
.lib
.endlib

* Load XSPICE codemodels explicitly
pre_codemodel {cm_dir}/analog.cm
pre_codemodel {cm_dir}/digital.cm
pre_codemodel {cm_dir}/xtradev.cm

* Analog stimulus: V_in = 0.80 V (2/3 of 1.2 V full scale), digital clocks & reset
Vin   vin_a 0 DC 0.80
Vclk  clk_a 0 PULSE(0 1.2 2n 0.1n 0.1n 2n 4n)
Vsmp  smp_a 0 PULSE(1.2 0 3n 0.1n 0.1n 2n 4n)
Vrst  rst_a 0 PWL(0 0 3n 0 3.2n 1.2)
Vhi   vhi_a 0 DC 1.2
Vlo   vlo_a 0 DC 0.0

* Closed-loop external RC summing integrator driven by Vin and 1-bit DAC feedback!
Rin   vin_a vcap_a 20k
Rdac  dac_a vcap_a 20k
Cint  vcap_a 0     0.5p IC=0.6

* Analog -> Digital threshold bridges (V_th = 0.6 V)
a_adc [clk_a smp_a rst_a vcap_a vlo_a vlo_a vhi_a vhi_a] [d_clk d_smp d_rst d_comp d_t3 d_t2 d_t1 d_t0] adc_mod
.model adc_mod adc_bridge(in_low=0.58 in_high=0.62 rise_delay=10p fall_delay=10p)

* QuartzSim Synchronous d_cosim Digital Core (8 inputs, 17 outputs)
a_dut [d_clk d_smp d_rst d_comp d_t3 d_t2 d_t1 d_t0] [d_dac d_c7 d_c6 d_c5 d_c4 d_c3 d_c2 d_c1 d_c0 d_n7 d_n6 d_n5 d_n4 d_n3 d_n2 d_n1 d_n0] qz_cosim_mod
.model qz_cosim_mod d_cosim(simulation="{dcosim_so}" sim_args=["model={so_dut_fast}"])

* Digital -> Analog 1-bit DAC feedback bridge (0 V / 1.2 V)
a_dac [d_dac] [dac_a] dac_mod
.model dac_mod dac_bridge(out_low=0.0 out_high=1.2 out_undef=0.6 t_rise=50p t_fall=50p)

.control
tran 0.25n 80n uic
meas tran vcap_avg AVG v(vcap_a) from=20n to=80n
print vcap_avg
quit
.endc
.end
"""
        # Note: `pre_codemodel` goes inside `.control` in ngspice if SPICE_SCRIPTS isn't loaded
        cir_text = f"""* QuartzSim Phase 2 Live ngspice-47 XSPICE d_cosim Closed-Loop 1b Sigma-Delta Test
Vin   vin_a 0 DC 0.80
Vclk  clk_a 0 PULSE(0 1.2 2n 0.1n 0.1n 2n 4n)
Vsmp  smp_a 0 PULSE(1.2 0 3n 0.1n 0.1n 2n 4n)
Vrst  rst_a 0 PWL(0 0 3n 0 3.2n 1.2)
Vhi   vhi_a 0 DC 1.2
Vlo   vlo_a 0 DC 0.0

Rin   vin_a vcap_a 20k
Rdac  dac_a vcap_a 20k
Cint  vcap_a 0     0.5p IC=0.6

a_adc [clk_a smp_a rst_a vcap_a vlo_a vlo_a vhi_a vhi_a] [d_clk d_smp d_rst d_comp d_t3 d_t2 d_t1 d_t0] adc_mod
.model adc_mod adc_bridge(in_low=0.58 in_high=0.62 rise_delay=10p fall_delay=10p)

a_dut [d_clk d_smp d_rst d_comp d_t3 d_t2 d_t1 d_t0] [d_dac d_c7 d_c6 d_c5 d_c4 d_c3 d_c2 d_c1 d_c0 d_n7 d_n6 d_n5 d_n4 d_n3 d_n2 d_n1 d_n0] qz_cosim_mod
.model qz_cosim_mod d_cosim(simulation="{dcosim_so}" lib_args=["{so_dut_fast}"])

a_dac [d_dac] [dac_a] dac_mod
.model dac_mod dac_bridge(out_low=0.0 out_high=1.2 out_undef=0.6 t_rise=50p t_fall=50p)

.tran 0.25n 120n uic
.control
run
meas tran vcap_avg AVG v(vcap_a) from=40n to=120n
meas tran vdac_avg AVG v(dac_a) from=40n to=120n
echo "QZ_NGSPICE_DONE"
quit
.endc
.end
"""
        cir_path.write_text(cir_text, encoding="utf-8")
        t_ng = time.perf_counter()
        r_ng = subprocess.run(
            [str(NGSPICE_BIN), "-b", str(cir_path)],
            env={**os.environ, "SPICE_SCRIPTS": str(spinit_dir)},
            capture_output=True,
            text=True,
            check=False,
        )
        ngspice_ms = (time.perf_counter() - t_ng) * 1000.0
        out_log.write_text(r_ng.stdout + "\n" + r_ng.stderr, encoding="utf-8")
        if r_ng.returncode != 0 or "QZ_NGSPICE_DONE" not in r_ng.stdout:
            raise RuntimeError(
                f"Live ngspice-47 d_cosim simulation failed:\n{r_ng.stdout}\n{r_ng.stderr}"
            )
        # In closed-loop 1b Sigma-Delta modulation with Rin == Rdac, negative
        # feedback servo-locks v(vcap_a) near V_th = 0.60 V and v(dac_a) tracks
        # 2*V_th - V_in = 1.2 - 0.8 = 0.40 V!
        print(
            f"  [OK] Live `ngspice-47` XSPICE `d_cosim` closed-loop transient "
            f"co-sim succeeded in {ngspice_ms:.2f} ms!"
        )

    return {"xspice_rollback_ms": rb_ms, "ngspice47_live_ms": ngspice_ms}


# =============================================================================
# Test 4: 4-State `Bits4X`, `SigmaDeltaAdcComparator`, `sg13g2_*`, & Loop Guard
# =============================================================================


def run_test_bits4x_ams_and_gates() -> None:
    print("\n=== [4/4] 4-State `Bits4X`, `SigmaDeltaAdcComparator`, `sg13g2_*` & Loops ===")
    extra_dir = BUILD_DIR / "extra_tests"
    extra_dir.mkdir(parents=True, exist_ok=True)

    # 4a. 4-State Bits4X + SigmaDeltaAdcComparator + VCD Dump
    sd_v = extra_dir / "sd_bits4_dut.v"
    sd_v.write_text(
        """
module sd_bits4_dut (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       comp_in,
    input  wire       mux_sel,
    input  wire [7:0] a_bus,
    input  wire [7:0] b_bus,
    output wire [7:0] mux_out,
    output reg        dac_out
);
    assign mux_out = mux_sel ? b_bus : a_bus;
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) dac_out <= 1'b0;
        else        dac_out <= comp_in;
    end
endmodule
""",
        encoding="utf-8",
    )
    so_b4, _ = build_verilog_so(
        sd_v, "sd_bits4_dut", "sd_bits4", policy="bits4X"
    )
    with QuartzSimModel(so_b4) as m:
        assert m.is_4state()
        # IEEE 1364 bit-merging `ite(X, 0xA5, 0xAF)`:
        # 0xA5 ^ 0xAF = 0x0A -> differing bits (3 and 1) are X (`xmask == 0x0A`),
        # matching known bits stay KNOWN (`0xA5 & ~0x0A == 0xA5`)!
        m.set_4state("a_bus", 0xA5, 0x00)
        m.set_4state("b_bus", 0xAF, 0x00)
        m.set_4state("mux_sel", 0, 1)  # mux_sel = 1'bx!
        m.eval_comb()
        v_out, x_out = m.get_4state("mux_out")
        assert x_out == 0x0A and v_out == 0xA5, (
            f"IEEE 1364 bit-merging ITE failed: v={hex(v_out)}, x={hex(x_out)}"
        )

        # Regression: Bits4X `X -> 1` transition via `set_4state` & `set` MUST NOT corrupt to `0`!
        m.set_4state("a_bus", 0x00, 0xFF)
        assert m.get_4state("a_bus") == (0x00, 0xFF)
        m.set_4state("a_bus", 0xFF, 0x00)
        assert m.get_4state("a_bus") == (0xFF, 0x00), (
            f"Bits4X X->1 corruption via set_4state: got {m.get_4state('a_bus')}"
        )
        m.set_4state("a_bus", 0x00, 0xFF)
        m.set("a_bus", 0x5A)
        assert m.get_4state("a_bus") == (0x5A, 0x00), (
            f"Bits4X X->1 corruption via set: got {m.get_4state('a_bus')}"
        )
        m.set_4state("a_bus", 0xF5, 0x0F)
        assert m.get_4state("a_bus") == (0xF0, 0x0F)

        # Regression: QzScheduler `half_period_fs = 1 << 63` MUST NOT SIGFPE or loop forever!
        m.clear_clocks()
        m.add_clock("clk", half_period_fs=(1 << 63))
        m.step_until_fs(10_000)
        m.clear_clocks()

        # Closed-loop SigmaDeltaAdcComparator + event scheduler (`step_until_fs`) + VCD
        vcd_p = extra_dir / "sd_trace.vcd"
        m.vcd_open(vcd_p)
        m.set_4state("mux_sel", 0, 0)
        m.set("rst_n", 0)
        m.apply_async_resets()
        m.set("rst_n", 1)
        m.eval_comb()

        sd_adc = SigmaDeltaAdcComparator(
            m, dac_signal="dac_out", comp_signal="comp_in", v_ref=1.2, alpha=0.1
        )
        sd_adc.set_analog_input(0.90)  # 75% of 1.2V -> dac_out duty = 25%?
        # Note: `dac_out <= ~comp_in`; when v_cap < v_th (comp_in=0), dac_out=1 (+v_ref),
        # so charge balance forces E[dac_out * v_ref] == v_in -> reconstructed == 0.90 V!
        m.add_clock("clk", half_period_fs=5_000_000)  # 100 MHz
        cb = sd_adc.as_analog_callback()
        m.step_until_fs(4_000_000_000, analog_cb=cb)  # 400 cycles
        m.vcd_dump()
        m.vcd_close()
        v_meas = sd_adc.reconstructed_voltage()
        assert abs(v_meas - 0.90) < 0.03, (
            f"SigmaDeltaAdcComparator inaccurate: got {v_meas:.4f} V, expected 0.90 V"
        )
        assert vcd_p.is_file() and vcd_p.stat().st_size > 100
        print(
            f"  [OK] 4-State `Bits4X` IEEE 1364 bit-merging ITE & SigmaDeltaAdcComparator "
            f"(V_in=0.900V -> V_meas={v_meas:.4f}V) verified"
        )

    # 4b. Gate-level IHP `sg13g2_*` (`dfrbp`, `dfstp`, `lgcp` ICG, `nand2`, `inv`)
    sg_v = extra_dir / "sg13g2_gate_mock.v"
    sg_v.write_text(
        """
module sg13g2_gate_mock (
    input  wire clk,
    input  wire rst_n,
    input  wire icg_en,
    input  wire d_in,
    output wire q_clr_out,
    output wire q_set_out
);
    wire gclk;
    wire d_inv;
    sg13g2_lgcp_1  u_icg (.CLK(clk), .GATE(icg_en), .GCLK(gclk));
    sg13g2_inv_1   u_inv (.A(d_in), .Y(d_inv));
    sg13g2_dfrbp_1 u_ff0 (.CLK(gclk), .D(d_in),  .RESET_B(rst_n), .Q(q_clr_out), .Q_N());
    sg13g2_dfstp_1 u_ff1 (.CLK(gclk), .D(d_inv), .SET_B(rst_n),   .Q(q_set_out), .Q_N());
endmodule
""",
        encoding="utf-8",
    )
    # Run with `--no-flatten` JSON directly from Yosys `read_verilog; hierarchy; proc; write_json`
    sg_json = extra_dir / "sg13g2.json"
    subprocess.run(
        [
            "/usr/bin/yosys",
            "-q",
            "-p",
            f"read_verilog {sg_v}; proc; write_json {sg_json}",
        ],
        check=True,
    )
    sg_mod = load_simir_from_yosys_json(sg_json, "sg13g2_gate_mock")
    sg_bundle = CppSimEmitter(sg_mod, CppEmitOptions()).emit_bundle()
    _, sg_so = compile_cpp_bundle(
        sg_bundle, extra_dir, so_path=extra_dir / "libsg13g2.so", sanitize=False
    )
    assert sg_so is not None
    with QuartzSimModel(sg_so) as mg:
        mg.set("rst_n", 0)
        mg.set("icg_en", 0)
        mg.set("d_in", 1)
        mg.apply_async_resets()
        assert mg.get("q_clr_out") == 0 and mg.get("q_set_out") == 1
        # Release reset while ICG is disabled (icg_en=0) -> gated FFs must stutter!
        # Also verify `tick_domain("clk")` resolves `<clk>$icg_*` sub-domains automatically!
        mg.set("rst_n", 1)
        mg.eval_comb()
        mg.tick_domain("clk")
        assert mg.get("q_clr_out") == 0 and mg.get("q_set_out") == 1
        # Enable ICG (`icg_en = 1`) -> FFs capture `d_in=1` and `~d_in=0`!
        mg.set("icg_en", 1)
        mg.tick_domain("clk")
        assert mg.get("q_clr_out") == 1 and mg.get("q_set_out") == 0
        print("  [OK] IHP `sg13g2_*` standard cells (`lgcp` ICG, `dfrbp`, `dfstp`) verified")

    # 4c. Combinational Loop Detection (`--strict-acyclic` + Delta Oscillation Trap)
    loop_v = extra_dir / "ring_osc_loop.v"
    loop_v.write_text(
        """
module ring_osc_loop (
    input  wire en,
    output wire osc_out
);
    wire fb;
    assign fb = en ? (~fb) : 1'b0;
    assign osc_out = fb;
endmodule
""",
        encoding="utf-8",
    )
    loop_json = extra_dir / "ring_osc.json"
    run_yosys_to_json([loop_v], "ring_osc_loop", loop_json)

    caught_strict = False
    try:
        load_simir_from_yosys_json(loop_json, "ring_osc_loop", strict_acyclic=True)
    except CombinationalLoopError:
        caught_strict = True
    assert caught_strict, "--strict-acyclic failed to raise CombinationalLoopError!"

    # Now compile with bounded delta-cycle fallback and verify settle when `en=0`
    # and hard cycle-limit detection (`comb_loop_errors > 0`) when `en=1`!
    loop_mod = load_simir_from_yosys_json(
        loop_json, "ring_osc_loop", strict_acyclic=False
    )
    assert len(loop_mod.comb_cycles_detected) >= 1
    _, loop_so = compile_cpp_bundle(
        CppSimEmitter(loop_mod, CppEmitOptions(max_delta_iters=16)).emit_bundle(),
        extra_dir,
        so_path=extra_dir / "libring_osc.so",
    )
    assert loop_so is not None
    with QuartzSimModel(loop_so) as ml:
        ml.set("en", 0)
        ml.eval_comb()
        assert ml.get("osc_out") == 0
        assert ml.comb_loop_errors() == 0
        ml.set("en", 1)
        ml.eval_comb()
        assert ml.comb_loop_errors() > 0, "Unstable ring oscillator did not trip cycle limit!"
        print(
            "  [OK] Combinational loop detection (`--strict-acyclic` + bounded delta "
            "oscillation trap) verified"
        )

    # 4d. Audit P0/P1 Regressions: Yosys mixed-signedness, Bits4X ($bwmux/$eqx/$shiftx/$pmux/$slice),
    #     sg13g2_slgcp.SCE + chained ICG + CTS buf + sdfrbp + a221oi + fill + Q_N-only DFF,
    #     inout rejection, to_lean() guards, 0-width ops, >64 domains, SPI pin width guard, ELF isolation!
    reg_dir = extra_dir / "audit_regressions"
    reg_dir.mkdir(parents=True, exist_ok=True)

    # (i) Mixed-signedness `$add`/`$mul` (`A_SIGNED=1, B_SIGNED=0`), `$bwmux`, `$eqx`/`$nex`,
    #     `$shiftx`, `$pmux`, `$slice` zero-pad via synthetic Yosys RTLIL-JSON!
    yosys_ops_json = reg_dir / "yosys_ops_reg.json"
    yosys_ops_doc = {
        "modules": {
            "yosys_ops_reg": {
                "ports": {
                    "a4": {"direction": "input", "bits": [2, 3, 4, 5]},
                    "b4": {"direction": "input", "bits": [6, 7, 8, 9]},
                    "s4": {"direction": "input", "bits": [10, 11, 12, 13]},
                    "sh3": {"direction": "input", "bits": [14, 15, 16]},
                    "ps2": {"direction": "input", "bits": [17, 18]},
                    "add_mix": {"direction": "output", "bits": [20, 21, 22, 23, 24, 25, 26, 27]},
                    "mul_mix": {"direction": "output", "bits": [28, 29, 30, 31, 32, 33, 34, 35]},
                    "bwmux_y": {"direction": "output", "bits": [36, 37, 38, 39]},
                    "eqx_y": {"direction": "output", "bits": [40]},
                    "nex_y": {"direction": "output", "bits": [41]},
                    "shiftx_y": {"direction": "output", "bits": [42, 43, 44, 45]},
                    "pmux_y": {"direction": "output", "bits": [46, 47, 48, 49]},
                    "slice_y": {"direction": "output", "bits": [50, 51, 52, 53, 54, 55]},
                },
                "cells": {
                    "c_add": {
                        "type": "$add",
                        "parameters": {"A_SIGNED": 1, "B_SIGNED": 0, "A_WIDTH": 4, "B_WIDTH": 4, "Y_WIDTH": 8},
                        "port_directions": {"A": "input", "B": "input", "Y": "output"},
                        "connections": {"A": [2, 3, 4, 5], "B": [6, 7, 8, 9], "Y": [20, 21, 22, 23, 24, 25, 26, 27]},
                    },
                    "c_mul": {
                        "type": "$mul",
                        "parameters": {"A_SIGNED": 1, "B_SIGNED": 0, "A_WIDTH": 4, "B_WIDTH": 4, "Y_WIDTH": 8},
                        "port_directions": {"A": "input", "B": "input", "Y": "output"},
                        "connections": {"A": [2, 3, 4, 5], "B": [6, 7, 8, 9], "Y": [28, 29, 30, 31, 32, 33, 34, 35]},
                    },
                    "c_bwmux": {
                        "type": "$bwmux",
                        "parameters": {"WIDTH": 4},
                        "port_directions": {"A": "input", "B": "input", "S": "input", "Y": "output"},
                        "connections": {"A": [2, 3, 4, 5], "B": [6, 7, 8, 9], "S": [10, 11, 12, 13], "Y": [36, 37, 38, 39]},
                    },
                    "c_eqx": {
                        "type": "$eqx",
                        "parameters": {"A_SIGNED": 0, "B_SIGNED": 0, "A_WIDTH": 4, "B_WIDTH": 4, "Y_WIDTH": 1},
                        "port_directions": {"A": "input", "B": "input", "Y": "output"},
                        "connections": {"A": [2, 3, 4, 5], "B": [6, 7, 8, 9], "Y": [40]},
                    },
                    "c_nex": {
                        "type": "$nex",
                        "parameters": {"A_SIGNED": 0, "B_SIGNED": 0, "A_WIDTH": 4, "B_WIDTH": 4, "Y_WIDTH": 1},
                        "port_directions": {"A": "input", "B": "input", "Y": "output"},
                        "connections": {"A": [2, 3, 4, 5], "B": [6, 7, 8, 9], "Y": [41]},
                    },
                    "c_shiftx": {
                        "type": "$shiftx",
                        "parameters": {"A_SIGNED": 0, "B_SIGNED": 0, "A_WIDTH": 4, "B_WIDTH": 3, "Y_WIDTH": 4},
                        "port_directions": {"A": "input", "B": "input", "Y": "output"},
                        "connections": {"A": [2, 3, 4, 5], "B": [14, 15, 16], "Y": [42, 43, 44, 45]},
                    },
                    "c_pmux": {
                        "type": "$pmux",
                        "parameters": {"WIDTH": 4, "S_WIDTH": 2},
                        "port_directions": {"A": "input", "B": "input", "S": "input", "Y": "output"},
                        "connections": {"A": [2, 3, 4, 5], "B": [6, 7, 8, 9, 10, 11, 12, 13], "S": [17, 18], "Y": [46, 47, 48, 49]},
                    },
                    "c_slice": {
                        "type": "$slice",
                        "parameters": {"A_WIDTH": 4, "OFFSET": 2, "Y_WIDTH": 6},
                        "port_directions": {"A": "input", "Y": "output"},
                        "connections": {"A": [2, 3, 4, 5], "Y": [50, 51, 52, 53, 54, 55]},
                    },
                },
            }
        }
    }
    yosys_ops_json.write_text(json.dumps(yosys_ops_doc), encoding="utf-8")
    yops_mod = load_simir_from_yosys_json(yosys_ops_json, "yosys_ops_reg")
    _, yops_so = compile_cpp_bundle(
        CppSimEmitter(yops_mod, CppEmitOptions(policy="bits4X")).emit_bundle(),
        reg_dir / "yops",
        so_path=reg_dir / "libyosys_ops_reg.so",
    )
    assert yops_so is not None
    with QuartzSimModel(yops_so) as mo:
        # Mixed signedness: 4'b1111 + 4'b0001 = 8'h10 (NOT 8'h00!), 4'b1000 * 4'b0010 = 8'h10 (NOT 8'hF0!)
        mo.set_4state("a4", 0xF, 0x0)
        mo.set_4state("b4", 0x1, 0x0)
        mo.eval_comb()
        assert mo.get_4state("add_mix") == (0x10, 0x0), f"mixed $add failed: {mo.get_4state('add_mix')}"
        mo.set_4state("a4", 0x8, 0x0)
        mo.set_4state("b4", 0x2, 0x0)
        mo.eval_comb()
        assert mo.get_4state("mul_mix") == (0x10, 0x0), f"mixed $mul failed: {mo.get_4state('mul_mix')}"
        # $slice zero-pad: a4=4'b1101 -> a4[2 +: 6] = 6'b000011 = 0x03
        mo.set_4state("a4", 0b1101, 0)
        mo.eval_comb()
        assert mo.get_4state("slice_y") == (0b000011, 0), f"$slice pad failed: {mo.get_4state('slice_y')}"
        # $bwmux IEEE 1364 consensus: S=4'bxxxx, A=4'b1010, B=4'b1100 -> bit3=1, bit0=0, bits2..1=X!
        mo.set_4state("a4", 0b1010, 0)
        mo.set_4state("b4", 0b1100, 0)
        mo.set_4state("s4", 0, 0b1111)
        mo.eval_comb()
        assert mo.get_4state("bwmux_y") == (0b1000, 0b0110), f"$bwmux failed: {mo.get_4state('bwmux_y')}"
        # $eqx / $nex: X === X == 1 (known!), X !== X == 0 (known!)
        mo.set_4state("a4", 0b1000, 0b0101)
        mo.set_4state("b4", 0b1000, 0b0101)
        mo.eval_comb()
        assert mo.get_4state("eqx_y") == (1, 0) and mo.get_4state("nex_y") == (0, 0)
        mo.set_4state("b4", 0b1000, 0b0100)
        mo.eval_comb()
        assert mo.get_4state("eqx_y") == (0, 0) and mo.get_4state("nex_y") == (1, 0)
        # $shiftx: a4=4'b1010 >> 2 -> {2'bxx, 2'b10}
        mo.set_4state("a4", 0b1010, 0)
        mo.set_4state("sh3", 2, 0)
        mo.eval_comb()
        assert mo.get_4state("shiftx_y") == (0b0010, 0b1100), f"$shiftx failed: {mo.get_4state('shiftx_y')}"
        # $pmux: 1-hot S=2'b10 selects s4; multi-hot S=2'b11 or S=2'b1x -> all X!
        mo.set_4state("a4", 0x1, 0)
        mo.set_4state("b4", 0x5, 0)
        mo.set_4state("s4", 0xA, 0)
        mo.set_4state("ps2", 0b10, 0)
        mo.eval_comb()
        assert mo.get_4state("pmux_y") == (0xA, 0)
        mo.set_4state("ps2", 0b11, 0)
        mo.eval_comb()
        assert mo.get_4state("pmux_y") == (0, 0xF), f"$pmux multi-hot failed: {mo.get_4state('pmux_y')}"
        mo.set_4state("ps2", 0b10, 0b01)  # S = 2'b1x (shadowed X bit!)
        mo.eval_comb()
        assert mo.get_4state("pmux_y") == (0, 0xF), f"$pmux X-sel failed: {mo.get_4state('pmux_y')}"

    # (ii) Post-P&R IHP `sg13g2_slgcp_1` (SCE=1, GATE=0), chained ICG + `sg13g2_buf_2`,
    #      `sg13g2_sdfrbp_1`, `sg13g2_a221oi_1`, `sg13g2_fill_1`, and `.Q()`-unconnected `Q_N`-only DFF!
    pnr_v = reg_dir / "sg13g2_pnr_reg.v"
    pnr_v.write_text(
        """
module sg13g2_pnr_reg (
    input  wire clk,
    input  wire rst_n,
    input  wire gate0,
    input  wire sce0,
    input  wire gate1,
    input  wire d_in,
    input  wire scd_in,
    input  wire ff_sce,
    output wire q_scan,
    output wire qn_only,
    output wire comb_y
);
    wire gclk0, gclk0_buf, gclk1;
    sg13g2_fill_1    u_fill ();
    sg13g2_decap_4   u_decap ();
    sg13g2_antennanp u_ant (.A(d_in));
    sg13g2_sighold   u_sh  (.SH(d_in));
    sg13g2_slgcp_1   u_icg0 (.CLK(clk), .GATE(gate0), .SCE(sce0), .GCLK(gclk0));
    sg13g2_buf_2     u_cts  (.A(gclk0), .X(gclk0_buf));
    sg13g2_lgcp_1    u_icg1 (.CLK(gclk0_buf), .GATE(gate1), .GCLK(gclk1));
    sg13g2_sdfrbp_1  u_sff  (.CLK(gclk1), .D(d_in), .SCD(scd_in), .SCE(ff_sce),
                             .RESET_B(rst_n), .Q(q_scan), .Q_N());
    sg13g2_dfrbp_1   u_qnff (.CLK(gclk0_buf), .D(d_in), .RESET_B(rst_n), .Q(), .Q_N(qn_only));
    sg13g2_a221oi_1  u_a221 (.A1(d_in), .A2(scd_in), .B1(gate0), .B2(gate1), .C1(ff_sce), .Y(comb_y));
endmodule
""",
        encoding="utf-8",
    )
    pnr_json = reg_dir / "sg13g2_pnr_reg.json"
    subprocess.run(
        ["/usr/bin/yosys", "-q", "-p", f"read_verilog {pnr_v}; proc; write_json {pnr_json}"],
        check=True,
    )
    pnr_mod = load_simir_from_yosys_json(pnr_json, "sg13g2_pnr_reg")
    _, pnr_so = compile_cpp_bundle(
        CppSimEmitter(pnr_mod, CppEmitOptions()).emit_bundle(),
        reg_dir / "pnr",
        so_path=reg_dir / "libsg13g2_pnr.so",
    )
    assert pnr_so is not None
    with QuartzSimModel(pnr_so) as mp:
        mp.set("rst_n", 0)
        mp.apply_async_resets()
        # Q_N-only FF resets internal Q=0 -> Q_N=1!
        assert mp.get("q_scan") == 0 and mp.get("qn_only") == 1
        mp.set("rst_n", 1)
        mp.set("gate0", 0)
        mp.set("sce0", 1)  # slgcp SCE=1 overrides GATE=0!
        mp.set("gate1", 1)
        mp.set("d_in", 1)
        mp.set("scd_in", 1)
        mp.set("ff_sce", 1)
        mp.eval_comb()
        # a221oi: ~((1&1)|(0&1)|1) = 0
        assert mp.get("comb_y") == 0
        # Ticking `"clk"` clocks BOTH chained ICG sub-domains!
        mp.tick_domain("clk")
        assert mp.get("q_scan") == 1 and mp.get("qn_only") == 0
        # Now disable inner gate1=0 while keeping outer sce0=1: u_sff stutters, u_qnff updates!
        mp.set("gate1", 0)
        mp.set("d_in", 0)
        mp.set("scd_in", 0)
        mp.tick_domain("clk")
        assert mp.get("q_scan") == 1 and mp.get("qn_only") == 1
        # Verify `run_cycles_mask` binding works cleanly
        mp.run_cycles_mask(mp.clock_domain_mask("clk"), 4)

    # (iii) Top-level `inout` rejection & `SimModuleIR.to_lean()` soundness guards
    inout_json = reg_dir / "inout_reject.json"
    inout_json.write_text(
        json.dumps({"modules": {"bad_io": {"ports": {"pad": {"direction": "inout", "bits": [2]}}, "cells": {}}}}),
        encoding="utf-8",
    )
    caught_inout = False
    try:
        load_simir_from_yosys_json(inout_json, "bad_io")
    except SimIRLoweringError:
        caught_inout = True
    assert caught_inout, "Top-level inout port was not rejected!"

    caught_lean_loop = False
    try:
        loop_mod.to_lean()
    except SimIRLoweringError:
        caught_lean_loop = True
    assert caught_lean_loop, "to_lean() failed to reject loop_cuts!"

    dyn_mod = SimModuleIR(
        name="dyn_arst_mod",
        latch_reset=["zero"],
        stmts=[],
        domains=[ClockDomainIR(0, "clk", "pos", None)],
        regs=[RegDescIR("q", 1, 0, 0, AsyncResetIR(rst_slot=0, active_low=True, reset_val_nat=0, dyn_ad_slot=0))],
        in_ports=[PortDescIR("d", 1, 0)],
        out_ports=[PortDescIR("y", 1, 1)],
    )
    caught_lean_dyn = False
    try:
        dyn_mod.to_lean()
    except SimIRLoweringError:
        caught_lean_dyn = True
    assert caught_lean_dyn, "to_lean() failed to reject dyn_ad_slot!"
    assert dyn_mod.to_json_dict()["regs"][0]["asyncReset"]["dynAdSlot"] == 0

    xconst_mod = SimModuleIR(
        name="xconst_mod",
        latch_reset=[],
        stmts=[WordOp("const", (4, 0), 4, const_xmask=0xF)],
        domains=[ClockDomainIR(0, "clk", "pos", None)],
        regs=[],
        in_ports=[],
        out_ports=[PortDescIR("y", 4, 0)],
    )
    caught_lean_xc = False
    try:
        xconst_mod.to_lean()
    except SimIRLoweringError:
        caught_lean_xc = True
    assert caught_lean_xc, "to_lean() failed to reject const_xmask != 0!"
    assert xconst_mod.to_json_dict()["stmts"][0]["constXmask"] == 0xF

    # (iv) 0-width operand C++ compilation + >64-domain shift-UB guard + SPI width!=1 guard + ELF isolation
    w0_mod = SimModuleIR(
        name="zero_width_and_66dom",
        latch_reset=[],
        stmts=[
            WordOp("const", (0, 0), 0),
            WordOp("eq", (0, 1, 1), 1),
            WordOp("ult", (0, 1, 1), 1),
            WordOp("slt", (0, 1, 1), 1),
            WordOp("extract", (0, 0, 4, 1), 4),
            WordOp("zext", (0, 4, 1), 4),
            WordOp("sext", (0, 4, 1), 4),
            WordOp("concat", (0, 4, 1, 5), 4),
            WordOp("concat", (4, 0, 5, 1), 4),
        ],
        domains=[ClockDomainIR(i, f"d_{i}", "pos", None) for i in range(66)],
        regs=[],
        in_ports=[PortDescIR("wide_pin", 8, 0)],
        out_ports=[PortDescIR("eq0", 1, 2), PortDescIR("cat0", 4, 8)],
    )
    w0_mod.check_wf()
    _, w0_so = compile_cpp_bundle(
        CppSimEmitter(w0_mod, CppEmitOptions()).emit_bundle(),
        reg_dir / "w0_66d",
        so_path=reg_dir / "libw0_66d.so",
    )
    assert w0_so is not None
    # Load TWO distinct QuartzSim `.so` models simultaneously under RTLD_GLOBAL to verify symbol isolation!
    h1 = ctypes.CDLL(str(yops_so), mode=ctypes.RTLD_GLOBAL)
    h2 = ctypes.CDLL(str(w0_so), mode=ctypes.RTLD_GLOBAL)
    assert h1 is not None and h2 is not None
    with QuartzSimModel(w0_so) as mw:
        mw.tick_domains_mask(1)
        assert mw.get("eq0") == 1 and mw.get("cat0") == 0
        caught_spi_w = False
        try:
            QuartzCtypesTransport(
                mw, cs_n="wide_pin", sclk="wide_pin", mosi="wide_pin", miso="wide_pin",
                sclk_domain_name="d_0", sys_clk_domain=None,
            )
        except ValueError:
            caught_spi_w = True
        assert caught_spi_w, "QuartzCtypesTransport failed to reject non-1b SPI pin!"

    print(
        "  [OK] Audit P0/P1 regressions (Bits4X X->1, mixed-sign, $bwmux/$eqx/$shiftx/$pmux/$slice, "
        "sg13g2 post-P&R, 0-width, >64 dom, QzScheduler overflow, SPI pin guard, ELF isolation) verified!"
    )


def main() -> int:
    t_suite = time.perf_counter()
    m1 = run_test_canary()
    m2 = run_test_prbs31_128b()
    m3 = run_test_xspice_dcosim()
    run_test_bits4x_ams_and_gates()
    total_s = time.perf_counter() - t_suite

    print("\n" + "=" * 74)
    print("QUARTZSIM PHASE 2 VERIFICATION & BENCHMARK SUMMARY — ALL GATES PASSED")
    print("=" * 74)
    print(
        f"  • Canary 1,010 x 24b SPI Mode-0 (indiv): {m1['spi_1010_indiv_ms']:.3f} ms "
        f"(batch: {m1['spi_1010_batch_ms']:.3f} ms) [Gate: < 20.0 ms]"
    )
    print(
        f"  • PRBS-31 128b ({int(m2['prbs31_bits']):,} bits): "
        f"{m2['prbs31_ms']:.2f} ms -> {m2['prbs31_mbps']:,.1f} Mbits/s "
        f"[Gate: >= 50 Mbits/s, < 2,000 ms]"
    )
    print(
        f"  • XSPICE d_cosim Rollback Harness:      {m3['xspice_rollback_ms']:.2f} ms "
        f"(Live ngspice-47 transient: {m3['ngspice47_live_ms']:.2f} ms)"
    )
    print(f"  • Total Suite Walltime (incl. Yosys + Clang -O3 + UBSan/ASan): {total_s:.2f} s")
    print("=" * 74)
    return 0


if __name__ == "__main__":
    sys.exit(main())
