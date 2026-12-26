#!/usr/bin/env python3
"""Build & verify complete bootable RV32IMAC `ESP32-C5` (`chip_id = 0x0017`) flash artifacts:
  1. `build/c5_2nd_stage_bootloader.{elf,bin}` (@ flash `0x2000`, SRAM `0x4085_0000..0x4085_7FFF`)
  2. `build/partition_table.bin`               (@ flash `0x8000`, `3,072 B`, `0x50AA` + `0xEBEB` MD5)
  3. `build/c5_companion_firmware.{elf,bin}` & `build/c5_companion_b2_ttink.{elf,bin}` (`-DC5_TARGET_BOARD=2` Board 2)
  4. `build/c5_companion_b1_baoink.{elf,bin}`  (`-DC5_TARGET_BOARD=1` Board 1)
  5. `build/flash_args`, `build/flash_args.json` (B2) & `build/flash_args_b1`, `build/flash_args_b1.json` (B1)
  6. Independent `esp_image_verify` + partition-MD5 + SRAM/flash non-overlap + negative tamper tests
  7. `21/21` Host C AddressSanitizer + UndefinedBehaviorSanitizer verification suites (`0` warnings)."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
FW_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(FW_DIR))

from pack_esp32c5_image import (  # noqa: E402
    ESP32C5_APP_SRAM_HIGH,
    ESP32C5_APP_SRAM_LOW,
    esp_image_verify,
    package_and_verify_all,
    verify_partition_table,
)

BIN_DIR = FW_DIR.parent.parent / "bin"
BUILD_DIR = FW_DIR / "build"
REF_DOC = FW_DIR.parent.parent / "docs" / "datasheets" / "esp32c5_soc_reg_reference.md"

CLANG = str(BIN_DIR / "clang")
LLD = str(BIN_DIR / "ld.lld")
LLVM_SIZE = str(BIN_DIR / "llvm-size")
LLVM_NM = (
    str(BIN_DIR / "llvm-nm")
    if (BIN_DIR / "llvm-nm").exists()
    else ("/usr/lib/llvm-21/bin/llvm-nm" if Path("/usr/lib/llvm-21/bin/llvm-nm").exists() else "nm")
)

STRICT_WARN_FLAGS = [
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wconversion",
    "-Wsign-conversion",
    "-Wshadow",
    "-Wmissing-prototypes",
]

RV32_CFLAGS = [
    "--target=riscv32",
    "-march=rv32imac",
    "-mabi=ilp32",
    "-Os",
    *STRICT_WARN_FLAGS,
    "-ffreestanding",
    "-nostdlib",
    "-fno-builtin",
    "-ffunction-sections",
    "-fdata-sections",
    f"-I{FW_DIR}",
]


def run_checked(cmd: list[str]) -> tuple[str, int]:
    res = subprocess.run(cmd, cwd=str(FW_DIR), capture_output=True, text=True)
    if res.returncode != 0:
        sys.stderr.write(f"CMD FAILED: {' '.join(cmd)}\n{res.stdout}\n{res.stderr}\n")
        sys.exit(res.returncode)
    warns = sum(1 for ln in (res.stderr or "").splitlines() if "warning:" in ln.lower())
    return res.stdout, warns


def parse_llvm_size_berkeley(text: str) -> dict[str, dict[str, int]]:
    rows = {}
    for line in text.strip().splitlines()[1:]:
        parts = line.split()
        if len(parts) >= 6:
            rows[os.path.basename(parts[5])] = {
                "text": int(parts[0]),
                "data": int(parts[1]),
                "bss": int(parts[2]),
                "dec": int(parts[3]),
            }
    return rows


def parse_llvm_size_sysv(text: str) -> dict[str, dict[str, int | str]]:
    sections: dict[str, dict[str, int | str]] = {}
    for line in text.strip().splitlines():
        m = re.match(r"^(\.\S+)\s+(\d+)\s+(\d+)$", line.strip())
        if m:
            sz = int(m.group(2))
            vma = int(m.group(3))
            sections[m.group(1)] = {
                "size_bytes": sz,
                "vma_start_hex": f"0x{vma:08X}",
                "vma_end_hex": f"0x{(vma + sz):08X}",
            }
    return sections


def extract_c5_public_functions() -> list[str]:
    raw_lines = []
    skip_host_only = False
    for ln in (FW_DIR / "c5_tt_boot_mux.h").read_text(encoding="utf-8").splitlines():
        s = ln.strip()
        if s.startswith("#if !defined(__riscv)"):
            skip_host_only = True
            continue
        if skip_host_only and s.startswith("#endif"):
            skip_host_only = False
            continue
        if skip_host_only or s.startswith("#"):
            continue
        raw_lines.append(ln)
    txt = "\n".join(raw_lines)
    txt = re.sub(r"/\*.*?\*/", "", txt, flags=re.S)
    txt = re.sub(r"//[^\n]*", "", txt)
    txt = re.sub(r'extern\s+"C"\s*\{', "", txt)
    out = []
    depth = 0
    for ch in txt:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
        elif depth == 0:
            out.append(ch)
    funcs = []
    seen = set()
    for stmt in "".join(out).split(";"):
        s = " ".join(stmt.strip().split())
        if not s or s.startswith("typedef") or s.startswith("extern const"):
            continue
        m = re.search(r"\b(c5_[A-Za-z0-9_]+)\s*\(", s)
        if m and m.group(1) not in seen:
            seen.add(m.group(1))
            funcs.append(m.group(1))
    return funcs


def parse_header_macro_u32(hdr_text: str, macro_name: str) -> int:
    m = re.search(rf"#define\s+{re.escape(macro_name)}\s+(0x[0-9A-Fa-f]+)u?", hdr_text)
    assert m, f"Macro {macro_name} not found in c5_tt_boot_mux.h"
    return int(m.group(1), 16)


def run_negative_image_tamper_checks(app_bin_path: Path, part_bin_path: Path) -> bool:
    """Prove `esp_image_verify` & `verify_partition_table` reject tampered magic/chip_id/XOR/SHA/MD5."""
    app_orig = app_bin_path.read_bytes()
    part_orig = part_bin_path.read_bytes()

    with tempfile.TemporaryDirectory() as td:
        tmp_app = Path(td) / "tampered_app.bin"
        tmp_part = Path(td) / "tampered_part.bin"

        # 1. Wrong chip_id (e.g. ESP32-C6 0x000D instead of ESP32-C5 0x0017) -> must fail
        bad_chip = bytearray(app_orig)
        bad_chip[12] = 0x0D
        bad_chip[-32:] = hashlib.sha256(bytes(bad_chip[:-32])).digest()
        tmp_app.write_bytes(bytes(bad_chip))
        try:
            esp_image_verify(tmp_app, ESP32C5_APP_SRAM_LOW, ESP32C5_APP_SRAM_HIGH)
            raise RuntimeError("Verifier failed to reject wrong chip_id!")
        except AssertionError:
            pass

        # 2. 1-bit payload corruption with recomputed SHA-256 -> must fail 0xEF XOR checksum!
        bad_xor = bytearray(app_orig)
        bad_xor[36] ^= 0x01
        bad_xor[-32:] = hashlib.sha256(bytes(bad_xor[:-32])).digest()
        tmp_app.write_bytes(bytes(bad_xor))
        try:
            esp_image_verify(tmp_app, ESP32C5_APP_SRAM_LOW, ESP32C5_APP_SRAM_HIGH)
            raise RuntimeError("Verifier failed to reject corrupted 0xEF XOR checksum!")
        except AssertionError:
            pass

        # 3. 1-bit SHA-256 digest corruption -> must fail SHA-256 check!
        bad_sha = bytearray(app_orig)
        bad_sha[-1] ^= 0x80
        tmp_app.write_bytes(bytes(bad_sha))
        try:
            esp_image_verify(tmp_app, ESP32C5_APP_SRAM_LOW, ESP32C5_APP_SRAM_HIGH)
            raise RuntimeError("Verifier failed to reject corrupted SHA-256 digest!")
        except AssertionError:
            pass

        # 4. 1-bit partition entry tamper -> must fail 0xEBEB MD5 verification!
        bad_part = bytearray(part_orig)
        bad_part[8] ^= 0x10
        tmp_part.write_bytes(bytes(bad_part))
        try:
            verify_partition_table(tmp_part)
            raise RuntimeError("Partition verifier failed to reject tampered partition MD5!")
        except AssertionError:
            pass

    return True


def main() -> None:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    assert REF_DOC.exists() and REF_DOC.stat().st_size > 4000, (
        f"Missing archived ESP32-C5 SoC register reference: {REF_DOC}"
    )
    ref_doc_txt = REF_DOC.read_text(encoding="utf-8")
    m_pin_sha = re.search(r"Pinned Immutable Upstream Commit SHA:\*\*\s+`([0-9a-f]{40})`", ref_doc_txt)
    assert m_pin_sha and "raw.githubusercontent.com/espressif/esp-idf/master/" not in ref_doc_txt, (
        "esp32c5_soc_reg_reference.md must pin an immutable 40-char esp-idf commit SHA with zero moving /master/ URLs!"
    )
    pinned_espidf_sha = m_pin_sha.group(1)
    warnings_total = 0

    # 1. Cross-compile 2nd-stage RV32IMAC bootloader (`c5_2nd_stage_bootloader.elf` @ 0x40850000)
    bl_crt0_o = str(BUILD_DIR / "c5_bootloader_crt0.o")
    bl_main_o = str(BUILD_DIR / "c5_bootloader_2nd_stage.o")
    bl_elf_path = str(BUILD_DIR / "c5_2nd_stage_bootloader.elf")

    _, w = run_checked([
        CLANG, "--target=riscv32", "-march=rv32imac", "-mabi=ilp32",
        "-Wall", "-Wextra", "-Werror",
        "-c", str(FW_DIR / "c5_bootloader_crt0.S"), "-o", bl_crt0_o,
    ])
    warnings_total += w

    _, w = run_checked([
        CLANG, *RV32_CFLAGS,
        "-c", str(FW_DIR / "c5_bootloader_2nd_stage.c"), "-o", bl_main_o,
    ])
    warnings_total += w

    _, w = run_checked([
        LLD, "-m", "elf32lriscv", "--gc-sections",
        "-T", str(FW_DIR / "c5_bootloader_2nd_stage.ld"),
        bl_crt0_o, bl_main_o,
        "-o", bl_elf_path,
    ])
    warnings_total += w

    # 2. Cross-compile deterministic per-board RV32IMAC companion apps (-DC5_TARGET_BOARD=2 & -DC5_TARGET_BOARD=1)
    crt0_o = str(BUILD_DIR / "c5_crt0.o")
    mux_o = str(BUILD_DIR / "c5_tt_boot_mux.o")
    radio_o = str(BUILD_DIR / "c5_hal_espidf_radio.o")
    app_o = str(BUILD_DIR / "c5_app_main.o")
    app_b1_o = str(BUILD_DIR / "c5_app_main_b1.o")
    elf_path = str(BUILD_DIR / "c5_companion_firmware.elf")
    elf_b2_path = str(BUILD_DIR / "c5_companion_b2_ttink.elf")
    elf_b1_path = str(BUILD_DIR / "c5_companion_b1_baoink.elf")
    bin_path = str(BUILD_DIR / "c5_companion_firmware.bin")
    bin_b2_path = str(BUILD_DIR / "c5_companion_b2_ttink.bin")
    bin_b1_path = str(BUILD_DIR / "c5_companion_b1_baoink.bin")
    bl_bin_path = str(BUILD_DIR / "c5_2nd_stage_bootloader.bin")
    part_bin_path = str(BUILD_DIR / "partition_table.bin")

    _, w = run_checked([
        CLANG, "--target=riscv32", "-march=rv32imac", "-mabi=ilp32",
        "-Wall", "-Wextra", "-Werror",
        "-c", str(FW_DIR / "c5_crt0.S"), "-o", crt0_o,
    ])
    warnings_total += w

    _, w = run_checked([CLANG, *RV32_CFLAGS, "-c", str(FW_DIR / "c5_tt_boot_mux.c"), "-o", mux_o])
    warnings_total += w

    _, w = run_checked([CLANG, *RV32_CFLAGS, "-c", str(FW_DIR / "c5_hal_espidf_radio.c"), "-o", radio_o])
    warnings_total += w

    _, w = run_checked([
        CLANG, *RV32_CFLAGS, "-DC5_TARGET_BOARD=2",
        "-c", str(FW_DIR / "c5_app_main.c"), "-o", app_o,
    ])
    warnings_total += w

    _, w = run_checked([
        CLANG, *RV32_CFLAGS, "-DC5_TARGET_BOARD=1",
        "-c", str(FW_DIR / "c5_app_main.c"), "-o", app_b1_o,
    ])
    warnings_total += w

    _, w = run_checked([
        LLD, "-m", "elf32lriscv", "--gc-sections",
        "-T", str(FW_DIR / "c5_companion.ld"),
        crt0_o, mux_o, radio_o, app_o,
        "-o", elf_path,
    ])
    warnings_total += w
    Path(elf_b2_path).write_bytes(Path(elf_path).read_bytes())

    _, w = run_checked([
        LLD, "-m", "elf32lriscv", "--gc-sections",
        "-T", str(FW_DIR / "c5_companion.ld"),
        crt0_o, mux_o, radio_o, app_b1_o,
        "-o", elf_b1_path,
    ])
    warnings_total += w

    # 3. Package & independently verify ESP32-C5 (chip_id=0x0017) bootable images (B2 + B1) + partition table
    pkg_report = package_and_verify_all(
        Path(bl_elf_path), Path(elf_path), BUILD_DIR, app_b1_elf=Path(elf_b1_path)
    )
    tamper_checks_ok = (
        run_negative_image_tamper_checks(Path(bin_path), Path(part_bin_path))
        and run_negative_image_tamper_checks(Path(bin_b1_path), Path(part_bin_path))
    )

    sz_berk_txt, _ = run_checked([
        LLVM_SIZE, elf_path, elf_b1_path, bl_elf_path, mux_o, radio_o, app_o, app_b1_o,
    ])
    size_berk = parse_llvm_size_berkeley(sz_berk_txt)
    sz_sysv_txt, _ = run_checked([LLVM_SIZE, "-A", elf_path])
    size_sysv = parse_llvm_size_sysv(sz_sysv_txt)

    bin_bytes = Path(bin_path).read_bytes()
    bin_b2_bytes = Path(bin_b2_path).read_bytes()
    assert bin_bytes == bin_b2_bytes, "c5_companion_firmware.bin and c5_companion_b2_ttink.bin must match!"
    bin_sha256 = hashlib.sha256(bin_bytes).hexdigest()
    elf_sha256 = hashlib.sha256(Path(elf_path).read_bytes()).hexdigest()
    bin_b1_bytes = Path(bin_b1_path).read_bytes()
    bin_b1_sha256 = hashlib.sha256(bin_b1_bytes).hexdigest()
    elf_b1_sha256 = hashlib.sha256(Path(elf_b1_path).read_bytes()).hexdigest()
    bl_elf_sha256 = hashlib.sha256(Path(bl_elf_path).read_bytes()).hexdigest()
    bl_bin_bytes = Path(bl_bin_path).read_bytes()
    bl_bin_sha256 = hashlib.sha256(bl_bin_bytes).hexdigest()
    part_bin_bytes = Path(part_bin_path).read_bytes()
    part_bin_sha256 = hashlib.sha256(part_bin_bytes).hexdigest()
    obj_sha256 = hashlib.sha256(Path(mux_o).read_bytes()).hexdigest()

    # Dynamically parse ELF symbols via llvm-nm on objects and linked ELFs
    nm_obj_txt, _ = run_checked([LLVM_NM, "--defined-only", mux_o, radio_o, app_o, app_b1_o])
    nm_elf_txt, _ = run_checked([LLVM_NM, "--defined-only", elf_path])
    nm_b1_elf_txt, _ = run_checked([LLVM_NM, "--defined-only", elf_b1_path])
    obj_syms = {
        parts[2]
        for line in nm_obj_txt.splitlines()
        if len(parts := line.strip().split()) >= 3
    }
    elf_syms = {
        parts[2]: int(parts[0], 16)
        for line in nm_elf_txt.splitlines()
        if len(parts := line.strip().split()) >= 3
    }
    elf_b1_syms = {
        parts[2]: int(parts[0], 16)
        for line in nm_b1_elf_txt.splitlines()
        if len(parts := line.strip().split()) >= 3
    }
    assert "detect_board2_ext_32k_fout_on_gpio0" not in obj_syms, (
        "Forbidden cold-boot GPIO0 FOUT auto-detector symbol still present!"
    )

    pub_funcs = extract_c5_public_functions()
    assert len(pub_funcs) >= 31, f"Expected >= 31 public C5 functions, got {len(pub_funcs)}"
    missing_in_obj = [fn for fn in pub_funcs if fn not in obj_syms]
    assert not missing_in_obj, f"Missing public C5 functions in compiled objects: {missing_in_obj}"
    assert (
        "_c5_start" in elf_syms
        and elf_syms["_c5_start"] == 0x40800000
        and "c5_app_main" in elf_syms
        and "c5_wdt_early_init" in elf_syms
        and "c5_wdt_feed" in elf_syms
        and "c5_systimer_init" in elf_syms
        and "c5_b2_lp_clk_poll_promote_osc_slow" in elf_syms
        and "c5_wake_tt_pulse" in elf_syms
        and "c5_sd_bus_acquire_c5" in elf_syms
        and "_c5_start" in elf_b1_syms
        and elf_b1_syms["_c5_start"] == 0x40800000
        and "c5_app_main" in elf_b1_syms
        and "c5_b1_xtal32k_start_nonblocking" in elf_b1_syms
        and "c5_b1_xtal32k_poll_promote" in elf_b1_syms
        and "c5_esp_hosted_slave_rx_req" in elf_b1_syms
    ), "Linked B2/B1 companion ELFs missing core SRAM startup/WDT/SYSTIMER/LP_CLKRST/Board-1/Board-2 symbols!"

    # 4. Build and run Host C ASan + UBSan verification suite (21/21 suites!)
    test_bin = str(BUILD_DIR / "test_c5_tt_boot_mux")
    _, w = run_checked([
        "clang", "-O2", "-g", *STRICT_WARN_FLAGS, "-DC5_TARGET_BOARD=2",
        "-fsanitize=address,undefined", f"-I{FW_DIR}",
        str(FW_DIR / "c5_tt_boot_mux.c"),
        str(FW_DIR / "c5_hal_espidf_radio.c"),
        str(FW_DIR / "c5_app_main.c"),
        str(FW_DIR / "test_c5_tt_boot_mux.c"),
        "-o", test_bin,
    ])
    warnings_total += w

    test_out, _ = run_checked([test_bin])
    passed_cases = re.findall(r"\[PASS\]\s+(\S+)", test_out)
    passed_set = set(passed_cases)
    m_sum = re.search(r"Summary:\s+(\d+)\s+passed,\s+(\d+)\s+failed", test_out)
    assert m_sum and int(m_sum.group(1)) == 21 and int(m_sum.group(2)) == 0, (
        f"ESP32-C5 host tests failed (expected 21/21):\n{test_out}"
    )

    hdr_text = (FW_DIR / "c5_tt_boot_mux.h").read_text(encoding="utf-8")
    arena_base = parse_header_macro_u32(hdr_text, "C5_TT_PSRAM_BOOK_ARENA_BASE")
    arena_size = parse_header_macro_u32(hdr_text, "C5_TT_PSRAM_BOOK_ARENA_SIZE")
    arena_ceiling = arena_base + arena_size
    assert arena_base == 0x00440000 and arena_size == 0x001C0000 and arena_ceiling == 0x00600000, (
        f"Unexpected PSRAM book arena bounds: base=0x{arena_base:08X} size=0x{arena_size:08X} ceiling=0x{arena_ceiling:08X}"
    )

    dynamic_coverage = {
        "rev_k_esp32_c5hf4_pin_contract_1to1_and_zero_jtag_touch": "test_01_rev_k_pin_contract_and_unified_crc16" in passed_set,
        "q_sel_rst_gpio23_active_high_inverter_and_gpio6_sel_inc": "test_02_cold_boot_q_sel_rst_and_sn74lvc74_ttlatch" in passed_set,
        "rev_k_sn74lvc74abqar_dual_dff_gpio24_25_26_shared_sys_rst_n": "test_02_cold_boot_q_sel_rst_and_sn74lvc74_ttlatch" in passed_set,
        "rev_k_single_master_i2c0_zero_c5_i2c_contention_and_tps22919_0p1ua_off": "test_04_single_master_i2c0_and_zero_ua_shutdown" in passed_set,
        "exact_n_sel_inc_pulses_0_to_1023": "test_02_cold_boot_q_sel_rst_and_sn74lvc74_ttlatch" in passed_set,
        "s4_vuln1_post_ena_rst_hold_ge_4_and_8_cycles_48mhz": "test_02_cold_boot_q_sel_rst_and_sn74lvc74_ttlatch" in passed_set,
        "s4_vuln1_negative_reject_1_2_3_cycles": "test_03_s4_vuln1_negative_reject_and_safe_deselect" in passed_set,
        "s4_vuln1_hot_reselect_and_safe_deselect": "test_03_s4_vuln1_negative_reject_and_safe_deselect" in passed_set,
        "unified_1mbps_uart0_48mhz_xtal_and_0xaa_handshake": "test_02_cold_boot_q_sel_rst_and_sn74lvc74_ttlatch" in passed_set,
        "unified_0x8408_reflected_crc16_matches_ttihp27a_clmul": "test_01_rev_k_pin_contract_and_unified_crc16" in passed_set,
        "wifi6_5ghz_sta_ble5_sync_fsm_and_auto_poweroff": "test_06_wifi6_ble5_sync_fsm_and_auto_poweroff" in passed_set,
        "usb_serial_jtag_console_command_handler": "test_07_usb_serial_jtag_console_commands" in passed_set,
        "c5_cmd_book_burst256_psram_4p5x_speedup_and_legacy56_compat": "test_08_book_burst256_streaming_and_4p5x_speedup" in passed_set,
        "c5_burst256_crc_corrupt_nak_retry_and_seq_idempotency_dedup": "test_09_burst256_crc_corrupt_nak_retry_and_seq_dedup" in passed_set,
        "c5_cmd_set_fl_dual_cool_warm_u_fl_mux_and_qdacpwm10_handoff": "test_10_dual_channel_cool_warm_frontlight_mux_handoff" in passed_set,
        "r1_m19_esp32c5_ledc_25khz_10bit_gamma_pwm_duties_0_to_1023": "test_11_ledc_10bit_gamma_pwm_and_psram_arena_bounds" in passed_set,
        "s2_opt9_dedicated_1p75mib_psram_book_arena_bounds_0x00440000_to_0x00600000": "test_11_ledc_10bit_gamma_pwm_and_psram_arena_bounds" in passed_set,
        "r1_m20_esp_hosted_12b_spi_slave_if_priv_0x10_0x20_rpc_responder": "test_12_esp_hosted_if_priv_c5_slave_rpc_responder" in passed_set,
        "new2_book_burst256_unsigned_underflow_attack_rejected_zero_writes": "test_13_new2_underflow_guard_2phase_spi_and_bm_ledc_mmio" in passed_set,
        "new7_split_transaction_2phase_esp_hosted_spi2_slave_handshake_data_ready": "test_13_new2_underflow_guard_2phase_spi_and_bm_ledc_mmio" in passed_set,
        "new8_baremetal_ledc_pcr_gpio_matrix_para_up_duty_start_verified": "test_13_new2_underflow_guard_2phase_spi_and_bm_ledc_mmio" in passed_set,
        "r1_m20_r2j_m1_baremetal_fail_closed_no_radio_zero_fake_ip_zero_placeholder_books": "test_14_baremetal_fail_closed_no_radio" in passed_set,
        "r1_h14_r1_l24_esp32c5_official_reg_map_and_timg0_timg1_lpwdt_swd_watchdog": "test_15_esp32c5_official_reg_map_and_hw_wdt" in passed_set,
        "k6_c5_uart0_cts_gpio7_hardware_flow_control_stall_resume_zero_overruns": "test_16_rev_k_uart0_cts_flow_control_stall_resume_and_timeout" in passed_set,
        "k2_k3_k6_c5_wake_tt_n_gpio15_active_low_wake_and_lp_clkrst_0x600b0400_32k": "test_17_rev_k_wake_tt_n_pcal6416a_1g74_and_lp_clkrst_32k" in passed_set,
        "rev_k_non_overlapping_gpio25_26_u_ttlatch_vs_sd_bus_sel_c5_protocol": "test_18_rev_k_non_overlapping_gpio25_26_ttlatch_vs_sd_bus_sel" in passed_set,
        "r1r8_h2_r2k8_h1_board2_cold_boot_static_fout_1s_retry_and_deferred_osc_slow": "test_19_board2_cold_boot_static_fout_1s_retry_and_deferred_osc_slow" in passed_set,
        "r1r8_h3_r1r8_l3_uart0_reg_update_pcr_sclk_systimer_16m_and_board1_xtal32k_pmu": "test_20_uart0_reg_update_pcr_sclk_systimer_16m_and_board1_xtal32k_pmu" in passed_set,
        "r2k8b_m1_r1r8b_l5_board2_autonomous_idle_auto_off_5000ms_and_boot_retry_backoff": "test_21_board2_autonomous_idle_auto_off_5000ms_and_boot_retry_backoff" in passed_set,
        "r1_h14_r2j_m1_bootable_0xe9_chip_0x0017_2nd_stage_bl_partition_table_and_factory_app": (
            pkg_report["bootloader_2nd_stage"]["valid"]
            and pkg_report["partition_table"]["valid"]
            and pkg_report["factory_app"]["valid"]
            and pkg_report["factory_app_b2_ttink"]["valid"]
            and pkg_report["factory_app_b1_baoink"]["valid"]
            and pkg_report["sram_and_flash_isolation"]["non_overlapping"]
            and pkg_report["sram_and_flash_isolation_b1"]["non_overlapping"]
            and tamper_checks_ok
        ),
        "linked_freestanding_rv32imac_c5_companion_firmware_elf_and_bin": (
            len(bin_bytes) > 0
            and bin_bytes[0] == 0xE9
            and "_c5_start" in elf_syms
            and "c5_app_main" in elf_syms
            and len(missing_in_obj) == 0
        ),
    }
    assert warnings_total == 0 and all(dynamic_coverage.values()), (
        f"Verification failure (warnings={warnings_total}): {dynamic_coverage}"
    )

    linked_pub_syms = [fn for fn in pub_funcs if fn in elf_syms]
    report = {
        "project": "TTInk-X4P / BaoInk-X4P Rev K Bootable ESP32-C5HF4 Companion Firmware (0xE9 chip_id=0x0017 + LP_CLKRST 32k + CTS# + WAKE_TT# + Single-Master I2C0)",
        "board_revision": "Rev K",
        "status": "PASS" if (warnings_total == 0 and all(dynamic_coverage.values())) else "FAIL",
        "soc_reg_reference_doc": {
            "path": str(REF_DOC),
            "pinned_espidf_commit_sha": pinned_espidf_sha,
            "sha256": hashlib.sha256(REF_DOC.read_bytes()).hexdigest(),
            "size_bytes": REF_DOC.stat().st_size,
        },
        "rv32imac_build": {
            "compiler": CLANG,
            "linker": LLD,
            "linker_script": str(FW_DIR / "c5_companion.ld"),
            "target_flags": " ".join(RV32_CFLAGS),
            "elf_path": elf_path,
            "elf_size_bytes": Path(elf_path).stat().st_size,
            "elf_sha256": elf_sha256,
            "bin_path": bin_path,
            "bin_size_bytes": len(bin_bytes),
            "bin_sha256": bin_sha256,
            "image_magic_hex": "0xE9",
            "esp_chip_id_hex": "0x0017",
            "entry_symbol": "_c5_start",
            "entry_addr_hex": f"0x{elf_syms['_c5_start']:08X}",
            "object_path": mux_o,
            "object_sha256": obj_sha256,
            "warnings_count": warnings_total,
            "elf_summary": size_berk["c5_companion_firmware.elf"],
            "elf_sections": size_sysv,
            "object_size": size_berk["c5_tt_boot_mux.o"],
            "public_header_functions_total": len(pub_funcs),
            "public_header_functions_defined_in_objects": len(pub_funcs) - len(missing_in_obj),
            "public_header_functions_linked_in_elf": len(linked_pub_syms),
        },
        "esp32c5_flash_artifacts": {
            "chip_id_hex": "0x0017",
            "chip_name": "ESP32-C5",
            "bootloader_2nd_stage": {
                "flash_offset_hex": "0x00002000",
                "elf_path": bl_elf_path,
                "elf_size_bytes": Path(bl_elf_path).stat().st_size,
                "elf_sha256": bl_elf_sha256,
                "elf_summary": size_berk["c5_2nd_stage_bootloader.elf"],
                "bin_path": bl_bin_path,
                "bin_size_bytes": len(bl_bin_bytes),
                "bin_sha256": bl_bin_sha256,
                "verification": pkg_report["bootloader_2nd_stage"],
            },
            "partition_table": {
                "flash_offset_hex": "0x00008000",
                "bin_path": part_bin_path,
                "bin_size_bytes": len(part_bin_bytes),
                "bin_sha256": part_bin_sha256,
                "verification": pkg_report["partition_table"],
            },
            "factory_app": {
                "target_board": "Board 2 (TTInk-X4P, -DC5_TARGET_BOARD=2)",
                "flash_offset_hex": "0x00010000",
                "rom_direct_boot_compatible_at_0x2000": True,
                "elf_path": elf_path,
                "elf_size_bytes": Path(elf_path).stat().st_size,
                "elf_sha256": elf_sha256,
                "bin_path": bin_path,
                "b2_alias_bin_path": bin_b2_path,
                "bin_size_bytes": len(bin_bytes),
                "bin_sha256": bin_sha256,
                "verification": pkg_report["factory_app"],
            },
            "factory_app_b1_baoink": {
                "target_board": "Board 1 (BaoInk-X4P, -DC5_TARGET_BOARD=1)",
                "flash_offset_hex": "0x00010000",
                "rom_direct_boot_compatible_at_0x2000": True,
                "elf_path": elf_b1_path,
                "elf_size_bytes": Path(elf_b1_path).stat().st_size,
                "elf_sha256": elf_b1_sha256,
                "elf_summary": size_berk["c5_companion_b1_baoink.elf"],
                "bin_path": bin_b1_path,
                "bin_size_bytes": len(bin_b1_bytes),
                "bin_sha256": bin_b1_sha256,
                "verification": pkg_report["factory_app_b1_baoink"],
            },
            "sram_and_flash_isolation": pkg_report["sram_and_flash_isolation"],
            "sram_and_flash_isolation_b1": pkg_report["sram_and_flash_isolation_b1"],
            "negative_tamper_checks_passed": tamper_checks_ok,
            "flash_manifests": {
                "flash_args_path": str(BUILD_DIR / "flash_args"),
                "flash_args_sha256": hashlib.sha256((BUILD_DIR / "flash_args").read_bytes()).hexdigest(),
                "flash_args_json_path": str(BUILD_DIR / "flash_args.json"),
                "flash_args_json_sha256": hashlib.sha256((BUILD_DIR / "flash_args.json").read_bytes()).hexdigest(),
                "flash_args_b1_path": str(BUILD_DIR / "flash_args_b1"),
                "flash_args_b1_sha256": hashlib.sha256((BUILD_DIR / "flash_args_b1").read_bytes()).hexdigest(),
                "flash_args_b1_json_path": str(BUILD_DIR / "flash_args_b1.json"),
                "flash_args_b1_json_sha256": hashlib.sha256((BUILD_DIR / "flash_args_b1.json").read_bytes()).hexdigest(),
            },
        },
        "psram_book_arena": {
            "base_hex": f"0x{arena_base:08X}",
            "size_bytes": arena_size,
            "ceiling_hex": f"0x{arena_ceiling:08X}",
            "fits_socharvard_2mib_ispsram_0x00600000": arena_ceiling <= 0x00600000,
            "strictly_below_mmio_0x00800000": arena_ceiling < 0x00800000,
        },
        "host_mock_verification": {
            "binary": test_bin,
            "sanitizers": ["AddressSanitizer", "UndefinedBehaviorSanitizer"],
            "suites_passed": int(m_sum.group(1)),
            "suites_failed": int(m_sum.group(2)),
            "cases": passed_cases,
            "coverage": dynamic_coverage,
        },
    }

    out_json = FW_DIR / "c5_boot_verification.json"
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(test_out.strip())
    sz = size_berk["c5_companion_firmware.elf"]
    bl_sz = size_berk["c5_2nd_stage_bootloader.elf"]
    print(
        f"\nESP32-C5 2nd-Stage BL (@0x2000): {bl_bin_path} ({len(bl_bin_bytes)} B, sha256={bl_bin_sha256[:16]}...) | "
        f"text={bl_sz['text']} B, data={bl_sz['data']} B, bss={bl_sz['bss']} B"
    )
    print(
        f"ESP32-C5 Partition Table (@0x8000): {part_bin_path} ({len(part_bin_bytes)} B, sha256={part_bin_sha256[:16]}...)"
    )
    print(
        f"ESP32-C5 B2 Factory App (@0x10000): {bin_path} ({len(bin_bytes)} B, sha256={bin_sha256[:16]}...) | "
        f"text={sz['text']} B, data={sz['data']} B, bss={sz['bss']} B | warnings={warnings_total}"
    )
    b1_sz = size_berk["c5_companion_b1_baoink.elf"]
    print(
        f"ESP32-C5 B1 Factory App (@0x10000): {bin_b1_path} ({len(bin_b1_bytes)} B, sha256={bin_b1_sha256[:16]}...) | "
        f"text={b1_sz['text']} B, data={b1_sz['data']} B, bss={b1_sz['bss']} B"
    )
    print(f"Saved verification report: {out_json}")


if __name__ == "__main__":
    main()
