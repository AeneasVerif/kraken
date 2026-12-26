#!/usr/bin/env python3
"""
Rev K Pure Read-Only Cross-Contract Zero-Drift Parity Checker (`check_rev_e_contract_parity.py`)

Closes Opus R1-M25, R1-L24, R1-L24r, R1-L29, R2K-L3 & Rev K Zero-Defect Production Signoff:
  - 100% PURE READ-ONLY BY DEFAULT: running `python3 docs/check_rev_e_contract_parity.py` writes
    ZERO files anywhere on disk (`0` file mtimes touched).
  - Pass `--write-report` ONLY when explicitly refreshing `docs/rev_e_contract_parity_report.json`.

1. Verifies `docs/master_pin_and_arch_contract.json` deprecation status strictly read-only:
     "_status": "DEPRECATED_REV_C_SUPERSEDED_BY_REV_E_SEE_rev_e_pin_contracts.json"
2. Programmatically cross-checks 100% zero-drift Rev K parity across:
   - `docs/rev_e_pin_contracts.json` (`Rev K (Zero-Defect Production Signoff)`)
   - `pcb_bao1x_c5/{netlist.json,thermal_power_budget.json,drc_audit_report.json,bom.csv,bom_pcba.csv,cam_panel/panel_manifest.json,cam/bao1x_c5-IPC-D-356.ipc}`
   - `pcb_tt27a_c5/{netlist.json,thermal_power_budget.json,drc_audit_report.json,bom.csv,bom_pcba.csv,cam_panel/panel_manifest.json,cam/ttink_x4p_reve-IPC-D-356.ipc}`
   - `fw/common_cw2017_regs.h` (unified upstream Linux CW2017 register map: 0x08 MODE_CONFIG, 0x0B bit7 UFG, 0x10..0x5F 80B BATINFO)
   - `fw/baochip1x/{bao_x4p_board.h,bao_boot0_rom.h,bao_boot_stage.h,firmware_verification.json,bao_driver_verification.json,bao_boot0_rom.bin,bao_x4p_firmware.bin}` (23/23 suites, 30,800 B Stage-A @ 0x6006_0000 + 68,572 B Stage-B @ 0x6006_8000 w/ 768 B xous-core Two-Hop SignatureInFlash Ed25519ph [Hop 1 xous boot1 Slot-3 dev key 1c9beae3...58bb -> Hop 2 embedded 'x4p1' HSM key 3d595cf7...4d8f], dual-slot A/B 0x6016_0000..3F 32B staged RRAM anti-rollback, 37-CSR VexRiscvAxi4 whitelist [0 PMP CSRs, 0 Stage-B RRAM writers], 177/177 public symbols, 7/7 M1/M8 verified kernels verbatim)
   - `fw/esp32c5_boot/{c5_tt_boot_mux.h,c5_boot_verification.json,build/c5_2nd_stage_bootloader.bin,build/partition_table.bin,build/c5_companion_firmware.bin,build/c5_companion_b2_ttink.bin,build/c5_companion_b1_baoink.bin,build/flash_args,build/flash_args.json,build/flash_args_b1,build/flash_args_b1.json}` (0xE9 chip_id=0x0017 per-board bundles: 0x2000 bootloader 1,136 B + 0x8000 0x50AA/0xEBEB partition table 3,072 B + 0x10000 B2 factory app 11,792 B SHA e4b0eb7d... [5,000 ms autonomous idle C5_CMD_PREPARE_OFF] & B1 factory app 5,024 B SHA 73fc8dd4..., 21/21 suites, 1.75 MiB 0x001C0000 PSRAM Book Arena, UART_REG_UPDATE, SYSTIMER 16 MHz, LP_CLKRST 32k + GPIO7 CTS# + GPIO15 WAKE_TT# + LEDC=0x60007000 + SPI2=0x60081000 + WDT WKEY=0x50D83AA1 + fail-closed C5_ERR_NO_RADIO=-19, pinned esp-idf be3962c1...)
   - `fw/ttihp27a/{ttink_x4p_reve_prod_fw.c,ttink_x4p_reve_fw.c,build_reve_prod/ttink_x4p_reve_prod_fw.bin}` & `sim/ttihp27a/ttink_reve_cosim_results.json` (4/4 PASS against Dec-24 4x2 Opt 9 + B2 + P1-2 / V1_C5_NO6 657-latch: 1,836,377-cyc Runs A/B/C + Run D 18,595,155 cycles silent-C5 on unmodified 20,244 B prod FW SHA 3af49a41... [ELF 69145500...], .text.hot=310/512 B [02af3923...], Hirose DM3NW-SF-PEJ NC SD_CD [1=inserted, 0=empty], PCAL6416A 0x20 [OUT0=0x19, sleep PULL_SEL1=0x07u (P1_3 internal 100 kOhm pull-DOWN) / PULL_EN1=0x0Fu (always enabled, 0 floating inputs) / INT_MASK1 |= 0x08u (0x88u Wi-Fi OFF, 0x08u Wi-Fi ON), wake PULL_SEL1=0x0Fu + >=15 us + flush IN1 + INT_MASK1=0x00u], RX8130CE 0x32 [FOUT OFF 1.5 uA], 1G74/1G17 Y_TT autonomous silent-C5 sleep clock gate w/ 7 ns async runt-pulse stop + 256-cyc restart holdoff + SW_RST pinhole recovery, silent_c5_sleep_ok=1, slp_pd_p13=1, wake_pu_p13=1, p13_float_err=0, uflow_nak=1, ceil_1p75m_nak=1, sd_cs_err=0, touch_rst_err=0!)
   - `docs/TESTING_PLAN.md` (ALL 24 B1 + 22 B2 TPs == 0.000000 mm error, Hirose DM3NW NC SD_CD polarity, Gate G10 autonomous silent-C5 sleep sequence, J_DBG.4/5 push-pull monitor-only note, R2K8-H2 SW_RST + SW_PROG Q_PROG_WEN flashing steps, R1-M25 honest mock-bench tag, R1-L29 public dev.key disclosure, D1-D7 deferred items summary, 0 stale pre-Round-8c tokens!)
3. Writes ZERO files by default (or `docs/rev_e_contract_parity_report.json` ONLY when `--write-report` is passed) and exits 0 ONLY on 100% PASS (8/8 checks, 0 mismatches).
"""

from __future__ import annotations

import argparse
import csv
import datetime
import hashlib
import json
import pathlib
import re
import struct
import sys
from typing import Any, Dict, List, Set, Tuple

sys.dont_write_bytecode = True

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
DEPRECATED_STATUS = "DEPRECATED_REV_C_SUPERSEDED_BY_REV_E_SEE_rev_e_pin_contracts.json"
COORD_TOL_MM = 0.01
EXPECTED_XOUS_BOOT1_DEV_SLOT3_PUBKEY_HEX = "1c9beae32aeac87507c18094387eff1c74614282affd8152d871352edf3f58bb"
EXPECTED_HSM_PUBKEY_HEX = "3d595cf7b8148d3ca3956a06fe79813c5cada681dcf9a3e0e7bfc44929ab4d8f"
FORBIDDEN_RFC8032_TEST1_PUBKEY_HEX = "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"

EXPECTED_BAO_BOOT0_SHA256 = "795a9ffef91bbcdbcfba8eaa2a5cdf39da9ff6ccb0393ae628ad312016d28b26"
EXPECTED_BAO_BOOT0_ELF_SHA256 = "9a2e4d6d2a044997d74a132aa735afa6677795a8ee682d3be15cd077fed4e4a4"
EXPECTED_BAO_APP_SHA256 = "d904d2812f32d1814167caf3fbd5d4823283cfa6e069c9780c60229a7f5abb1f"
EXPECTED_BAO_APP_ELF_SHA256 = "f0a40dd86da515b8ee63f611155bb9a79193c133e2a120e76fddd1d61b52e0cd"

EXPECTED_C5_BL_SHA256 = "e1136bcdbf230313ad22f02e45eba632c10d06eaa6e66c2a42e5117b9db2c93c"
EXPECTED_C5_PART_SHA256 = "7f00b6c042a89b15b0cac534f82ed988caf29278ff5700b0c511eb1b5bb7c820"
EXPECTED_C5_APP_SHA256 = "e4b0eb7d5fcc4642c66923c18e8683491f0c408629677b9908e89ae04fc671b9"
EXPECTED_C5_APP_ELF_SHA256 = "de4db9ca266cc3a4d0d15be0e594db6b1f8384d4f92c104c920bd789cec5a2ea"
EXPECTED_C5_B1_APP_SHA256 = "73fc8dd43dc169d7f47e5a3d921db2c918b0cf639d8fbd84a7e5250ee16c5b88"
EXPECTED_C5_B1_APP_ELF_SHA256 = "22ebea230476a3e2bd832aa0145eb8585de0eec76788214553f5aee4bfd9b0e6"
EXPECTED_C5_PINNED_ESPIDF_SHA = "be3962c13405c525d8c5c5875ab1c0ef4b37b984"

EXPECTED_TT_PROD_FW_SHA256 = "3af49a41efab2e0237e02f4489dd9c0a3908ff30c8468c31f4bf58d71db0ec03"
EXPECTED_TT_PROD_ELF_SHA256 = "691455004616ff5c9bb218e72ccf68a289a18adc5ab1d876e79c2c4294177003"
EXPECTED_TT_PROD_TEXT_HOT_SHA256 = "02af3923510b778a9bcb8158748313a016e1b96b94750b6d9511952eaaee8b19"

# Pure-Python RFC 8032 §5.1 Ed25519ph & Two-Hop SignatureInFlash / ESP32-C5 0xE9 Verifiers
_ED_P = (1 << 255) - 19
_ED_L = (1 << 252) + 27742317777372353535851937790883648493
_ED_D = (-121665 * pow(121666, _ED_P - 2, _ED_P)) % _ED_P
_ED_I = pow(2, (_ED_P - 1) // 4, _ED_P)
_DOM2_ED25519PH_EMPTY = b"SigEd25519 no Ed25519 collisions\x01\x00"


def _ed_xrecover(y: int) -> int:
    xx = (y * y - 1) * pow(_ED_D * y * y + 1, _ED_P - 2, _ED_P) % _ED_P
    x = pow(xx, (_ED_P + 3) // 8, _ED_P)
    if (x * x - xx) % _ED_P != 0:
        x = (x * _ED_I) % _ED_P
    if (x * x - xx) % _ED_P != 0:
        raise ValueError("Not on Ed25519 curve")
    if x % 2 != 0:
        x = _ED_P - x
    return x


_ED_BY = (4 * pow(5, _ED_P - 2, _ED_P)) % _ED_P
_ED_BX = _ed_xrecover(_ED_BY)
_ED_B = (_ED_BX, _ED_BY, 1, (_ED_BX * _ED_BY) % _ED_P)


def _ed_add(p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % _ED_P
    b = ((y1 + x1) * (y2 + x2)) % _ED_P
    c = (2 * _ED_D * t1 * t2) % _ED_P
    d = (2 * z1 * z2) % _ED_P
    e = (b - a) % _ED_P
    f = (d - c) % _ED_P
    g = (d + c) % _ED_P
    h = (b + a) % _ED_P
    return ((e * f) % _ED_P, (g * h) % _ED_P, (f * g) % _ED_P, (e * h) % _ED_P)


def _ed_mul(s: int, pt: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    q = (0, 1, 1, 0)
    addend = pt
    while s > 0:
        if s & 1:
            q = _ed_add(q, addend)
        addend = _ed_add(addend, addend)
        s >>= 1
    return q


def _ed_encode(pt: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = pt
    zi = pow(z, _ED_P - 2, _ED_P)
    ax = (x * zi) % _ED_P
    ay = (y * zi) % _ED_P
    return (ay | ((ax & 1) << 255)).to_bytes(32, "little")


def _ed_decode(b: bytes) -> Tuple[int, int, int, int]:
    if len(b) != 32:
        raise ValueError("Invalid point length")
    enc = int.from_bytes(b, "little")
    sign = (enc >> 255) & 1
    y = enc & ((1 << 255) - 1)
    if y >= _ED_P:
        raise ValueError("Non-canonical y")
    x = _ed_xrecover(y)
    if x == 0 and sign == 1:
        raise ValueError("Non-canonical x=0 sign=1")
    if (x & 1) != sign:
        x = _ED_P - x
    return (x, y, 1, (x * y) % _ED_P)


def _ed_is_small_order(b: bytes) -> bool:
    if len(b) != 32 or b == (b"\x01" + b"\x00" * 31):
        return True
    try:
        pt = _ed_decode(b)
    except ValueError:
        return True
    return _ed_encode(_ed_mul(8, pt)) == (b"\x01" + b"\x00" * 31)


def ed25519ph_verify_rfc8032(sig: bytes, msg: bytes, pubkey: bytes) -> bool:
    if len(sig) != 64 or len(pubkey) != 32:
        return False
    r_enc = sig[:32]
    s = int.from_bytes(sig[32:], "little")
    if s >= _ED_L or _ed_is_small_order(pubkey) or _ed_is_small_order(r_enc):
        return False
    try:
        a_pt = _ed_decode(pubkey)
        r_pt = _ed_decode(r_enc)
    except ValueError:
        return False
    ph = hashlib.sha512(msg).digest()
    k = int.from_bytes(hashlib.sha512(_DOM2_ED25519PH_EMPTY + r_enc + pubkey + ph).digest(), "little") % _ED_L
    return _ed_encode(_ed_mul(s, _ED_B)) == _ed_encode(_ed_add(r_pt, _ed_mul(k, a_pt)))


def verify_bao_signature_in_flash(
    image_bytes: bytes,
    expected_func_code: int,
    expected_signing_pubkey_hex: str,
    expected_embed_pubkey_hex: str = EXPECTED_HSM_PUBKEY_HEX,
    expected_embed_tag: bytes = b"x4p1",
) -> Tuple[bool, str]:
    """Verify 768 B betrusted-io/xous-core Two-Hop SignatureInFlash (0x3000006F jal, yumyBao3, UNSIGNED_LEN=132, Ed25519ph)."""
    if len(image_bytes) <= 772:
        return False, f"Image too short ({len(image_bytes)} B <= 772 B)"
    jal_insn = struct.unpack_from("<I", image_bytes, 0)[0]
    sig = image_bytes[4:68]
    aad_len = struct.unpack_from("<I", image_bytes, 68)[0]
    aad = image_bytes[72:132]
    entry_trampoline = struct.unpack_from("<I", image_bytes, 768)[0]
    if jal_insn != 0x3000006F:
        return False, f"jal_instruction=0x{jal_insn:08X} != 0x3000006F"
    if entry_trampoline != 0x1000006F:
        return False, f".text.entry@+0x300=0x{entry_trampoline:08X} != 0x1000006F"
    if aad_len != 0 or any(b != 0 for b in aad):
        return False, f"aad_len={aad_len} or non-zero aad"
    (
        ver,
        m0,
        m1,
        signed_len,
        func_code,
        anti_rb,
        _min_sv,
        _sv,
        pubkeys_raw,
        _tc,
    ) = struct.unpack_from("<6I16s16s144s20s", image_bytes, 132)
    padding = image_bytes[352:768]
    if ver != 0x00000100 or (m0, m1) != (0x79756D79, 0x42616F33):
        return False, f"Invalid version/magic: ver=0x{ver:08X} magic=(0x{m0:08X}, 0x{m1:08X})"
    if signed_len != len(image_bytes) - 132:
        return False, f"signed_len={signed_len} != len-132={len(image_bytes) - 132}"
    if func_code != expected_func_code:
        return False, f"function_code=0x{func_code:08X} != 0x{expected_func_code:08X}"
    if anti_rb < 1:
        return False, f"anti_rollback={anti_rb} < 1"
    if any(b != 0 for b in padding):
        return False, "416-byte padding (+0x160..+0x2FF) not all zero"
    pk0 = pubkeys_raw[0:32]
    tag0 = pubkeys_raw[32:36]
    slots_1_to_3 = pubkeys_raw[36:144]
    if (
        pk0.hex() == FORBIDDEN_RFC8032_TEST1_PUBKEY_HEX
        or pk0.hex() == EXPECTED_XOUS_BOOT1_DEV_SLOT3_PUBKEY_HEX
        or pk0.hex() != expected_embed_pubkey_hex
    ):
        return False, f"keyslot0 embedded pubkey={pk0.hex()} != expected {expected_embed_pubkey_hex}"
    if tag0 != expected_embed_tag or any(b != 0 for b in slots_1_to_3):
        return False, f"Invalid keyslot0 tag={tag0!r} (expected {expected_embed_tag!r}) or non-zero slots 1..3"
    signing_pk = bytes.fromhex(expected_signing_pubkey_hex)
    msg = image_bytes[132 : 132 + signed_len]
    if not ed25519ph_verify_rfc8032(sig, msg, signing_pk):
        return False, "RFC 8032 §5.1 Ed25519ph verification failed"
    return True, "OK"


def verify_esp32c5_0xe9_image(
    img: bytes,
    sram_low: int,
    sram_high: int,
    expected_entry: int,
) -> Tuple[bool, str]:
    """Verify official ESP32-C5 (0xE9, chip_id=0x0017) image header, segments, 0xEF XOR checksum & appended SHA-256."""
    if len(img) < 24 + 8 + 1 + 32 or (len(img) - 32) % 16 != 0:
        return False, f"Invalid ESP32-C5 image size/alignment ({len(img)} B)"
    (
        magic,
        seg_cnt,
        spi_mode,
        spi_spd_sz,
        entry,
        wp_pin,
        _drv,
        chip_id,
        _min_rev_old,
        _min_rev,
        _max_rev,
        _rsvd,
        hash_appended,
    ) = struct.unpack_from("<BBBBIB3sHBHH4sB", img, 0)
    if magic != 0xE9 or chip_id != 0x0017 or hash_appended != 1:
        return False, f"Bad ESP32-C5 header: magic=0x{magic:02X} chip_id=0x{chip_id:04X} hash={hash_appended}"
    if spi_mode != 0x02 or spi_spd_sz != 0x20 or wp_pin != 0xEE or entry != expected_entry:
        return False, f"Unexpected flash settings or entry=0x{entry:08X} != 0x{expected_entry:08X}"
    if not (1 <= seg_cnt <= 16):
        return False, f"Invalid segment_count={seg_cnt}"
    body = img[:-32]
    appended_sha = img[-32:]
    if hashlib.sha256(body).digest() != appended_sha:
        return False, "Appended 32-byte SHA-256 mismatch"
    off = 24
    xor_chk = 0xEF
    prev_end = sram_low
    for idx in range(seg_cnt):
        if off + 8 > len(body) - 1:
            return False, f"Truncated segment {idx} header"
        load_addr, dlen = struct.unpack_from("<II", body, off)
        off += 8
        if dlen == 0 or dlen % 4 != 0 or off + dlen > len(body) - 1:
            return False, f"Invalid segment {idx} length {dlen}"
        if load_addr < prev_end or load_addr + dlen > sram_high:
            return False, f"Segment {idx} [0x{load_addr:08X}, 0x{load_addr + dlen:08X}) outside SRAM bounds"
        for b in body[off : off + dlen]:
            xor_chk ^= b
        off += dlen
        prev_end = load_addr + dlen
    pad = body[off:-1]
    if any(b != 0 for b in pad) or len(pad) > 15:
        return False, f"Invalid 16B alignment padding ({len(pad)} B)"
    if body[-1] != xor_chk:
        return False, f"0xEF XOR checksum mismatch: got 0x{body[-1]:02X} != 0x{xor_chk:02X}"
    return True, "OK"


def verify_esp32c5_partition_table(table: bytes) -> Tuple[bool, str]:
    """Verify 3,072 B Espressif binary partition table (@ 0x8000) with 0x50AA entries, factory@0x10000 & 0xEBEB MD5."""
    if len(table) != 3072:
        return False, f"Partition table size={len(table)} != 3072"
    off = 0
    entries_blob = bytearray()
    saw_factory_0x10000 = False
    found_md5 = False
    while off + 32 <= len(table):
        rec = table[off : off + 32]
        magic = struct.unpack_from("<H", rec, 0)[0]
        if magic == 0x50AA:
            _m, ptype, subtype, p_off, p_sz, label_b, _fl = struct.unpack_from("<HBBII16sI", rec, 0)
            label = label_b.split(b"\x00", 1)[0].decode("ascii", errors="replace")
            if label == "factory" and ptype == 0x00 and subtype == 0x00 and p_off == 0x10000 and p_sz >= 0x20000:
                saw_factory_0x10000 = True
            entries_blob += rec
            off += 32
        elif magic == 0xEBEB:
            exp_md5 = hashlib.md5(bytes(entries_blob)).digest()
            if rec[16:32] != exp_md5:
                return False, "Partition table 0xEBEB MD5 mismatch"
            found_md5 = True
            off += 32
            break
        elif rec == b"\xFF" * 32:
            break
        else:
            return False, f"Unknown partition record magic 0x{magic:04X} at +{off}"
    if not saw_factory_0x10000 or not found_md5:
        return False, f"Missing factory@0x10000 ({saw_factory_0x10000}) or 0xEBEB MD5 ({found_md5})"
    if any(b != 0xFF for b in table[off:]):
        return False, "Trailing partition table bytes after 0xEBEB MD5 must be 0xFF"
    return True, "OK"


def verify_rev_c_contract_deprecated_readonly() -> Dict[str, Any]:
    """Pure read-only Check 1 (closes R1-M25): NEVER writes or mutates master_pin_and_arch_contract.json."""
    path = DOCS / "master_pin_and_arch_contract.json"
    raw_bytes = path.read_bytes()
    loaded = json.loads(raw_bytes)
    top_keys = [k for k in loaded.keys() if k != "_status"]
    ok = (loaded.get("_status") == DEPRECATED_STATUS) and (len(top_keys) > 0)
    return {
        "check": "rev_c_contract_deprecated",
        "pass": ok,
        "read_only_enforced": True,
        "file_sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "status_value": loaded.get("_status"),
        "preserved_top_level_keys": top_keys,
        "mismatches": [] if ok else [f"Expected read-only _status='{DEPRECATED_STATUS}', got '{loaded.get('_status')}'"],
    }


def build_two_pin_series_map(netlist: Dict[str, Any]) -> Dict[str, List[Tuple[str, str, str]]]:
    """Map net -> list of (other_net, ref, value) across populated 2-pin passives (R/L/FB/C)."""
    adj: Dict[str, List[Tuple[str, str, str]]] = {}
    for c in netlist["components"]:
        if c.get("dnp"):
            continue
        ref = c["ref"]
        if not ref.startswith(("R_", "L_", "FB_", "C_")):
            continue
        pins = c.get("pins", [])
        if len(pins) != 2:
            continue
        n0, n1 = pins[0]["net"], pins[1]["net"]
        if n0 == n1:
            continue
        adj.setdefault(n0, []).append((n1, ref, c["value"]))
        adj.setdefault(n1, []).append((n0, ref, c["value"]))
    return adj


def build_pass_fet_iso_map(netlist: Dict[str, Any]) -> Dict[str, List[Tuple[str, str, str]]]:
    """Map net -> list of (other_net, ref, gate_net) across dual N-MOSFET 2N7002DW pass-gates."""
    adj: Dict[str, List[Tuple[str, str, str]]] = {}
    for c in netlist["components"]:
        if c.get("dnp") or "2N7002DW" not in c.get("mpn", ""):
            continue
        pmap = {p["number"]: p["net"] for p in c.get("pins", [])}
        if not {"1", "2", "3", "4", "5", "6"}.issubset(pmap):
            continue
        ref = c["ref"]
        for s_pin, g_pin, d_pin in (("1", "2", "6"), ("4", "5", "3")):
            ns, ng, nd = pmap[s_pin], pmap[g_pin], pmap[d_pin]
            if ns and nd and ns != nd:
                adj.setdefault(ns, []).append((nd, ref, ng))
                adj.setdefault(nd, []).append((ns, ref, ng))
    return adj


def nets_match_with_series_hop(
    actual_net: str,
    expected_net: str,
    series_adj: Dict[str, List[Tuple[str, str, str]]],
    allowed_ref_prefixes: Tuple[str, ...] = ("R_TERM_", "R_QSPI_", "L_Y4_", "L_C5_", "FB_"),
    pass_fet_adj: Dict[str, List[Tuple[str, str, str]]] | None = None,
    allowed_fet_prefixes: Tuple[str, ...] = (),
) -> Tuple[bool, str]:
    if actual_net == expected_net:
        return True, "direct"
    for other, ref, val in series_adj.get(actual_net, []):
        if other == expected_net and ref.startswith(allowed_ref_prefixes):
            return True, f"series_hop:{ref}({val})"
    if pass_fet_adj and allowed_fet_prefixes:
        for other, ref, gate in pass_fet_adj.get(actual_net, []):
            if other == expected_net and ref.startswith(allowed_fet_prefixes):
                return True, f"pass_fet_hop:{ref}(gate={gate})"
    return False, f"actual={actual_net} != expected={expected_net}"


def verify_evqp7a01p_switches_and_outward_knobs(
    comps: Dict[str, Dict[str, Any]],
    drc: Dict[str, Any],
    board_tag: str,
    mismatches: List[str],
) -> None:
    """Verify all 5 Panasonic EVQP7A01P (C79167) switches follow Drawing No. 1 AND face outward."""
    for sw_ref in ("SW_PWR", "SW_DN_RIGHT", "SW_RST", "SW_UP_LEFT", "SW_PROG"):
        sw = comps.get(sw_ref)
        if not sw or sw.get("mpn") != "EVQP7A01P" or sw.get("lcsc") != "C79167":
            mismatches.append(f"{board_tag} {sw_ref} must be EVQP7A01P (C79167), got {sw}")
            continue
        pmap = {p["number"]: p["net"] for p in sw.get("pins", [])}
        if set(pmap.keys()) != {"1", "1B", "2", "2B"}:
            mismatches.append(f"{board_tag} {sw_ref} Drawing No. 1 pin numbers mismatch: {pmap}")
            continue
        if pmap["1"] != pmap["1B"] or pmap["1"] == "GND" or pmap["2"] != "GND" or pmap["2B"] != "GND":
            mismatches.append(f"{board_tag} {sw_ref} Drawing No. 1 net pairing mismatch: {pmap}")
    ska = drc.get("physical_drc", {}).get("switch_knob_audit", {})
    if (
        not ska.get("pass")
        or ska.get("checked_switches") != 5
        or ska.get("inward_facing_count") != 0
        or len(ska.get("switches", [])) != 5
        or not all(s.get("facing_outward") and float(s.get("t_edge_mm", 99)) <= 2.6 for s in ska.get("switches", []))
    ):
        mismatches.append(f"{board_tag} switch_knob_audit failed outward actuator check: {ska}")


def verify_gerber_polygon_netlist_and_ipc356(
    drc: Dict[str, Any],
    ipc_path: pathlib.Path,
    exp_ipc_sha256: str,
    exp_tented_s3: int,
    exp_ipc_records: int,
    board_tag: str,
    mismatches: List[str],
) -> None:
    """Verify live 6-layer physical Gerber polygon netlist, zero dangling/orphan/paste-over-via, ANT1 >= 3.00 mm, and IPC-D-356A."""
    gr = drc.get("gerber_readback", {})
    gn = gr.get("gerber_netlist", {})
    ipc_aud = drc.get("ipc_d356_audit", {})
    ant1_clr = float(drc.get("ant1_min_plane_clearance_mm", 0.0))
    if (
        not gn.get("pass")
        or gn.get("gerber_shorted_nets") != []
        or gn.get("gerber_open_nets") != []
        or gn.get("gerber_missing_pad_copper") != []
        or gn.get("gerber_dangling_vias") != []
        or gn.get("gerber_orphan_islands") != []
        or not gn.get("panel_mousebite_checked")
        or float(gn.get("panel_npth_copper_cut_area_mm2", -1)) != 0.0
        or gn.get("panel_post_mousebite_open_nets") != []
        or gn.get("ipc_d356a_records_checked") != exp_ipc_records
        or gn.get("ipc_d356a_net_mismatch_count") != 0
        or float(gr.get("paste_over_via_area_mm2", -1)) != 0.0
    ):
        mismatches.append(f"{board_tag} 6-layer Gerber polygon netlist / dangling / orphan / paste_over_via audit failed: {gn}")
    if ant1_clr < 3.00 or abs(ant1_clr - 3.0562) > 1e-3:
        mismatches.append(f"{board_tag} ant1_min_plane_clearance_mm={ant1_clr} != 3.0562 mm (>= 3.00 mm)")
    if (
        not ipc_aud.get("pass")
        or ipc_aud.get("tented_via_s3_count") != exp_tented_s3
        or (int(ipc_aud.get("record_317_count", 0)) + int(ipc_aud.get("record_327_count", 0))) != exp_ipc_records
        or ipc_aud.get("header_error_count") != 0
        or ipc_aud.get("column_error_count") != 0
        or ipc_aud.get("coord_mismatch_count") != 0
        or ipc_aud.get("mask_mismatch_count") != 0
        or ipc_aud.get("unmatched_pads_count") != 0
        or ipc_aud.get("unmatched_vias_count") != 0
    ):
        mismatches.append(f"{board_tag} IPC-D-356A audit failed (expected S3={exp_tented_s3}, records={exp_ipc_records}): {ipc_aud}")
    if not ipc_path.exists():
        mismatches.append(f"{board_tag} missing IPC-D-356A file: {ipc_path}")
    else:
        ipc_bytes = ipc_path.read_bytes()
        ipc_sha = hashlib.sha256(ipc_bytes).hexdigest()
        ipc_txt = ipc_bytes.decode("utf-8", errors="replace")
        if "P  JOB" not in ipc_txt or "999" not in ipc_txt or len(ipc_txt.splitlines()) < 200 or ipc_sha != exp_ipc_sha256:
            mismatches.append(f"{board_tag} IPC-D-356A SHA/content mismatch: disk={ipc_sha} vs expected={exp_ipc_sha256}")


def verify_rev_i_common_electrical_polish(
    comps: Dict[str, Dict[str, Any]],
    board_tag: str,
    mismatches: List[str],
) -> None:
    """Verify Rev I RF genuine C-L-C Pi-match, Q_I2C_TCH 0V isolator, R_C5_TX_DAMP, 1.5A F_VBUS, 47k VBUS/SD."""
    for ref, exp_mpn, exp_lcsc, exp_dnp in (
        ("L_RF2G_S", "LQG15HS2N4S02D", "C97997", False),
        ("L_RF5G_S", "LQG15HS1N5S02D", "C77106", False),
        ("C_RF2G_SH1", "GRM1555C1H1R5BA01D", "C76957", True),
        ("C_RF2G_SH2", "GRM1555C1H1R5BA01D", "C76957", True),
        ("C_RF5G_SH1", "GRM1555C1HR50BA01D", "C77179", True),
        ("C_RF5G_SH2", "GRM1555C1HR50BA01D", "C77179", True),
        ("Q_I2C_TCH", "2N7002DW-7-F", "C83571", False),
        ("R_TCH_SCL_PU", "0402WGF4701TCE", "C25900", False),
        ("R_TCH_SDA_PU", "0402WGF4701TCE", "C25900", False),
        ("R_C5_TX_DAMP", "0402WGF4700TCE", "C25117", False),
        ("F_VBUS", "0603L150SLYR", "C207018", False),
        ("F_BAT", "0603L150SLYR", "C207018", False),
        ("R_VBUS_1", "0402WGF4702TCE", "C25792", False),
        ("R_SD_DAT1_PU", "0402WGF4702TCE", "C25792", False),
        ("R_SD_DAT2_PU", "0402WGF4702TCE", "C25792", False),
    ):
        c = comps.get(ref)
        if not c or c.get("mpn") != exp_mpn or c.get("lcsc") != exp_lcsc or bool(c.get("dnp")) != exp_dnp:
            mismatches.append(f"{board_tag} {ref}: expected {exp_mpn} ({exp_lcsc}, dnp={exp_dnp}), got {c}")
    qt = comps.get("Q_I2C_TCH", {})
    qt_nets = {p["net"] for p in qt.get("pins", [])}
    if qt_nets != {"VDD_3V3_TOUCH", "I2C0_SCL", "TOUCH_SCL", "I2C0_SDA", "TOUCH_SDA"}:
        mismatches.append(f"{board_tag} Q_I2C_TCH pin nets mismatch: {qt_nets}")


def check_board1_contract_vs_netlist(
    contract: Dict[str, Any],
    nl: Dict[str, Any],
    nl_sha256: str,
    th: Dict[str, Any],
    drc: Dict[str, Any],
    bao_ver: Dict[str, Any],
    bdir: pathlib.Path,
) -> Dict[str, Any]:
    mismatches: List[str] = []
    comps = {c["ref"]: c for c in nl["components"]}
    series_adj = build_two_pin_series_map(nl)
    fet_adj = build_pass_fet_iso_map(nl)
    b1_sec = contract["board_1_baoink_x4p_rev_e"]

    if contract.get("revision") != "Rev K (Zero-Defect Production Signoff)":
        mismatches.append(f"Contract revision={contract.get('revision')} != 'Rev K (Zero-Defect Production Signoff)'")
    if nl["board"]["rev"] != "REV K" or b1_sec.get("rev") != "REV K":
        mismatches.append(f"B1 rev mismatch: netlist={nl['board']['rev']} contract={b1_sec.get('rev')} != 'REV K'")
    if b1_sec.get("netlist_sha256") != nl_sha256 or contract.get("netlist_sha256", {}).get("board_1_bao1x_c5") != nl_sha256:
        mismatches.append(f"B1 netlist SHA-256 mismatch: disk={nl_sha256} vs contract={b1_sec.get('netlist_sha256')}")
    if nl["board"].get("stackup_code") != "IPC2226-TYPE3-6L-2+2+2-HDI":
        mismatches.append(f"B1 stackup_code={nl['board'].get('stackup_code')} != IPC2226-TYPE3-6L-2+2+2-HDI")
    if th.get("solder_mask_color") != "Green":
        mismatches.append(f"B1 solder_mask_color={th.get('solder_mask_color')} != Green")

    # 1. All 47 Baochip-1x WLCSP-71 GPIOs
    u1_pins = {p["number"]: p["net"] for p in comps["U1"]["pins"]}
    b1_c = b1_sec["baochip1x_wlcsp71"]
    checked_u1 = 0
    for pkey in ("port_c", "port_b", "port_a", "port_f"):
        for pname, info in b1_c[pkey].items():
            ball = info["ball"]
            exp_net = info["net"]
            act_net = u1_pins.get(ball, "<MISSING>")
            ok, reason = nets_match_with_series_hop(
                act_net,
                exp_net,
                series_adj,
                ("R_TERM_", "R_WIFI_ISO_"),
                fet_adj,
                ("Q_WIFI_ISO",),
            )
            checked_u1 += 1
            if not ok:
                mismatches.append(f"B1 U1 {pname} ({ball}): {reason}")

    # 2. All 49 ESP32-C5HF4-V1.2 QFN-48 pins
    if comps["U_WIFI"]["mpn"] != "ESP32-C5HF4-V1.2" or comps["U_WIFI"].get("lcsc") != "C54951939":
        mismatches.append(f"B1 U_WIFI must be ESP32-C5HF4-V1.2 (C54951939), got {comps['U_WIFI']['mpn']}")
    uw_pins = {p["number"]: p["net"] for p in comps["U_WIFI"]["pins"]}
    c5_c = b1_sec["esp32_c5hf4_qfn48_pins"]
    checked_c5 = 0
    for pin_s, info in c5_c.items():
        exp_net = info["net"].split(" (")[0]
        act_net = uw_pins.get(pin_s, "<MISSING>")
        checked_c5 += 1
        if exp_net == "NC":
            if not (act_net == "" or act_net.startswith("NC")):
                mismatches.append(f"B1 U_WIFI pin {pin_s}: expected NC, got {act_net}")
        elif pin_s in ("11", "12", "13", "14", "37") and act_net.startswith("NC_C5_"):
            continue
        elif pin_s == "22" and act_net == "C5_USB_DN":
            if comps["TP_C5_USB_DN"]["pins"][0]["net"] != "C5_USB_DN":
                mismatches.append("B1 TP_C5_USB_DN net mismatch")
        elif pin_s == "23" and act_net == "C5_USB_DP":
            if comps["TP_C5_USB_DP"]["pins"][0]["net"] != "C5_USB_DP":
                mismatches.append("B1 TP_C5_USB_DP net mismatch")
        else:
            ok, reason = nets_match_with_series_hop(
                act_net, exp_net, series_adj, ("L_Y4_", "FB_", "L_RF", "R_C5_TX_DAMP")
            )
            if not ok:
                mismatches.append(f"B1 U_WIFI pin {pin_s}: {reason}")

    # 3. Rev K Hardware Deltas, Outward Switches & BOM MPNs on Board 1
    verify_evqp7a01p_switches_and_outward_knobs(comps, drc, "B1", mismatches)
    verify_rev_i_common_electrical_polish(comps, "B1", mismatches)
    for ref, exp_mpn, exp_lcsc in (
        ("Y1", "Q22FA12800150", "C255900"),
        ("C_Y1_1", "0402CG150J500NT", "C1548"),
        ("C_Y1_2", "0402CG150J500NT", "C1548"),
        ("Y4", "Q22FA12800150", "C255900"),
        ("C_Y4_1", "0402CG150J500NT", "C1548"),
        ("C_Y4_2", "0402CG150J500NT", "C1548"),
        ("L_Y4_24N", "MLG1005S24NJT000", "C516790"),
        ("Y2", "X1A0000610006", "C99009"),
        ("Y_C5_32K", "X1A0000610006", "C99009"),
        ("C_Y2_1", "CL05C100JB5NNNC", "C32949"),
        ("C_Y2_2", "CL05C100JB5NNNC", "C32949"),
        ("C_YC5_32K_1", "CL05C100JB5NNNC", "C32949"),
        ("C_YC5_32K_2", "CL05C100JB5NNNC", "C32949"),
        ("R_LVL_TX_SER", "0402WGF4700TCE", "C25117"),
        ("R_BAO_ESPRX_PU", "0402WGF4701TCE", "C25900"),
        ("R_B33_TOP", "0402WGF4533TCE", "C27009"),
        ("L_EPD", "FNR4012S470MT", "C167794"),
        ("L_B33", "DFE201610E-R47M=P2", "C269773"),
        ("L_B086", "DFE201610E-R47M=P2", "C269773"),
        ("C_B33_FF", "CC0402JRNPO9BN121", "C106996"),
        ("C_B086_FF", "CC0402JRNPO9BN121", "C106996"),
        ("C_WIFI_RF_BLK", "CL10A106KP8NNNC", "C19702"),
        ("R_CHG_STAT1_PU", "0402WGF1002TCE", "C25744"),
        ("R_CHG_STAT2_PU", "0402WGF1002TCE", "C25744"),
        ("Q_FL_EN_DRV", "2N7002K-T1-GE3", "C81445"),
        ("U_WIFI_LVL1", "SN74AXC4T774RSVR", "C1849454"),
        ("U_WIFI_LVL2", "SN74AXC4T774RSVR", "C1849454"),
    ):
        c = comps.get(ref, {})
        if c.get("mpn") != exp_mpn or c.get("lcsc") != exp_lcsc:
            mismatches.append(f"B1 {ref}: expected {exp_mpn} ({exp_lcsc}), got {c.get('mpn')} ({c.get('lcsc')})")
    if comps.get("ANT1", {}).get("mpn") != "2450AD46A5400001E":
        mismatches.append(f"B1 ANT1={comps.get('ANT1', {}).get('mpn')} != 2450AD46A5400001E")

    # 4. Rev K K4/K5/K6: Unified 4x TPS22919DCKR + 1.0k POR PDs, 2x SN74AXC4T774RSVR I_off & PF1 Wi-Fi iTWT wake
    for sw_ref, on_net, vout_net, pd_ref in (
        ("U_PERIPH_SW", "PERIPH_PWR_EN", "VDD_3V3_PERIPH", "R_PERIPH_EN_PD"),
        ("U_SD_SW", "SD_PWR_EN", "VDD_3V3_SD", "R_SD_EN_PD"),
        ("U_TOUCH_SW", "TOUCH_PWR_EN", "VDD_3V3_TOUCH", "R_TOUCH_EN_PD"),
        ("U_WIFI_SW", "WIFI_PWR_EN", "VDD_3V3_WIFI_SW", "R_WIFI_EN_PD"),
    ):
        swc = comps.get(sw_ref, {})
        swp = {p["number"]: p["net"] for p in swc.get("pins", [])}
        if (
            swc.get("mpn") != "TPS22919DCKR"
            or swc.get("lcsc") != "C2149796"
            or swp.get("1") != "VDD_3V3"
            or swp.get("2") != "GND"
            or swp.get("3") != on_net
            or not swp.get("4", "").startswith("NC_")
            or swp.get("5") != vout_net
            or swp.get("6") != vout_net
        ):
            mismatches.append(f"B1 {sw_ref} TPS22919DCKR pinout mismatch: {swp}")
        pdc = comps.get(pd_ref, {})
        pd_nets = {p["net"] for p in pdc.get("pins", [])}
        if pdc.get("mpn") != "0402WGF1001TCE" or pd_nets != {on_net, "GND"}:
            mismatches.append(f"B1 {pd_ref} 1.0k POR pulldown mismatch: {pdc}")

    for lvl_ref in ("U_WIFI_LVL1", "U_WIFI_LVL2"):
        lp = {p["number"]: p["net"] for p in comps.get(lvl_ref, {}).get("pins", [])}
        if lp.get("14") != "VDD_3V3" or lp.get("13") != "VDD_3V3_WIFI" or lp.get("7") != "GND" or lp.get("8") != "GND":
            mismatches.append(f"B1 {lvl_ref} SN74AXC4T774RSVR VCCA/VCCB/OE#/GND mismatch: {lp}")
        for dp in ("5", "6", "15", "16"):
            if lp.get(dp) not in ("VDD_3V3", "GND"):
                mismatches.append(f"B1 {lvl_ref} DIR pin {dp}={lp.get(dp)} must be strapped to VCCA(VDD_3V3) or GND!")
    lvl2_p = {p["number"]: p["net"] for p in comps.get("U_WIFI_LVL2", {}).get("pins", [])}
    if lvl2_p.get("12") != "LVL_ESP_UART_TX_RAW" or {p["net"] for p in comps.get("R_LVL_TX_SER", {}).get("pins", [])} != {"LVL_ESP_UART_TX_RAW", "ESP_UART_TX"}:
        mismatches.append(f"B1 R_LVL_TX_SER (470R on U_WIFI_LVL2.12) mismatch: lvl2.12={lvl2_p.get('12')}")
    if {p["net"] for p in comps.get("R_BAO_ESPRX_PU", {}).get("pins", [])} != {"ESP_UART_RX", "VDD_3V3_WIFI"}:
        mismatches.append(f"B1 R_BAO_ESPRX_PU must be on switched VDD_3V3_WIFI (0 uA sleep): {comps.get('R_BAO_ESPRX_PU')}")

    q_iso1_p = {p["number"]: p["net"] for p in comps.get("Q_WIFI_ISO1", {}).get("pins", [])}
    if q_iso1_p.get("5") != "BAO_WIFI_DATA_READY" or q_iso1_p.get("3") != "USB_VBUS_WAKE_N" or q_iso1_p.get("4") != "GND":
        mismatches.append(f"B1 Q_WIFI_ISO1 Ch2 PF1 Wi-Fi iTWT wake mismatch: {q_iso1_p}")

    for removed in (
        "C_RF2G_S", "C_RF5G_S", "C_WIFI_CT", "Q_WIFI_INV", "R_WIFI_SW_PU", "R_WIFI_EN_PU",
        "U_RTC", "Y_RTC", "C_RTC_1", "C_RTC_2", "C_RTC", "R_RTC_INT_PU", "D_WAKE_AO", "R_AOWAKE_PU",
        "R_TS_BIAS", "R_WMS_0R", "R_BS1_0R", "JP_RESE", "R_ESE_UC", "C_WIFI_PA_HF",
        "Q_VSENSE_LS", "Q_VBUS_DET", "Q_B086_SLEEP", "R_PROG_PD", "U_FL_BOOST",
        "Q_PERIPH", "Q_SD", "Q_TOUCH", "Q_PERIPH_DRV", "Q_WIFI_ISO2",
        "R_WIFI_ISO_CLK", "R_WIFI_ISO_MOSI", "R_WIFI_ISO_MISO", "R_WIFI_ISO_HS", "R_WIFI_ISO_DR",
    ):
        if removed in comps:
            mismatches.append(f"B1 {removed} must be removed in Rev K")
    for kept in ("Y2", "C_Y2_1", "C_Y2_2", "Y_C5_32K"):
        if kept not in comps or comps[kept].get("dnp"):
            mismatches.append(f"B1 32.768 kHz crystal component {kept} must be populated")
    if u1_pins.get("E2") != "BTN_PWR_SENSE_N" or u1_pins.get("G8") != "BTN_PWR_SENSE_N" or u1_pins.get("F6") != "NC_PA6":
        mismatches.append(f"B1 P14 U1 wake/PA6 mismatch: E2={u1_pins.get('E2')}, G8={u1_pins.get('G8')}, F6={u1_pins.get('F6')}")
    if u1_pins.get("D5") != "GND":
        mismatches.append(f"B1 U1.D5 (WMS)={u1_pins.get('D5')} != GND")
    j_epd_8 = next(p["net"] for p in comps["J_EPD"]["pins"] if p["number"] == "8")
    if j_epd_8 != "GND":
        mismatches.append(f"B1 J_EPD.8 (BS1)={j_epd_8} != GND")
    rese = comps.get("R_ESE_SSD", {})
    rese_nets = {p["net"] for p in rese.get("pins", [])}
    if "2.2" not in rese.get("value", "") or rese.get("footprint") != "0603" or rese_nets != {"EPD_RESE", "GND"}:
        mismatches.append(f"B1 R_ESE_SSD mismatch: {rese}")
    if "2N7002DW" not in comps.get("Q_PWR_NFET", {}).get("mpn", ""):
        mismatches.append("B1 Q_PWR_NFET (2N7002DW) missing")
    b1_tps = [c for c in nl["components"] if c["ref"].startswith("TP_")]
    if len(b1_tps) != 24:
        mismatches.append(f"B1 TP count={len(b1_tps)} != 24")

    bat = contract["shared_system_specs"]["battery"]
    if "33.0k" not in comps["R_ILIM_VSET"]["value"] or bat["r_iset_ohm"] != 1000 or "1.0k" not in comps["R_ISET"]["value"]:
        mismatches.append("B1 BQ25185 R_ILIM_VSET / R_ISET mismatch")
    if comps["TP_EPD_1V8"]["pins"][0]["net"] != "EPD_VDD_1V8_INT":
        mismatches.append("B1 TP_EPD_1V8 net mismatch")
    jt = [f"{p['number']}:{p['name']}" for p in comps["J_TOUCH"]["pins"] if p["number"].isdigit()]
    if jt != contract["shared_system_specs"]["i2c_devices"]["GT911"]["fpc_pinout_my181fpcc"]:
        mismatches.append(f"B1 J_TOUCH pinout {jt} mismatch")
    b086_en = next(p["net"] for p in comps["U_BUCK0V86"]["pins"] if p["number"] == "1")
    b33_en = next(p["net"] for p in comps["U_BUCK3V3"]["pins"] if p["number"] == "1")
    if b086_en != "BUCK_EN" or b33_en != "BUCK_EN":
        mismatches.append(f"B1 buck EN mismatch: {b086_en}, {b33_en}")
    for cref in ("C_B33_OUT1", "C_B33_OUT2"):
        if comps[cref]["mpn"] != "CL21A226MAQNNNE":
            mismatches.append(f"B1 {cref} != CL21A226MAQNNNE")
    for fref in ("U_FL_COOL", "U_FL_WARM"):
        if comps.get(fref, {}).get("mpn") != "TPS61165DRVR":
            mismatches.append(f"B1 {fref} != TPS61165DRVR")
    for qref in ("Q_ESP_DBG_ISO", "Q_ESP_UART_ISO", "Q_WIFI_ISO1", "Q_I2C_TCH"):
        if "2N7002DW" not in comps.get(qref, {}).get("mpn", ""):
            mismatches.append(f"B1 {qref} must be 2N7002DW")
    if "AO3422" not in comps["Q_EPD"]["mpn"] or "10k" not in comps.get("R_CW_TS", {}).get("value", ""):
        mismatches.append("B1 Q_EPD AO3422 or R_CW_TS 10k mismatch")

    # 5. Rev K Round-8b 554/554 0.20/0.40 mm PTH, 88 2+2+2 HDI (13 buried, 646 drills), Unconditional Courtyards, 6L Gerber Netlist, IPC-D-356A (1,424 records / 589 S3), ANT1 >= 3.00 mm, CONSIGNED_YES BOM & 8-Tab Panel
    ca = drc["physical_drc"]["courtyard_audit"]
    vip = drc["physical_drc"]["vip_audit"]
    pth = drc["physical_drc"]["pth_via_audit"]
    gr = drc["gerber_readback"]
    summ = drc["summary"]
    if not ca.get("enforced") or ca["courtyard_overlap_count"] != 0 or float(ca["min_courtyard_gap_mm"]) < 0.0150 - 1e-4:
        mismatches.append(f"B1 unconditional courtyard audit mismatch: {ca}")
    if vip.get("stray_signal_vip_count") != 0 or not vip.get("epad_non_pofv_paste_ok") or not vip.get("requires_ipc4761_type7_wlcsp_vip"):
        mismatches.append(f"B1 VIP audit mismatch: {vip}")
    if (
        pth.get("non_wlcsp_pth_vias") != 554
        or pth.get("wlcsp_pth_vips") != 0
        or pth.get("total_pth_vias") != 554
        or pth.get("count_under_0p40_pad") != 0
        or abs(float(pth.get("min_pth_drill_mm", 0)) - 0.20) > 1e-6
        or abs(float(pth.get("min_pth_pad_mm", 0)) - 0.40) > 1e-6
        or abs(float(pth.get("min_pth_annular_ring_mm", 0)) - 0.10) > 1e-6
    ):
        mismatches.append(f"B1 554/554 0.20/0.40 mm PTH audit mismatch: {pth}")
    verify_gerber_polygon_netlist_and_ipc356(
        drc,
        bdir / "cam/bao1x_c5-IPC-D-356.ipc",
        b1_sec.get("ipc_d356a_sha256", ""),
        589,
        1424,
        "B1",
        mismatches,
    )
    if float(gr["inter_mask_web_min_f_mm"]) < 0.100 - 1e-6 or float(gr["inter_mask_web_min_b_mm"]) < 0.220 - 1e-6:
        mismatches.append(f"B1 mask web mismatch: F={gr['inter_mask_web_min_f_mm']} B={gr['inter_mask_web_min_b_mm']}")
    b1_pins_total = sum(len(c.get("pins", [])) for c in nl["components"])
    if len(nl["components"]) != 253 or b1_pins_total != 789 or gr["kicad_pcb_audit"]["parsed_footprints"] != 240 or drc["connectivity"]["fully_connected_nets"] != 145:
        mismatches.append(f"B1 entries=253/pins=789/footprints=240/nets=145 mismatch: entries={len(nl['components'])} pins={b1_pins_total} fp={gr['kicad_pcb_audit']['parsed_footprints']} nets={drc['connectivity']['fully_connected_nets']}")
    if gr["excellon_hole_count"] != 646 or gr["excellon_pth_count"] != 558 or gr["excellon_microvia_count"] != 88:
        mismatches.append(f"B1 drill counts mismatch: total={gr['excellon_hole_count']} pth={gr['excellon_pth_count']} hdi={gr['excellon_microvia_count']}")
    if (summ.get("checklist_pass"), summ.get("checklist_na"), summ.get("checklist_prefab_checkpoint"), summ.get("checklist_fail")) != (117, 14, 1, 0):
        mismatches.append(f"B1 checklist summary mismatch: {summ}")
    if abs(float(th["z_stack_mm"]["z_wc_mm"]) - 5.80) > 0.005:
        mismatches.append(f"B1 Z_WC={th['z_stack_mm']['z_wc_mm']} != 5.80")
    if abs(float(th["power_modes_ma"]["deep_sleep_uA"]["total_deep_sleep_uA"]) - 519.75) > 0.5:
        mismatches.append(f"B1 sleep={th['power_modes_ma']['deep_sleep_uA']['total_deep_sleep_uA']} != 519.75 uA")
    if abs(float(th["power_modes_ma"]["deep_sleep_uA"]["wifi6_itwt_active_push_sync_standby_uA"]) - 4187.75) > 1.0:
        mismatches.append(f"B1 iTWT={th['power_modes_ma']['deep_sleep_uA']['wifi6_itwt_active_push_sync_standby_uA']} != 4187.75 uA")
    if abs(float(th["power_modes_ma"]["active_reading_epd_idle_mA"]) - 21.82) > 0.05:
        mismatches.append(f"B1 active_reading={th['power_modes_ma']['active_reading_epd_idle_mA']} != 21.82 mA")

    bom_rows = list(csv.DictReader((bdir / "bom.csv").open()))
    pcba_rows = list(csv.DictReader((bdir / "bom_pcba.csv").open()))
    panel = json.loads((bdir / "cam_panel/panel_manifest.json").read_text())
    comm_pop = [r for r in bom_rows if r["Populate"] == "YES" and r["Designators"] != "U1"]
    comm_lcsc = [r for r in comm_pop if r["LCSC_PN"].startswith("C")]
    u1_pcba = [r for r in pcba_rows if r["Designator"] == "U1"]
    bare_pcba = [r for r in pcba_rows if "J_BAT" in r["Designator"] or "J_DBG" in r["Designator"]]
    panel_drls = [k for k in panel.get("files", {}) if k.endswith(".drl")]
    if len(bom_rows) != 75 or len(comm_pop) != 70 or len(comm_lcsc) != 69:
        mismatches.append(f"B1 bom.csv stats mismatch: lines={len(bom_rows)}, comm_pop={len(comm_pop)}, comm_lcsc={len(comm_lcsc)}")
    if len(pcba_rows) != 73 or not u1_pcba or u1_pcba[0]["Populate"] != "CONSIGNED_YES" or bare_pcba:
        mismatches.append("B1 bom_pcba.csv mismatch (expected 73 lines, U1=CONSIGNED_YES, J_BAT/J_DBG excluded)")
    if (
        panel.get("rev") != "REV K"
        or panel.get("array_layout") != "2x1"
        or len(panel.get("mouse_bite_tabs", [])) != 8
        or float(panel.get("board_copper_cut_area_mm2", -1)) != 0.0
        or len(panel_drls) != 5
        or panel.get("cpl_placement_count") != 400
        or not panel.get("tab_clearance_audit_pass")
        or float(panel.get("min_tab_forbidden_clearance_mm", 0)) < 2.00
    ):
        mismatches.append(f"B1 outward 8-tab 2x1 panel_manifest mismatch: rev={panel.get('rev')} tabs={len(panel.get('mouse_bite_tabs', []))} drls={len(panel_drls)} cpl={panel.get('cpl_placement_count')}")

    # 6. Two-Hop Signed Stage-A Verifier (30,800 B @ 0x6006_0000, Loader=4, SignatureInFlash Ed25519ph [boot1 Slot-3 dev -> x4p1], dual-slot A/B 0x6016_0000..3F 32B staged RRAM, 37-CSR VexRiscvAxi4 whitelist [0 PMP CSRs]) + Stage-B HSM-Signed FW (68,572 B @ 0x6006_8000, App=0x100000, 0 Stage-B RRAM writers, 177/177 symbols) + 7/7 Lean-Verified Silicon Kernels + 23/23 Suites
    b0_meta = bao_ver.get("boot0_rom_build", {})
    b0_sm = b0_meta.get("signing_metadata", {})
    rv_meta = bao_ver.get("rv32imac_build", {})
    sm = rv_meta.get("signing_metadata", {})
    hm = bao_ver.get("host_mock_verification", {})
    kernels = rv_meta.get("verified_silicon_kernels_7_of_7", {})
    c_b0 = b1_sec.get("boot0_rom", {})
    sf = b1_sec.get("signed_firmware", {})

    boot0_bin_bytes = (ROOT / "fw/baochip1x/bao_boot0_rom.bin").read_bytes()
    boot0_elf_bytes = (ROOT / "fw/baochip1x/bao_boot0_rom.elf").read_bytes()
    app_bin_bytes = (ROOT / "fw/baochip1x/bao_x4p_firmware.bin").read_bytes()
    app_elf_bytes = (ROOT / "fw/baochip1x/bao_x4p_firmware.elf").read_bytes()
    boot0_sha = hashlib.sha256(boot0_bin_bytes).hexdigest()
    boot0_elf_sha = hashlib.sha256(boot0_elf_bytes).hexdigest()
    app_sha = hashlib.sha256(app_bin_bytes).hexdigest()
    app_elf_sha = hashlib.sha256(app_elf_bytes).hexdigest()

    b0_sig_ok, b0_sig_msg = verify_bao_signature_in_flash(
        boot0_bin_bytes,
        expected_func_code=4,
        expected_signing_pubkey_hex=EXPECTED_XOUS_BOOT1_DEV_SLOT3_PUBKEY_HEX,
        expected_embed_pubkey_hex=EXPECTED_HSM_PUBKEY_HEX,
        expected_embed_tag=b"x4p1",
    )
    app_sig_ok, app_sig_msg = verify_bao_signature_in_flash(
        app_bin_bytes,
        expected_func_code=0x00100000,
        expected_signing_pubkey_hex=EXPECTED_HSM_PUBKEY_HEX,
        expected_embed_pubkey_hex=EXPECTED_HSM_PUBKEY_HEX,
        expected_embed_tag=b"x4p1",
    )
    if not b0_sig_ok:
        mismatches.append(f"B1 Stage-A bao_boot0_rom.bin Two-Hop SignatureInFlash Ed25519ph failed: {b0_sig_msg}")
    if not app_sig_ok:
        mismatches.append(f"B1 Stage-B bao_x4p_firmware.bin Two-Hop SignatureInFlash Ed25519ph failed: {app_sig_msg}")

    csr_aud = bao_ver.get("vexriscv_axi4_csr_whitelist_audit", {})
    if (
        len(boot0_bin_bytes) != 30800
        or len(boot0_elf_bytes) != 49984
        or boot0_sha != EXPECTED_BAO_BOOT0_SHA256
        or boot0_elf_sha != EXPECTED_BAO_BOOT0_ELF_SHA256
        or boot0_sha != b0_meta.get("bin_sha256")
        or boot0_sha != c_b0.get("sha256")
        or c_b0.get("total_bytes") != 30800
        or b0_meta.get("base_addr_hex") != "0x60060000"
        or b0_meta.get("entry_trampoline_addr_hex") != "0x60060300"
        or b0_meta.get("boot0_start_addr_hex") != "0x60060400"
        or c_b0.get("base_addr") != "0x60060000"
        or c_b0.get("entry_addr") != "0x60060300"
        or c_b0.get("start_addr") != "0x60060400"
        or b0_meta.get("nv_antirollback_addr_hex") != "0x60160000"
        or b0_meta.get("nv_antirollback_slot_b_hex") != "0x60160020"
        or b0_meta.get("nv_antirollback_journal_bytes") != 64
        or c_b0.get("nv_antirollback_addr") != "0x60160000"
        or c_b0.get("nv_antirollback_slot_b_addr") != "0x60160020"
        or b0_meta.get("pmp_csrs_accessed") != 0
        or csr_aud.get("whitelist_count") != 37
        or not csr_aud.get("stage_a_boot0_rom_elf", {}).get("pass")
        or not csr_aud.get("stage_b_x4p_firmware_elf", {}).get("pass")
        or not b0_meta.get("address_tamper_audit", {}).get("pass")
        or b0_sm.get("sigblock_len") != 768
        or b0_sm.get("unsigned_len") != 132
        or b0_sm.get("function_code_int") != 4
        or b0_sm.get("signing_pubkey_hex") != EXPECTED_XOUS_BOOT1_DEV_SLOT3_PUBKEY_HEX
        or b0_sm.get("embedded_pubkey0_hex") != EXPECTED_HSM_PUBKEY_HEX
        or b0_sm.get("embedded_pubkey0_tag") != "x4p1"
    ):
        mismatches.append("B1 Stage-A bao_boot0_rom.bin (30,800 B @ 0x6006_0000, Two-Hop SignatureInFlash Loader=4, dual-slot 0x6016_0000..3F anti-rollback, 37-CSR VexRiscvAxi4 whitelist) metadata or SHA-256 mismatch")

    if (
        hm.get("suites_passed") != 23
        or hm.get("suites_failed") != 0
        or len(app_bin_bytes) != 68572
        or len(app_elf_bytes) != 108496
        or app_sha != EXPECTED_BAO_APP_SHA256
        or app_elf_sha != EXPECTED_BAO_APP_ELF_SHA256
        or sm.get("total_bin_size") != 68572
        or sf.get("total_bytes") != 68572
        or sm.get("sigblock_len") != 768
        or sm.get("unsigned_len") != 132
        or sm.get("signed_len") != 68440
        or sm.get("function_code") != "0x00100000"
        or rv_meta.get("stage_b_slot_base_hex") != "0x60068000"
        or rv_meta.get("stage_b_entry_addr_hex") != "0x60068300"
        or rv_meta.get("stage_b_start_addr_hex") != "0x60068400"
        or rv_meta.get("stage_b_allowed_function_codes_hex") != ["0x00100000", "0x00100001"]
        or rv_meta.get("stage_b_rram_writer_symbols_linked") != 0
        or rv_meta.get("pmp_csrs_accessed") != 0
        or sf.get("base_addr") != "0x60068000"
        or sf.get("entry_addr") != "0x60068300"
        or sf.get("start_addr") != "0x60068400"
        or sf.get("function_code") != "0x00100000"
        or sf.get("asan_ubsan_suites_passed") != 23
        or rv_meta.get("public_driver_functions_total") != 177
        or rv_meta.get("public_driver_functions_linked") != 177
        or sf.get("public_driver_functions_linked") != 177
        or sm.get("signing_pubkey_hex") != EXPECTED_HSM_PUBKEY_HEX
        or sm.get("embedded_pubkey0_tag") != "x4p1"
        or sm.get("ed25519_pubkey_hex") == FORBIDDEN_RFC8032_TEST1_PUBKEY_HEX
        or not sm.get("rfc8032_test1_key_rejected")
        or not rv_meta.get("makefile_no_default_key_enforced")
        or not rv_meta.get("no_silent_sim_key_fallback_enforced")
        or not rv_meta.get("zero_private_seed_in_repo")
        or not rv_meta.get("address_tamper_audit", {}).get("pass")
        or app_sha != sm.get("signed_bin_sha256")
        or app_sha != sf.get("sha256")
    ):
        mismatches.append("B1 23/23 signed Stage-B bao_x4p_firmware.bin (68,572 B @ 0x6006_8000, SignatureInFlash App=0x100000, 0 Stage-B RRAM writers, 177/177 symbols) or 'x4p1' HSM key metadata mismatch")

    if len(kernels) != 7:
        mismatches.append(f"B1 expected 7/7 verified silicon kernels, found {len(kernels)}")
    for kname, kinfo in kernels.items():
        kbytes = bytes.fromhex(kinfo["bytes_hex"])
        app_off = int(kinfo["app_bin_offset_hex"], 16)
        b0_off = int(kinfo["boot0_bin_offset_hex"], 16)
        if app_bin_bytes[app_off : app_off + len(kbytes)] != kbytes:
            mismatches.append(f"B1 kernel {kname} bytes mismatch in bao_x4p_firmware.bin @ {kinfo['app_bin_offset_hex']}")
        if boot0_bin_bytes[b0_off : b0_off + len(kbytes)] != kbytes:
            mismatches.append(f"B1 kernel {kname} bytes mismatch in bao_boot0_rom.bin @ {kinfo['boot0_bin_offset_hex']}")

    return {
        "check": "board1_contract_vs_netlist",
        "pass": len(mismatches) == 0,
        "netlist_sha256": nl_sha256,
        "u1_gpios_checked": checked_u1,
        "c5_pins_checked": checked_c5,
        "gerber_polygon_netlist_pass": drc["gerber_readback"]["gerber_netlist"]["pass"],
        "ipc_d_356a_verified": True,
        "bom_pcba_lines": len(pcba_rows),
        "panel_tabs": len(panel.get("mouse_bite_tabs", [])),
        "panel_min_tab_clearance_mm": panel.get("min_tab_forbidden_clearance_mm"),
        "boot0_rom_bytes": len(boot0_bin_bytes),
        "signed_app_bytes": len(app_bin_bytes),
        "verified_kernels_verbatim": len(kernels),
        "bao_fw_suites_passed": hm.get("suites_passed"),
        "mismatches": mismatches,
    }


def check_board1_contract_vs_header(
    contract: Dict[str, Any], hdr_text: str, boot0_hdr_text: str, boot_stage_hdr_text: str, cw_hdr_text: str
) -> Dict[str, Any]:
    mismatches: List[str] = []
    b1 = contract["board_1_baoink_x4p_rev_e"]
    bao_c = b1["baochip1x_wlcsp71"]

    hdr_pins: Dict[str, str] = {}
    for m in re.finditer(r"#define\s+(PIN_\w+)\s+BAO_PIN\(BAO_PORT_([ABCF]),\s*(\d+)\)", hdr_text):
        hdr_pins[f"P{m.group(2)}{int(m.group(3))}"] = m.group(1)

    checked_pins = 0
    for pkey in ("port_c", "port_b", "port_a", "port_f"):
        for pname, info in bao_c[pkey].items():
            checked_pins += 1
            exp_net = info["net"]
            macro = hdr_pins.get(pname)
            if macro is None:
                mismatches.append(f"bao_x4p_board.h missing pin {pname} ({exp_net})")
            elif pname == "PC6" and exp_net == "NC_PC6":
                if "PIN_PC6_SPARE_NC" not in hdr_text:
                    mismatches.append("bao_x4p_board.h missing PIN_PC6_SPARE_NC alias for PC6=NC_PC6")
            elif pname == "PA6" and exp_net == "NC_PA6":
                if macro != "PIN_PA6_SPARE_NC":
                    mismatches.append(f"bao_x4p_board.h PA6={macro} != PIN_PA6_SPARE_NC (P14)")
            elif pname == "PF0" and exp_net == "BTN_PWR_SENSE_N":
                if macro != "PIN_AO_WAKE_N" or "BTN_PWR_SENSE_N" not in hdr_text:
                    mismatches.append(f"bao_x4p_board.h PF0={macro} missing direct BTN_PWR_SENSE_N AO wake (P14)")
            elif macro not in (f"PIN_{exp_net}", f"PIN_BAO_{exp_net}"):
                mismatches.append(f"bao_x4p_board.h {pname}: macro={macro} vs contract net={exp_net}")

    for flag_macro, exp_v in (
        ("BAO_BOARD_REV_G", 1),
        ("BAO_BOARD_REV_K", 1),
        ("BAO_BOARD_ALL_LOAD_SW_ACTIVE_HIGH", 1),
        ("BAO_BOARD_PERIPH_PWR_ACTIVE_HIGH", 1),
        ("BAO_BOARD_SD_PWR_ACTIVE_HIGH", 1),
        ("BAO_BOARD_TOUCH_PWR_ACTIVE_HIGH", 1),
        ("BAO_BOARD_WIFI_PWR_ACTIVE_HIGH", 1),
        ("BAO_BOARD_WIFI_AXC4T774_IOFF_ISO", 1),
        ("BAO_BOARD_PF1_WIFI_ITWT_AON_WAKE", 1),
        ("BAO_BOARD_HAS_EXT_PCF8563", 0),
    ):
        m = re.search(rf"#define\s+{flag_macro}\s+(\d+)u", hdr_text)
        if not m or int(m.group(1)) != exp_v:
            mismatches.append(f"bao_x4p_board.h missing hardware feature flag {flag_macro}={exp_v}u")
    for helper_fn in ("bao_power_set_rail_tps22919", "bao_wifi_park_isolated_pins_off"):
        if helper_fn not in hdr_text:
            mismatches.append(f"bao_x4p_board.h missing Rev K helper '{helper_fn}'")

    intcr_hdr = {
        int(m.group(2)): m.group(1)
        for m in re.finditer(r"#define\s+(BAO_INTCR_\w+)\s+(\d+)u", hdr_text)
    }
    checked_intcr = 0
    for idx_s, desc in bao_c["intcr_map"].items():
        idx = int(idx_s)
        checked_intcr += 1
        net = desc.split("(")[1].rstrip(")")
        if intcr_hdr.get(idx) != f"BAO_INTCR_{net}":
            mismatches.append(f"INTCR{idx}: header={intcr_hdr.get(idx)} vs contract=BAO_INTCR_{net}")

    clk_map = {
        "BAO_XOSC_HZ": b1["clocks_hz"]["xosc"],
        "BAO_FCLK_BIO_HZ": b1["clocks_hz"]["fclk_bio"],
        "BAO_ACLK_CPU_HZ": b1["clocks_hz"]["aclk_cpu"],
        "BAO_PCLK_APB_HZ": b1["clocks_hz"]["pclk_apb"],
        "BAO_PERCLK_UDMA_HZ": b1["clocks_hz"]["perclk_udma"],
        "BAO_SPI_MAX_HZ": b1["clocks_hz"]["spi_max"],
        "BAO_RTC_XTAL_HZ": b1["clocks_hz"]["rtc_xtal"],
    }
    for macro, exp_val in clk_map.items():
        m = re.search(rf"#define\s+{macro}\s+(\d+)u", hdr_text)
        if not m or int(m.group(1)) != exp_val:
            mismatches.append(f"Clock macro {macro}: expected {exp_val}")

    if "bao_pin_is_input_only" not in hdr_text or "p.pin == 5u || p.pin == 6u || p.pin == 7u" not in hdr_text:
        mismatches.append("bao_x4p_board.h missing PA5/PA6/PA7 input-only guard")
    if "p.pin == 0u || p.pin == 1u || p.pin == 4u || p.pin == 5u" not in hdr_text:
        mismatches.append("bao_x4p_board.h missing PF0/PF1/PF4/PF5 input-only guard")
    if "p.port == BAO_PORT_C && p.pin == 6u" not in hdr_text:
        mismatches.append("bao_x4p_board.h missing PC6 spare/NC input-only guard")
    if "bao_pin_is_open_drain_only" not in hdr_text or "p.port == BAO_PORT_C && p.pin == 13u" not in hdr_text:
        mismatches.append("bao_x4p_board.h missing PC13 open-drain-only guard")

    # R1R8b-H1: Hirose DM3NW-SF-PEJ Normally-Closed (NC) SD_CD polarity (1 = inserted, 0 = empty) across contract + fw/baochip1x
    b1_sd_cd_af = bao_c["port_c"]["PC10"].get("af", "")
    bao_sd_c_text = (ROOT / "fw/baochip1x/bao_sd_spi_bio_dma.c").read_text()
    if "1 = card inserted" not in b1_sd_cd_af or "DM3NW" not in b1_sd_cd_af or "0 = card inserted" in b1_sd_cd_af:
        mismatches.append(f"B1 contract PC10 SD_CD_N missing Hirose DM3NW NC polarity (1=inserted, 0=empty): {b1_sd_cd_af}")
    if "DM3NW" not in hdr_text or "1 = card inserted" not in hdr_text:
        mismatches.append("bao_x4p_board.h missing Hirose DM3NW NC SD_CD polarity comment (1 = card inserted, 0 = empty slot)")
    if "bao_gpio_read(PIN_SD_CD_N) != 0u" not in bao_sd_c_text or "DM3NW" not in bao_sd_c_text:
        mismatches.append("fw/baochip1x/bao_sd_spi_bio_dma.c missing Hirose DM3NW NC SD_CD polarity check (bao_gpio_read(PIN_SD_CD_N) != 0u)")

    for tok in (
        "bao_boot0_verify_and_handoff",
        "bao_boot0_rom_main",
        "bao_boot0_program_stage_b_rram",
        "bao_boot0_run_usb_dfu_loop",
        "0x6006_0000",
        "0x6006_0300",
        "0x6006_0400",
        "0x6006_8000",
        "0x6016_0000",
        "0x6016_0020",
        "x4p1",
        "SignatureInFlash",
        "Ed25519ph",
    ):
        if tok not in boot0_hdr_text:
            mismatches.append(f"bao_boot0_rom.h missing '{tok}'")
    for tok in (
        "BAO_SIG_UNSIGNED_LEN",
        "0x3000006Fu",
        "0x79756D79u",
        "0x42616F33u",
        "BAO_FUNC_LOADER",
        "BAO_FUNC_APP",
        "BAO_XOUS_BOOT1_DEV_SLOT3_PUBKEY",
        "bao_rram_write_32b_staged",
        "bao_ed25519ph_verify",
        "BHND",
    ):
        if tok not in boot_stage_hdr_text:
            mismatches.append(f"bao_boot_stage.h missing '{tok}'")
    for bad_tok in (
        "0x6005_0000",
        "0x60050000",
        "0x6006_7F00",
        "0x60067F00",
        "0x4002_00F0",
        "0x400200F0",
        "BAO_RRAM_WRLOCK_CFG",
        "bao_boot0_lock_stage_a_pmp",
    ):
        if bad_tok in boot0_hdr_text or bad_tok in boot_stage_hdr_text:
            mismatches.append(f"Baochip boot headers contain forbidden/removed reference '{bad_tok}'")

    for macro, exp_hex in (
        ("CW2017_REG_MODE_CONFIG", 0x08),
        ("CW2017_REG_SOC_ALERT", 0x0B),
        ("CW2017_CONFIG_UPDATE_FLG", 0x80),
        ("CW2017_REG_BATINFO", 0x10),
        ("CW2017_SIZE_BATINFO", 80),
    ):
        m = re.search(rf"#define\s+{macro}\s+(0x[0-9A-Fa-f]+|\d+)u", cw_hdr_text)
        if not m or int(m.group(1), 0) != exp_hex:
            mismatches.append(f"common_cw2017_regs.h {macro} expected {exp_hex}")

    return {
        "check": "board1_contract_vs_bao_x4p_board_h",
        "pass": len(mismatches) == 0,
        "pins_checked": checked_pins,
        "intcr_checked": checked_intcr,
        "clocks_checked": len(clk_map),
        "boot0_and_common_cw2017_checked": True,
        "mismatches": mismatches,
    }



__all__ = [k for k in list(globals()) if not (k.startswith('__') and k.endswith('__'))]
