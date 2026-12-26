#!/usr/bin/env python3
"""Deterministic ESP32-C5 (`ESP_CHIP_ID_ESP32C5 = 0x0017`) Bootable Image Packager & Independent Verifier.

Generates and independently verifies:
  1. `build/c5_2nd_stage_bootloader.bin` (@ flash `0x2000`, SRAM `0x4085_0000..0x4085_7FFF`)
  2. `build/partition_table.bin`         (@ flash `0x8000`, `3,072 B`, `0x50AA` entries + `0xEBEB` MD5)
  3. `build/c5_companion_firmware.bin`   (@ flash `0x10000` factory app, AND directly ROM-bootable @ `0x2000`,
                                          SRAM `0x4080_0000..0x4084_FFFF`)
  4. `build/flash_args` & `build/flash_args.json` (`esptool.py --chip esp32c5 write_flash @build/flash_args`)

Conforms 1:1 to upstream Espressif specifications:
  - `esp-idf/components/bootloader_support/include/esp_app_format.h`
  - `esp-idf/components/bootloader_support/include/esp_flash_partitions.h`
  - `esp-idf/components/esp_rom/esp32c5/esp_rom_caps.h` (`ESP_ROM_BOOTLOADER_OFFSET_FLASH = 0x2000`)
  - `esptool/bin_image.py` (`ESP32C5FirmwareImage`, 16-byte aligned `0xEF` XOR checksum + 32B SHA-256)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import struct
import subprocess
from pathlib import Path
from typing import Any

ESP_IMAGE_HEADER_MAGIC = 0xE9
ESP_CHIP_ID_ESP32C5 = 0x0017
ESP_IMAGE_SPI_MODE_DIO = 0x02
ESP_IMAGE_SPEED_40M_SIZE_4MB = 0x20  # low nibble 0x0 = DIV_2 (40 MHz), high nibble 0x2 = 4 MB
ESP_IMAGE_WP_PIN_DISABLED = 0xEE
ESP_CHECKSUM_MAGIC = 0xEF

ESP_PARTITION_MAGIC = 0x50AA
ESP_PARTITION_MAGIC_MD5 = 0xEBEB
ESP_PARTITION_TABLE_BIN_SIZE = 0x0C00  # 3,072 B

ESP32C5_BOOTLOADER_FLASH_OFFSET = 0x00002000
ESP32C5_PART_TABLE_FLASH_OFFSET = 0x00008000
ESP32C5_FACTORY_APP_FLASH_OFFSET = 0x00010000

ESP32C5_APP_SRAM_LOW = 0x40800000
ESP32C5_APP_SRAM_HIGH = 0x40850000
ESP32C5_BL_SRAM_LOW = 0x40850000
ESP32C5_BL_SRAM_HIGH = 0x40858000
ESP32C5_ROM_STACK_START = 0x4085E5A0

ELF_HEADER_FMT = "<16sHHIIIIIHHHHHH"
ELF_PHDR_FMT = "<IIIIIIII"
PT_LOAD = 1
EM_RISCV = 243

ESP_IMAGE_HDR_FMT = "<BBBBIB3sHBHH4sB"
ESP_SEG_HDR_FMT = "<II"
ESP_PART_ENTRY_FMT = "<HBBII16sI"

assert struct.calcsize(ESP_IMAGE_HDR_FMT) == 24
assert struct.calcsize(ESP_SEG_HDR_FMT) == 8
assert struct.calcsize(ESP_PART_ENTRY_FMT) == 32


def parse_rv32_elf_segments(elf_bytes: bytes) -> tuple[int, list[dict[str, Any]]]:
    """Parse 32-bit little-endian RISC-V ELF entrypoint and PT_LOAD segments (including memsz/BSS)."""
    if len(elf_bytes) < struct.calcsize(ELF_HEADER_FMT):
        raise ValueError("ELF too short")
    (
        e_ident,
        _e_type,
        e_machine,
        _e_version,
        e_entry,
        e_phoff,
        _e_shoff,
        _e_flags,
        _e_ehsize,
        e_phentsize,
        e_phnum,
        _e_shentsize,
        _e_shnum,
        _e_shstrndx,
    ) = struct.unpack_from(ELF_HEADER_FMT, elf_bytes, 0)

    if e_ident[:4] != b"\x7fELF" or e_ident[4] != 1 or e_ident[5] != 1 or e_machine != EM_RISCV:
        raise ValueError(f"Expected 32-bit LE RISC-V ELF, got ident={e_ident[:6]!r} machine={e_machine}")

    segments: list[dict[str, Any]] = []
    for idx in range(e_phnum):
        off = e_phoff + idx * e_phentsize
        p_type, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_flags, _p_align = struct.unpack_from(
            ELF_PHDR_FMT, elf_bytes, off
        )
        if p_type != PT_LOAD or p_memsz == 0:
            continue
        raw = elf_bytes[p_offset : p_offset + p_filesz] if p_filesz > 0 else b""
        if len(raw) != p_filesz:
            raise ValueError(f"Truncated PT_LOAD segment {idx}")
        if len(raw) % 4 != 0:
            raw += b"\x00" * (4 - (len(raw) % 4))
        load_addr = p_paddr if p_paddr != 0 else p_vaddr
        segments.append(
            {
                "load_addr": load_addr,
                "vaddr": p_vaddr,
                "filesz_padded": len(raw),
                "memsz": max(p_memsz, len(raw)),
                "flags": p_flags,
                "data": raw,
            }
        )
    segments.sort(key=lambda s: int(s["load_addr"]))
    return e_entry, segments


def pack_elf_to_esp32c5_image(
    elf_path: Path,
    out_bin_path: Path,
    sram_low: int,
    sram_high: int,
) -> dict[str, Any]:
    """Pack an RV32IMAC ELF into an official ESP32-C5 (`0xE9`, `chip_id=0x0017`) flashable binary."""
    elf_bytes = elf_path.read_bytes()
    entry_addr, all_segs = parse_rv32_elf_segments(elf_bytes)
    if not (sram_low <= entry_addr < sram_high):
        raise ValueError(
            f"{elf_path.name}: entry_addr 0x{entry_addr:08X} outside [0x{sram_low:08X}, 0x{sram_high:08X})"
        )

    load_segs = [s for s in all_segs if s["filesz_padded"] > 0]
    if not (1 <= len(load_segs) <= 16):
        raise ValueError(f"{elf_path.name}: invalid non-empty PT_LOAD count {len(load_segs)}")

    prev_end = sram_low
    for s in all_segs:
        la = int(s["load_addr"])
        msz = int(s["memsz"])
        if la % 4 != 0 or la < prev_end or (la + msz) > sram_high:
            raise ValueError(
                f"{elf_path.name}: segment [0x{la:08X}, 0x{la + msz:08X}) violates bounds "
                f"[0x{sram_low:08X}, 0x{sram_high:08X}) or overlaps prior segment end 0x{prev_end:08X}"
            )
        prev_end = la + msz

    hdr = struct.pack(
        ESP_IMAGE_HDR_FMT,
        ESP_IMAGE_HEADER_MAGIC,
        len(load_segs),
        ESP_IMAGE_SPI_MODE_DIO,
        ESP_IMAGE_SPEED_40M_SIZE_4MB,
        entry_addr,
        ESP_IMAGE_WP_PIN_DISABLED,
        b"\x00\x00\x00",
        ESP_CHIP_ID_ESP32C5,
        0x00,
        0x0000,
        0xFFFF,
        b"\x00\x00\x00\x00",
        0x01,  # hash_appended = 1 (32-byte SHA-256)
    )

    body = bytearray(hdr)
    xor_chk = ESP_CHECKSUM_MAGIC
    for s in load_segs:
        data: bytes = s["data"]
        body += struct.pack(ESP_SEG_HDR_FMT, int(s["load_addr"]), len(data))
        body += data
        for b in data:
            xor_chk ^= b

    # Official esptool 16-byte trailer alignment: (15 - (len(body) % 16)) zero pad bytes + 1 checksum byte
    pad_zeros = 15 - (len(body) % 16)
    body += b"\x00" * pad_zeros
    body.append(xor_chk)
    assert len(body) % 16 == 0, f"Unaligned body length {len(body)}"

    digest = hashlib.sha256(bytes(body)).digest()
    image_bytes = bytes(body) + digest
    out_bin_path.parent.mkdir(parents=True, exist_ok=True)
    out_bin_path.write_bytes(image_bytes)

    return {
        "elf_path": str(elf_path),
        "bin_path": str(out_bin_path),
        "size_bytes": len(image_bytes),
        "sha256": hashlib.sha256(image_bytes).hexdigest(),
        "appended_image_sha256": digest.hex(),
        "xor_checksum_hex": f"0x{xor_chk:02X}",
        "entry_addr_hex": f"0x{entry_addr:08X}",
        "segment_count": len(load_segs),
        "memsz_high_watermark_hex": f"0x{prev_end:08X}",
    }


def build_partition_table(out_bin_path: Path) -> dict[str, Any]:
    """Emit official 3,072-byte Espressif binary partition table (@ 0x8000) with 0xEBEB MD5 record."""
    entries_spec = [
        # (name, type, subtype, offset, size, flags)
        ("nvs", 0x01, 0x02, 0x00009000, 0x00006000, 0),
        ("phy_init", 0x01, 0x01, 0x0000F000, 0x00001000, 0),
        ("factory", 0x00, 0x00, ESP32C5_FACTORY_APP_FLASH_OFFSET, 0x00100000, 0),
    ]
    raw_entries = bytearray()
    for name, ptype, subtype, offset, size, flags in entries_spec:
        label_bytes = name.encode("ascii")[:15].ljust(16, b"\x00")
        raw_entries += struct.pack(
            ESP_PART_ENTRY_FMT,
            ESP_PARTITION_MAGIC,
            ptype,
            subtype,
            offset,
            size,
            label_bytes,
            flags,
        )

    md5_digest = hashlib.md5(bytes(raw_entries)).digest()
    md5_record = struct.pack("<H14s16s", ESP_PARTITION_MAGIC_MD5, b"\xFF" * 14, md5_digest)
    assert len(md5_record) == 32

    table = bytes(raw_entries) + md5_record
    if len(table) > ESP_PARTITION_TABLE_BIN_SIZE:
        raise ValueError("Partition table exceeds 3,072 bytes")
    table += b"\xFF" * (ESP_PARTITION_TABLE_BIN_SIZE - len(table))

    out_bin_path.parent.mkdir(parents=True, exist_ok=True)
    out_bin_path.write_bytes(table)
    return {
        "bin_path": str(out_bin_path),
        "size_bytes": len(table),
        "sha256": hashlib.sha256(table).hexdigest(),
        "entries_md5": md5_digest.hex(),
        "partitions": [
            {
                "label": n,
                "type_hex": f"0x{t:02X}",
                "subtype_hex": f"0x{st:02X}",
                "offset_hex": f"0x{off:08X}",
                "size_bytes": sz,
            }
            for (n, t, st, off, sz, _fl) in entries_spec
        ],
    }


def write_flash_manifests(
    out_dir: Path,
    app_bin_name: str = "c5_companion_firmware.bin",
    manifest_suffix: str = "",
) -> dict[str, str]:
    """Write ready-to-run `flash_args` and `flash_args.json` for `esptool.py --chip esp32c5`."""
    args_filename = f"flash_args{manifest_suffix}"
    json_filename = f"flash_args{manifest_suffix}.json"
    flash_args_txt = (
        "--flash_mode dio --flash_freq 40m --flash_size 4MB\n"
        f"0x{ESP32C5_BOOTLOADER_FLASH_OFFSET:x} c5_2nd_stage_bootloader.bin\n"
        f"0x{ESP32C5_PART_TABLE_FLASH_OFFSET:x} partition_table.bin\n"
        f"0x{ESP32C5_FACTORY_APP_FLASH_OFFSET:x} {app_bin_name}\n"
    )
    flash_args_path = out_dir / args_filename
    flash_args_path.write_text(flash_args_txt, encoding="utf-8")

    flash_args_json = {
        "write_flash_args": ["--flash_mode", "dio", "--flash_freq", "40m", "--flash_size", "4MB"],
        "flash_settings": {
            "flash_mode": "dio",
            "flash_freq": "40m",
            "flash_size": "4MB",
        },
        "flash_files": {
            f"0x{ESP32C5_BOOTLOADER_FLASH_OFFSET:x}": "c5_2nd_stage_bootloader.bin",
            f"0x{ESP32C5_PART_TABLE_FLASH_OFFSET:x}": "partition_table.bin",
            f"0x{ESP32C5_FACTORY_APP_FLASH_OFFSET:x}": app_bin_name,
        },
        "bootloader": {
            "offset": f"0x{ESP32C5_BOOTLOADER_FLASH_OFFSET:x}",
            "file": "c5_2nd_stage_bootloader.bin",
            "encrypted": "false",
        },
        "partition-table": {
            "offset": f"0x{ESP32C5_PART_TABLE_FLASH_OFFSET:x}",
            "file": "partition_table.bin",
            "encrypted": "false",
        },
        "app": {
            "offset": f"0x{ESP32C5_FACTORY_APP_FLASH_OFFSET:x}",
            "file": app_bin_name,
            "encrypted": "false",
        },
        "extra_esptool_args": {
            "after": "hard_reset",
            "before": "default_reset",
            "stub": True,
            "chip": "esp32c5",
        },
        "esptool_command": (
            f"esptool.py --chip esp32c5 --port /dev/ttyACM0 --baud 460800 "
            f"write_flash @build/{args_filename}"
        ),
    }
    flash_json_path = out_dir / json_filename
    flash_json_path.write_text(json.dumps(flash_args_json, indent=2) + "\n", encoding="utf-8")
    return {
        "flash_args_path": str(flash_args_path),
        "flash_args_json_path": str(flash_json_path),
    }


def esp_image_verify(
    bin_path: Path,
    expected_sram_low: int,
    expected_sram_high: int,
) -> dict[str, Any]:
    """Independent byte-level `esp_image_header_t` + segment range + 0xEF XOR + SHA-256 verifier."""
    raw = bin_path.read_bytes()
    if len(raw) < 24 + 8 + 16 + 32:
        raise AssertionError(f"{bin_path.name}: image too small ({len(raw)} B)")

    (
        magic,
        seg_count,
        spi_mode,
        spi_speed_size,
        entry_addr,
        wp_pin,
        spi_pin_drv,
        chip_id,
        min_rev,
        min_rev_full,
        max_rev_full,
        reserved,
        hash_appended,
    ) = struct.unpack_from(ESP_IMAGE_HDR_FMT, raw, 0)

    assert magic == ESP_IMAGE_HEADER_MAGIC, f"{bin_path.name}: bad magic 0x{magic:02X}"
    assert 1 <= seg_count <= 16, f"{bin_path.name}: invalid segment_count={seg_count}"
    assert spi_mode == ESP_IMAGE_SPI_MODE_DIO, f"{bin_path.name}: expected DIO (0x02), got 0x{spi_mode:02X}"
    assert spi_speed_size == ESP_IMAGE_SPEED_40M_SIZE_4MB, (
        f"{bin_path.name}: expected speed_size=0x20 (4MB/40MHz), got 0x{spi_speed_size:02X}"
    )
    assert wp_pin == ESP_IMAGE_WP_PIN_DISABLED, f"{bin_path.name}: expected wp_pin=0xEE, got 0x{wp_pin:02X}"
    assert spi_pin_drv == b"\x00\x00\x00", f"{bin_path.name}: non-zero spi_pin_drv"
    assert chip_id == ESP_CHIP_ID_ESP32C5, (
        f"{bin_path.name}: wrong chip_id 0x{chip_id:04X} (expected ESP32-C5 0x0017)"
    )
    assert min_rev == 0 and min_rev_full == 0 and max_rev_full == 0xFFFF, "unexpected chip rev bounds"
    assert reserved == b"\x00\x00\x00\x00", f"{bin_path.name}: non-zero reserved header bytes"
    assert hash_appended == 1, f"{bin_path.name}: hash_appended must be 1"
    assert expected_sram_low <= entry_addr < expected_sram_high, (
        f"{bin_path.name}: entry 0x{entry_addr:08X} outside [0x{expected_sram_low:08X}, 0x{expected_sram_high:08X})"
    )

    body_without_hash = raw[:-32]
    appended_sha256 = raw[-32:]
    assert len(body_without_hash) % 16 == 0, (
        f"{bin_path.name}: pre-SHA256 length {len(body_without_hash)} is not 16-byte aligned"
    )
    calc_sha256 = hashlib.sha256(body_without_hash).digest()
    assert calc_sha256 == appended_sha256, (
        f"{bin_path.name}: SHA-256 mismatch (got {appended_sha256.hex()}, expected {calc_sha256.hex()})"
    )

    pos = 24
    xor_chk = ESP_CHECKSUM_MAGIC
    segments_verified: list[dict[str, Any]] = []
    for s_idx in range(seg_count):
        assert pos + 8 <= len(body_without_hash), f"{bin_path.name}: truncated segment {s_idx} header"
        load_addr, data_len = struct.unpack_from(ESP_SEG_HDR_FMT, body_without_hash, pos)
        pos += 8
        assert data_len > 0 and (data_len % 4) == 0, f"{bin_path.name}: seg {s_idx} unaligned len {data_len}"
        assert (load_addr % 4) == 0, f"{bin_path.name}: seg {s_idx} unaligned addr 0x{load_addr:08X}"
        assert expected_sram_low <= load_addr and (load_addr + data_len) <= expected_sram_high, (
            f"{bin_path.name}: seg {s_idx} [0x{load_addr:08X}, 0x{load_addr + data_len:08X}) "
            f"outside [0x{expected_sram_low:08X}, 0x{expected_sram_high:08X})"
        )
        assert (load_addr + data_len) < ESP32C5_ROM_STACK_START, (
            f"{bin_path.name}: seg {s_idx} reaches SOC_ROM_STACK_START (0x4085E5A0)"
        )
        assert pos + data_len < len(body_without_hash), f"{bin_path.name}: seg {s_idx} overruns body"
        seg_payload = body_without_hash[pos : pos + data_len]
        for b in seg_payload:
            xor_chk ^= b
        pos += data_len
        segments_verified.append(
            {
                "index": s_idx,
                "load_addr": load_addr,
                "load_addr_hex": f"0x{load_addr:08X}",
                "end_addr": load_addr + data_len,
                "end_addr_hex": f"0x{load_addr + data_len:08X}",
                "data_len": data_len,
            }
        )

    expected_pad = 15 - (pos % 16)
    assert pos + expected_pad + 1 == len(body_without_hash), (
        f"{bin_path.name}: unexpected padding bytes ({len(body_without_hash) - pos - 1} vs {expected_pad})"
    )
    assert body_without_hash[pos : pos + expected_pad] == (b"\x00" * expected_pad), (
        f"{bin_path.name}: non-zero alignment padding"
    )
    stored_chk = body_without_hash[-1]
    assert stored_chk == xor_chk, (
        f"{bin_path.name}: 0xEF XOR checksum mismatch (stored=0x{stored_chk:02X}, computed=0x{xor_chk:02X})"
    )

    # Optional external `esptool image_info` cross-check if esptool is installed on the host
    esptool_bin = shutil.which("esptool.py") or shutil.which("esptool")
    esptool_checked = False
    if esptool_bin:
        res = subprocess.run(
            [esptool_bin, "--chip", "esp32c5", "image_info", str(bin_path)],
            capture_output=True,
            text=True,
        )
        assert res.returncode == 0, f"esptool image_info failed on {bin_path}:\n{res.stdout}\n{res.stderr}"
        esptool_checked = True

    return {
        "valid": True,
        "magic_hex": f"0x{magic:02X}",
        "chip_id_hex": f"0x{chip_id:04X}",
        "entry_addr_hex": f"0x{entry_addr:08X}",
        "segment_count": seg_count,
        "segments": segments_verified,
        "xor_checksum_hex": f"0x{stored_chk:02X}",
        "body_sha256": appended_sha256.hex(),
        "file_sha256": hashlib.sha256(raw).hexdigest(),
        "size_bytes": len(raw),
        "esptool_cli_verified": esptool_checked,
    }


def verify_partition_table(part_bin_path: Path) -> dict[str, Any]:
    """Independently verify `partition_table.bin` (`0x50AA` entries, `0xEBEB` MD5 digest, `0xFF` tail)."""
    raw = part_bin_path.read_bytes()
    assert len(raw) == ESP_PARTITION_TABLE_BIN_SIZE, (
        f"Expected {ESP_PARTITION_TABLE_BIN_SIZE} B partition table, got {len(raw)} B"
    )

    pos = 0
    entries: list[dict[str, Any]] = []
    md5_verified = False
    while pos + 32 <= len(raw):
        magic = struct.unpack_from("<H", raw, pos)[0]
        if magic == ESP_PARTITION_MAGIC_MD5:
            assert raw[pos + 2 : pos + 16] == (b"\xFF" * 14), "Invalid MD5 record reserved bytes"
            stored_md5 = raw[pos + 16 : pos + 32]
            calc_md5 = hashlib.md5(raw[:pos]).digest()
            assert stored_md5 == calc_md5, (
                f"Partition table MD5 mismatch: stored={stored_md5.hex()} calc={calc_md5.hex()}"
            )
            md5_verified = True
            pos += 32
            break
        assert magic == ESP_PARTITION_MAGIC, f"Unexpected partition record magic 0x{magic:04X} at +{pos}"
        _m, ptype, subtype, offset, size, label_raw, flags = struct.unpack_from(ESP_PART_ENTRY_FMT, raw, pos)
        label = label_raw.split(b"\x00", 1)[0].decode("ascii")
        entries.append(
            {
                "label": label,
                "type": ptype,
                "subtype": subtype,
                "offset": offset,
                "size": size,
                "flags": flags,
            }
        )
        pos += 32

    assert md5_verified, "Partition table missing 0xEBEB MD5 checksum record!"
    assert raw[pos:] == b"\xFF" * (len(raw) - pos), "Partition table tail after MD5 record must be 0xFF"
    factory = [e for e in entries if e["type"] == 0x00 and e["subtype"] == 0x00 and e["label"] == "factory"]
    assert len(factory) == 1 and factory[0]["offset"] == ESP32C5_FACTORY_APP_FLASH_OFFSET, (
        f"Missing or misplaced factory app partition: {entries}"
    )
    return {
        "valid": True,
        "md5_verified": True,
        "entry_count": len(entries),
        "factory_offset_hex": f"0x{factory[0]['offset']:08X}",
        "factory_size_bytes": factory[0]["size"],
    }


def verify_non_overlapping_bootloader_and_app(
    bl_elf_path: Path,
    bl_verify: dict[str, Any],
    app_elf_path: Path,
    app_verify: dict[str, Any],
    part_verify: dict[str, Any],
) -> dict[str, Any]:
    """Verify 100% disjoint SRAM footprints (including .bss!) and flash partition offsets."""
    _, bl_elf_segs = parse_rv32_elf_segments(bl_elf_path.read_bytes())
    _, app_elf_segs = parse_rv32_elf_segments(app_elf_path.read_bytes())

    bl_min = min(int(s["load_addr"]) for s in bl_elf_segs)
    bl_max = max(int(s["load_addr"]) + int(s["memsz"]) for s in bl_elf_segs)
    app_min = min(int(s["load_addr"]) for s in app_elf_segs)
    app_max = max(int(s["load_addr"]) + int(s["memsz"]) for s in app_elf_segs)

    assert ESP32C5_APP_SRAM_LOW <= app_min and app_max <= ESP32C5_APP_SRAM_HIGH, (
        f"App SRAM+BSS [0x{app_min:08X}, 0x{app_max:08X}) outside [0x40800000, 0x40850000)"
    )
    assert ESP32C5_BL_SRAM_LOW <= bl_min and bl_max <= ESP32C5_BL_SRAM_HIGH, (
        f"Bootloader SRAM+BSS [0x{bl_min:08X}, 0x{bl_max:08X}) outside [0x40850000, 0x40858000)"
    )
    assert app_max <= bl_min, (
        f"SRAM overlap between App end 0x{app_max:08X} and Bootloader start 0x{bl_min:08X}!"
    )
    assert bl_max < ESP32C5_ROM_STACK_START, (
        f"Bootloader end 0x{bl_max:08X} reaches SOC_ROM_STACK_START 0x{ESP32C5_ROM_STACK_START:08X}!"
    )

    # Verify flash image non-overlap across 0x2000 (BL), 0x8000 (partitions), 0x10000 (factory app)
    assert ESP32C5_BOOTLOADER_FLASH_OFFSET + int(bl_verify["size_bytes"]) <= ESP32C5_PART_TABLE_FLASH_OFFSET, (
        "2nd-stage bootloader @ 0x2000 overruns partition table @ 0x8000!"
    )
    assert int(app_verify["size_bytes"]) <= int(part_verify["factory_size_bytes"]), (
        "Factory app binary exceeds factory partition size!"
    )

    return {
        "non_overlapping": True,
        "app_sram_span_hex": [f"0x{app_min:08X}", f"0x{app_max:08X}"],
        "bootloader_sram_span_hex": [f"0x{bl_min:08X}", f"0x{bl_max:08X}"],
        "rom_stack_start_hex": f"0x{ESP32C5_ROM_STACK_START:08X}",
        "flash_layout_non_overlapping": True,
    }


def package_and_verify_all(
    bl_elf: Path,
    app_elf: Path,
    out_dir: Path,
    app_b1_elf: Path | None = None,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    bl_bin = out_dir / "c5_2nd_stage_bootloader.bin"
    part_bin = out_dir / "partition_table.bin"
    app_bin = out_dir / "c5_companion_firmware.bin"
    app_b2_bin = out_dir / "c5_companion_b2_ttink.bin"

    pack_elf_to_esp32c5_image(bl_elf, bl_bin, ESP32C5_BL_SRAM_LOW, ESP32C5_BL_SRAM_HIGH)
    build_partition_table(part_bin)
    pack_elf_to_esp32c5_image(app_elf, app_bin, ESP32C5_APP_SRAM_LOW, ESP32C5_APP_SRAM_HIGH)
    pack_elf_to_esp32c5_image(app_elf, app_b2_bin, ESP32C5_APP_SRAM_LOW, ESP32C5_APP_SRAM_HIGH)
    manifests = write_flash_manifests(out_dir, "c5_companion_firmware.bin", "")

    bl_ver = esp_image_verify(bl_bin, ESP32C5_BL_SRAM_LOW, ESP32C5_BL_SRAM_HIGH)
    part_ver = verify_partition_table(part_bin)
    app_ver = esp_image_verify(app_bin, ESP32C5_APP_SRAM_LOW, ESP32C5_APP_SRAM_HIGH)
    app_b2_ver = esp_image_verify(app_b2_bin, ESP32C5_APP_SRAM_LOW, ESP32C5_APP_SRAM_HIGH)
    assert app_bin.read_bytes() == app_b2_bin.read_bytes(), (
        "Board-2 c5_companion_firmware.bin and c5_companion_b2_ttink.bin must be byte-identical!"
    )
    overlap_ver = verify_non_overlapping_bootloader_and_app(bl_elf, bl_ver, app_elf, app_ver, part_ver)

    result: dict[str, Any] = {
        "bootloader_2nd_stage": bl_ver,
        "partition_table": part_ver,
        "factory_app": app_ver,
        "factory_app_b2_ttink": app_b2_ver,
        "sram_and_flash_isolation": overlap_ver,
        "flash_manifests": manifests,
    }

    if app_b1_elf is not None:
        app_b1_bin = out_dir / "c5_companion_b1_baoink.bin"
        pack_elf_to_esp32c5_image(app_b1_elf, app_b1_bin, ESP32C5_APP_SRAM_LOW, ESP32C5_APP_SRAM_HIGH)
        b1_manifests = write_flash_manifests(out_dir, "c5_companion_b1_baoink.bin", "_b1")
        app_b1_ver = esp_image_verify(app_b1_bin, ESP32C5_APP_SRAM_LOW, ESP32C5_APP_SRAM_HIGH)
        overlap_b1_ver = verify_non_overlapping_bootloader_and_app(
            bl_elf, bl_ver, app_b1_elf, app_b1_ver, part_ver
        )
        result["factory_app_b1_baoink"] = app_b1_ver
        result["sram_and_flash_isolation_b1"] = overlap_b1_ver
        result["flash_manifests_b1"] = b1_manifests

    return result


def main() -> None:
    ap = argparse.ArgumentParser(description="Package & verify bootable ESP32-C5 flash artifacts.")
    ap.add_argument("--bootloader-elf", required=True, type=Path)
    ap.add_argument("--app-elf", required=True, type=Path)
    ap.add_argument("--app-b1-elf", required=False, default=None, type=Path)
    ap.add_argument("--out-dir", required=True, type=Path)
    args = ap.parse_args()

    summary = package_and_verify_all(
        args.bootloader_elf.resolve(),
        args.app_elf.resolve(),
        args.out_dir.resolve(),
        args.app_b1_elf.resolve() if args.app_b1_elf else None,
    )
    print(
        f"[OK] ESP32-C5 bootable artifacts verified (chip_id=0x0017): "
        f"BL={summary['bootloader_2nd_stage']['size_bytes']} B @ 0x2000, "
        f"PART={summary['partition_table']['entry_count']} entries (3072 B) @ 0x8000, "
        f"APP={summary['factory_app']['size_bytes']} B @ 0x10000"
    )


if __name__ == "__main__":
    main()
