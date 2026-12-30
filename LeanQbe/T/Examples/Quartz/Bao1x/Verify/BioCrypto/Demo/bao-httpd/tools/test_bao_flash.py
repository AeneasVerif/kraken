#!/usr/bin/env python3
"""Unit & integration tests for bao_flash.py against mock UF2, mock /dev/bao-uf2, and mock boot1 REPL."""

from __future__ import annotations

import base64
import contextlib
import hashlib
import io
import os
import re
import select
import stat
import struct
import sys
import tempfile
import termios
import threading
import time
import unittest
from unittest import mock
import zlib
from typing import Dict, Iterator, List, Optional, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

import bao_flash as bf
import bao_usb_reboot_boot1 as burb

MOCK_BOOT0_SHA512 = "a" * 128
MOCK_BOOT1_SHA512 = "b" * 128

RAVENNA_V0916_AUDIT = """Board type reads as: Dabao
Boot partition is: Ok(PrimaryPartition)
Semver is: v0.9.16-2158-gff5cfa7b1
Description is: Alpha-1
Device serializer: 00000000-00000000-0000e500-e50000ff
Public serial number: CLW1RH
UUID: d180a63c-23949454-7b4410f8-41fc530c
Revocations:
Stage       key0     key1     key2     key3
boot0       enabled  enabled  enabled  enabled
boot1       enabled  enabled  enabled  enabled
next stage  enabled  enabled  enabled  enabled
Boot0: key 2 (beta)
Boot1: key 2 (beta)
Next stage: key 3 (dev )
== IN DEVELOPER MODE ==
In-system keys have NOT been generated
** System did not meet minimum requirements for security **"""


def make_uf2_block(
    target_addr: int,
    payload: bytes,
    block_no: int,
    num_blocks: int,
    *,
    family_id: int = bf.BAOCHIP_1X_UF2_FAMILY,
    magic0: int = bf.UF2_MAGIC_START0,
    magic1: int = bf.UF2_MAGIC_START1,
    magic_end: int = bf.UF2_MAGIC_END,
    flags: int = 0x00002000,
    payload_size_override: Optional[int] = None,
    trailing_pad_byte: int = 0x00,
) -> bytes:
    psize = len(payload) if payload_size_override is None else payload_size_override
    padded_data = payload + bytes([trailing_pad_byte]) * (bf.UF2_MAX_PAYLOAD - len(payload))
    return (
        struct.pack(
            "<8I",
            magic0,
            magic1,
            flags,
            target_addr,
            psize,
            block_no,
            num_blocks,
            family_id,
        )
        + padded_data[: bf.UF2_MAX_PAYLOAD]
        + struct.pack("<I", magic_end)
    )


def make_uf2_image(
    base_addr: int, payload: bytes, *, chunk_size: int = 256
) -> bytes:
    chunks = [
        payload[i : i + chunk_size] for i in range(0, len(payload), chunk_size)
    ]
    n = len(chunks)
    return b"".join(
        make_uf2_block(base_addr + i * chunk_size, c, i, n)
        for i, c in enumerate(chunks)
    )


# Public upstream Baochip-1x dev test key (from xous-core / mkuf2.py — NOT a secret).
_TEST_DEV_PKCS8_B64 = "MC4CAQAwBQYDK2VwBCIEIKindlyNoteThisIsADevKeyDontUseForProduction"


def _ed25519ph_sign_test(seed: bytes, message: bytes) -> bytes:
    h = hashlib.sha512(seed).digest()
    a_bytes = bytearray(h[:32])
    a_bytes[0] &= 248
    a_bytes[31] &= 127
    a_bytes[31] |= 64
    a = int.from_bytes(a_bytes, "little")
    prefix = h[32:]
    pk = bf._ed_point_encode(bf._ed_point_mul(a, bf._ED_G))
    ph = hashlib.sha512(message).digest()
    r = int.from_bytes(hashlib.sha512(bf._DOM2_ED25519PH + prefix + ph).digest(), "little") % bf._ED_L
    r_bytes = bf._ed_point_encode(bf._ed_point_mul(r, bf._ED_G))
    k = int.from_bytes(hashlib.sha512(bf._DOM2_ED25519PH + r_bytes + pk + ph).digest(), "little") % bf._ED_L
    s = (r + k * a) % bf._ED_L
    return r_bytes + s.to_bytes(32, "little")


def make_signed_uf2_image(code_payload: bytes, *, sign: bool = True, chunk_size: int = 256) -> bytes:
    """Build a genuine Ed25519ph-signed Baochip-1x `yumyBao3` UF2 image at 0x6006_0000."""
    signed_len = (bf.SIGBLOCK_LEN - bf.UNSIGNED_LEN) + len(code_payload)
    sealed = bytearray()
    sealed += struct.pack(
        "<6I",
        bf.SIG_VERSION,
        bf.SIG_MAGIC_WORD0,
        bf.SIG_MAGIC_WORD1,
        signed_len,
        bf.FUNC_BAREMETAL,
        bf.DEFAULT_ANTI_ROLLBACK,
    )
    sealed += bytes(16)  # min_semver
    sealed += bytes(16)  # semver
    sealed += bf._EXPECTED_PUBKEYS_RAW
    sealed += bytes(20)  # toolchain
    sealed += struct.pack("<2I", 0, 0)  # corrected_version, pq_enabled
    sealed += bytes(4 * 36)  # pubkeys_pq
    padding_len = bf.SIGBLOCK_LEN - bf.UNSIGNED_LEN - len(sealed)
    protected = bytes(sealed) + bytes(padding_len) + code_payload
    if sign:
        seed = base64.b64decode(_TEST_DEV_PKCS8_B64)[16:]
        sig = _ed25519ph_sign_test(seed, protected)
    else:
        sig = bytes(64)
    jal = struct.pack("<I", 0x3000006F)
    header = jal + sig + struct.pack("<I", 0) + bytes(60) + bytes(sealed) + bytes(padding_len)
    full = header + code_payload
    # Pad final UF2 block with zeros to chunk_size boundary (as mkuf2.py does)
    rem = len(full) % chunk_size
    if rem:
        full += bytes(chunk_size - rem)
    return make_uf2_image(bf.RRAM_SAFE_START, full, chunk_size=chunk_size)


def make_mock_baochip_msc_image(
    path: str,
    *,
    size: int = 16 * 1024 * 1024,
    mbr_sig: bytes = b"\x55\xaa",
    part_type: int = 0x0C,
    part_lba: int = 0x80,
    vbr_sig: bytes = b"\x55\xaa",
    vbr_fs: bytes = b"FAT32   ",
    volume_label: bytes = b"BAOCHIP    \x08",
) -> Tuple[bytes, bytes, bytes]:
    """Create a 16 MiB mock Baochip-1x virtual FAT32 MSC image matching fat32_base.rs."""
    mbr = bytearray(512)
    mbr[0x1C2] = part_type
    struct.pack_into("<I", mbr, 0x1C6, part_lba)
    mbr[510:512] = mbr_sig

    vbr = bytearray(512)
    vbr[0x52:0x5A] = vbr_fs
    vbr[510:512] = vbr_sig

    root = bytearray(512)
    root[: len(volume_label)] = volume_label

    with open(path, "wb") as f:
        f.truncate(size)
        f.seek(0x0)
        f.write(mbr)
        f.seek(0x10000)
        f.write(vbr)
        f.seek(0x410000)
        f.write(root)
    return bytes(mbr), bytes(vbr), bytes(root)


@contextlib.contextmanager
def mock_block_device_for(path: str, *, rdev: Optional[Tuple[int, int]] = None) -> Iterator[None]:
    """Patch os.fstat (and os.stat when rdev is set) so fds referring to `path` report S_IFBLK."""
    target_st = os.stat(path)
    real_fstat = os.fstat
    fake_rdev = os.makedev(rdev[0], rdev[1]) if rdev is not None else 0

    def _wrap_stat(st: os.stat_result) -> os.stat_result:
        if rdev is not None:
            m = mock.Mock(wraps=st)
            m.st_mode = stat.S_IFBLK | stat.S_IMODE(st.st_mode)
            m.st_rdev = fake_rdev
            return m
        return os.stat_result(
            (
                stat.S_IFBLK | stat.S_IMODE(st.st_mode),
                st.st_ino,
                st.st_dev,
                st.st_nlink,
                st.st_uid,
                st.st_gid,
                st.st_size,
                st.st_atime,
                st.st_mtime,
                st.st_ctime,
            )
        )

    def _fake_fstat(fd: int) -> os.stat_result:
        st = real_fstat(fd)
        if st.st_ino == target_st.st_ino and st.st_dev == target_st.st_dev:
            return _wrap_stat(st)
        return st

    with mock.patch("os.fstat", side_effect=_fake_fstat):
        yield


@contextlib.contextmanager
def mock_baochip_sysfs(
    *,
    cdc_rdev: Optional[Tuple[int, int]] = None,
    msc_rdev: Optional[Tuple[int, int]] = None,
    vid: str = bf.BAOCHIP_USB_VID,
    pid: str = bf.BAOCHIP_USB_PID,
) -> Iterator[str]:
    """Create a temporary sysfs root mapping given char/block rdevs to one Baochip USB device."""
    with tempfile.TemporaryDirectory() as td:
        sysfs = os.path.join(td, "sys")
        dev_char = os.path.join(sysfs, "dev", "char")
        dev_block = os.path.join(sysfs, "dev", "block")
        os.makedirs(dev_char)
        os.makedirs(dev_block)
        usb_dir = os.path.join(sysfs, "devices", "pci0000:00", "usb1", "1-2")
        os.makedirs(usb_dir)
        with open(os.path.join(usb_dir, "idVendor"), "w", encoding="ascii") as f:
            f.write(vid + "\n")
        with open(os.path.join(usb_dir, "idProduct"), "w", encoding="ascii") as f:
            f.write(pid + "\n")
        if cdc_rdev is not None:
            cdc_node = os.path.join(usb_dir, "1-2:1.0", "tty", "ttyACM0")
            os.makedirs(cdc_node)
            os.symlink(cdc_node, os.path.join(dev_char, f"{cdc_rdev[0]}:{cdc_rdev[1]}"))
        if msc_rdev is not None:
            msc_node = os.path.join(usb_dir, "1-2:1.2", "host1", "target1", "block", "sdb")
            os.makedirs(msc_node)
            os.symlink(msc_node, os.path.join(dev_block, f"{msc_rdev[0]}:{msc_rdev[1]}"))
        with mock.patch.object(bf, "_DEFAULT_SYSFS_ROOT", sysfs):
            yield sysfs


class MockBoot1Transport:
    """In-memory mock of `xous-core/bao1x-boot/boot1/src/repl.rs` (both 1-arg and 2-arg CRC modes)."""

    def __init__(
        self,
        *,
        board_type: str = "Dabao",
        bootwait: str = "Enable",
        altboot: str = "Ok(PrimaryPartition)",
        pc_loc: Optional[str] = "boot1",
        semver: Optional[str] = "0.10.2-mock",
        audit_include_boot_partition: bool = True,
        has_crc: bool = True,
        boot0_sha512: Optional[str] = MOCK_BOOT0_SHA512,
        boot1_sha512: Optional[str] = MOCK_BOOT1_SHA512,
        next_stage_valid: bool = True,
        inject_crc_error_on_block: Optional[int] = None,
        local_echo: bool = True,
    ) -> None:
        self.board_type = board_type
        self.bootwait = bootwait
        self.altboot = altboot
        self.pc_loc = pc_loc
        self.semver = semver
        self.audit_include_boot_partition = audit_include_boot_partition
        self.has_crc = has_crc
        self.boot0_sha512 = boot0_sha512
        self.boot1_sha512 = boot1_sha512
        self.next_stage_valid = next_stage_valid
        self.inject_crc_error_on_block = inject_crc_error_on_block
        self.local_echo = local_echo

        self.rx_line = bytearray()
        self.tx_buf = bytearray()
        self.rram: Dict[int, bytes] = {}
        self.commands_seen: List[str] = []
        self.uf2_calls = 0
        self.boot_called = False

    def _emit(self, text: str) -> None:
        self.tx_buf.extend(text.encode("utf-8"))

    def write_bytes(self, data: bytes) -> None:
        for b in data:
            if b == 0x0D:  # '\r' triggers command in boot1 repl.rs:61
                self._emit("\r\n")
                cmdline = self.rx_line.decode("ascii", errors="replace")
                self.rx_line.clear()
                self._handle_cmd(cmdline)
            elif 0x20 <= b <= 0x7E:
                if self.local_echo:
                    self.tx_buf.append(b)
                self.rx_line.append(b)

    def _handle_cmd(self, cmdline: str) -> None:
        self.commands_seen.append(cmdline)
        parts = cmdline.split()
        if not parts:
            return
        cmd, args = parts[0], parts[1:]

        if cmd == "echo":
            self._emit(" ".join(args) + " \r\n")
        elif cmd == "localecho" and len(args) == 1:
            self.local_echo = args[0] == "on"
        elif cmd == "bootwait" and args == ["check"]:
            self._emit(f"bootwait is {self.bootwait}\r\n")
        elif cmd == "altboot" and not args:
            self._emit(f"Boot partition is: {self.altboot}\r\n")
        elif cmd == "usb_speed" and not args:
            self._emit("USB speed: High\r\n")
        elif cmd == "has-crc":
            if self.has_crc:
                self._emit("true\r\n")
            else:
                self._emit("Command not recognized: has-crc\r\n")
                self._emit("Commands include: altboot, audit, boot, bootwait, echo, uf2\r\n")
        elif cmd == "audit":
            self._emit(f"Board type reads as: {self.board_type}\r\n")
            if self.audit_include_boot_partition:
                self._emit(f"First-try boot partition is: {self.altboot}\r\n")
            if self.pc_loc is not None:
                self._emit(f'Program counter is in: "{self.pc_loc}"\r\n')
            if self.semver is not None:
                self._emit(f"Semver is: {self.semver}\r\n")
            self._emit("Stepping is: A1\r\n")
            self._emit("Boot0: arb 0, key 2/2 (beta), pq \"No PQ sig\" -> 60000000\r\n")
            self._emit("Boot1: arb 0, key 2/2 (beta), pq \"No PQ sig\" -> 60020000\r\n")
            if self.next_stage_valid:
                self._emit("Next stage: arb 0|0, key 3/3 (dev ), pq \"No PQ sig\" -> 60060000\r\n")
            else:
                self._emit("Next stage did not validate: InvalidSignature\r\n")
            if self.boot0_sha512 is not None:
                self._emit(f"boot0 partition: {self.boot0_sha512}\r\n")
            if self.boot1_sha512 is not None:
                self._emit(f"boot1 partition: {self.boot1_sha512}\r\n")
            self._emit("Boot1 anti-rollback OK\r\n")
        elif cmd == "uf2":
            self._handle_uf2(args)
        elif cmd == "boot":
            self.boot_called = True
        else:
            self._emit(f"Command not recognized: {cmd}\r\n")

    def _handle_uf2(self, args: List[str]) -> None:
        idx = self.uf2_calls
        self.uf2_calls += 1
        if self.has_crc:
            if len(args) != 2:
                self._emit("uf2 [base64 data] [crc32]\r\n")
                return
            raw = base64.b64decode(args[0])
            actual_crc = zlib.crc32(raw) & 0xFFFFFFFF
            if self.inject_crc_error_on_block == idx:
                self._emit(f"CRC error 0x{(actual_crc ^ 0xDEAD0001):08x}\r\n")
                return
            expected_crc = int(args[1], 16)
            if expected_crc != actual_crc:
                self._emit(f"CRC error 0x{actual_crc:08x}\r\n")
                return
            _, _, _, addr, psize, _, _, fam = struct.unpack_from("<8I", raw, 0)
            if addr < bf.RRAM_SAFE_START or addr >= bf.RRAM_SAFE_END or fam != bf.BAOCHIP_1X_UF2_FAMILY:
                self._emit(f"Invalid write address {addr:x}, block ignored!\r\n")
                return
            self.rram[addr] = raw[32 : 32 + psize]
            self._emit(f"Wrote {psize} to 0x{addr:x} crc {actual_crc:08x}\r\n")
        else:
            if len(args) != 1:
                self._emit("uf2 [base64 data]\r\n")
                return
            raw = base64.b64decode(args[0])
            _, _, _, addr, psize, _, _, fam = struct.unpack_from("<8I", raw, 0)
            if addr < bf.RRAM_SAFE_START or addr + psize >= bf.RRAM_SAFE_END or fam != bf.BAOCHIP_1X_UF2_FAMILY:
                self._emit(f"Invalid write address {addr:x}, block ignored!\r\n")
                return
            self.rram[addr] = raw[32 : 32 + psize]
            self._emit(f"Wrote {psize} to 0x{addr:x}\r\n")

    def flush(self) -> None:
        pass

    def read_some(self, timeout_s: float) -> bytes:
        if not self.tx_buf:
            if timeout_s > 0:
                time.sleep(min(timeout_s, 0.005))
            return b""
        out = bytes(self.tx_buf)
        self.tx_buf.clear()
        return out

    def close(self) -> None:
        pass


class TestUf2StaticSafetyGuards(unittest.TestCase):
    def test_valid_image_passes(self) -> None:
        payload = bytes((i * 37) & 0xFF for i in range(256 * 11))
        uf2 = make_uf2_image(0x6006_0000, payload)
        img = bf.validate_uf2_bytes(uf2, allow_unsigned=True)
        self.assertEqual(len(img.blocks), 11)
        self.assertEqual(img.min_addr, 0x6006_0000)
        self.assertEqual(img.max_addr_end, 0x6006_0000 + len(payload))
        self.assertEqual(img.total_payload_bytes, len(payload))
        self.assertIsNone(img.signature_key)

        # Signed Baochip yumyBao3 image passes with default allow_unsigned=False
        signed_uf2 = make_signed_uf2_image(payload)
        simg = bf.validate_uf2_bytes(signed_uf2)
        self.assertEqual(simg.signature_key, "key 3 (dev )")

    def test_rejects_boot0_and_boot1_addresses(self) -> None:
        for bad_addr in (0x6000_0000, 0x6001_FF00, 0x6002_0000, 0x6005_FF00, 0x5000_0000):
            blk = make_uf2_block(bad_addr, b"\xAA" * 256, 0, 1)
            with self.assertRaises(bf.SafetyError, msg=f"failed to reject 0x{bad_addr:08x}"):
                bf.validate_uf2_bytes(blk)

    def test_rejects_vault_owc_acl_ifr_and_straddling_end(self) -> None:
        self.assertEqual(bf.RRAM_SAFE_END, 0x603B_0000)
        for bad_addr in (
            0x603A_FF80,
            0x603B_0000,
            0x603B_4000,
            0x603D_9000,
            0x603D_9F00,
            0x603D_9F80,
            0x603D_A000,
            0x603E_0000,
            0x603F_0000,
            0x6040_0000,
            0x7000_0000,
        ):
            blk = make_uf2_block(bad_addr, b"\x55" * 256, 0, 1)
            with self.assertRaises(bf.SafetyError, msg=f"failed to reject 0x{bad_addr:08x}"):
                bf.validate_uf2_bytes(blk)

        ok_blk = make_uf2_block(0x603A_FF00, b"\x55" * 256, 0, 1)
        with self.assertRaises(bf.SafetyError):
            bf.validate_uf2_bytes(ok_blk, max_addr_limit=0x603D_A000)

        img = bf.validate_uf2_bytes(ok_blk, allow_unsigned=True)
        self.assertEqual(img.max_addr_end, bf.RRAM_SAFE_END)

    def test_rejects_max_addr_limit(self) -> None:
        blk = make_uf2_block(0x6016_0000, b"\x11" * 256, 0, 1)
        with self.assertRaises(bf.SafetyError):
            bf.validate_uf2_bytes(blk, max_addr_limit=0x6016_0000)

    def test_rejects_bad_magic_family_payload_overlap(self) -> None:
        with self.assertRaises(bf.SafetyError):
            bf.validate_uf2_bytes(make_uf2_block(0x6006_0000, b"A" * 256, 0, 1, family_id=0xDEADBEEF))
        with self.assertRaises(bf.SafetyError):
            bf.validate_uf2_bytes(make_uf2_block(0x6006_0000, b"A" * 256, 0, 1, magic0=0x11223344))
        with self.assertRaises(bf.SafetyError):
            bf.validate_uf2_bytes(make_uf2_block(0x6006_0000, b"A" * 256, 0, 1, magic_end=0x00000000))
        with self.assertRaises(bf.SafetyError):
            bf.validate_uf2_bytes(make_uf2_block(0x6006_0000, b"", 0, 1, payload_size_override=0))
        with self.assertRaises(bf.SafetyError):
            bf.validate_uf2_bytes(make_uf2_block(0x6006_0000, b"A" * 256, 0, 1, payload_size_override=477))
        b0 = make_uf2_block(0x6006_0000, b"A" * 256, 0, 2)
        b1 = make_uf2_block(0x6006_0080, b"B" * 256, 1, 2)
        with self.assertRaises(bf.SafetyError):
            bf.validate_uf2_bytes(b0 + b1)
        with self.assertRaises(bf.SafetyError):
            bf.validate_uf2_bytes(b0[:-1])

    def test_rejects_bad_flags_and_unaligned_target_addr(self) -> None:
        for bad_flags in (0x0, 0x00001000, 0x00002001):
            with self.assertRaises(bf.SafetyError, msg=f"accepted bad flags 0x{bad_flags:x}"):
                bf.validate_uf2_bytes(make_uf2_block(0x6006_0000, b"A" * 256, 0, 1, flags=bad_flags))
        for bad_addr in (0x6006_0001, 0x6006_0002, 0x6006_0003):
            with self.assertRaises(bf.SafetyError, msg=f"accepted unaligned addr 0x{bad_addr:x}"):
                bf.validate_uf2_bytes(make_uf2_block(bad_addr, b"A" * 256, 0, 1))

    def test_rejects_unaligned_payload_size_and_nonzero_trailing_padding(self) -> None:
        for bad_psize in (1, 2, 3, 255, 257, 475):
            blk = make_uf2_block(0x6006_0000, b"\xAA" * bad_psize, 0, 1)
            with self.assertRaises(bf.SafetyError, msg=f"accepted payload_size={bad_psize}"):
                bf.validate_uf2_bytes(blk)

        # Non-zero trailing padding byte after payload_size up to byte 508 MUST fail
        bad_pad_blk = make_uf2_block(0x6006_0000, b"\xAA" * 256, 0, 1, trailing_pad_byte=0x01)
        with self.assertRaises(bf.SafetyError) as ctx:
            bf.validate_uf2_bytes(bad_pad_blk)
        self.assertIn("trailing padding", str(ctx.exception))

        # Single non-zero byte at the very last padding slot (offset 507) MUST fail
        raw = bytearray(make_uf2_block(0x6006_0000, b"\xAA" * 256, 0, 1))
        raw[507] = 0xFF
        with self.assertRaises(bf.SafetyError):
            bf.validate_uf2_bytes(bytes(raw))

    def test_load_and_validate_uf2_enforces_s_isreg_and_8mib_size_cap(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            # 1. FIFO (non-regular file) MUST be rejected without hanging
            fifo_path = os.path.join(td, "fake.uf2.fifo")
            os.mkfifo(fifo_path)
            with self.assertRaises(bf.SafetyError) as ctx:
                bf.load_and_validate_uf2(fifo_path)
            self.assertIn("not a regular file", str(ctx.exception))

            # 2. Directory MUST be rejected as non-regular file
            with self.assertRaises(bf.SafetyError):
                bf.load_and_validate_uf2(td)

            # 3. Sparse >8 MiB file MUST be rejected via fstat BEFORE reading
            big_path = os.path.join(td, "huge.uf2")
            with open(big_path, "wb") as f:
                f.truncate(bf.UF2_MAX_FILE_BYTES + 512)
            with self.assertRaises(bf.SafetyError) as ctx:
                bf.load_and_validate_uf2(big_path)
            self.assertIn("8 MiB", str(ctx.exception))


class TestBoot1SafetyGuardsAndProtocols(unittest.TestCase):
    def test_preflight_aborts_if_bootwait_disabled(self) -> None:
        mock_t = MockBoot1Transport(bootwait="Disable")
        client = bf.Boot1Client(mock_t, cmd_idle_s=0.01, silent_wait_s=0.01)
        with self.assertRaises(bf.SafetyError) as ctx:
            bf.run_preflight(client)
        self.assertIn("bootwait", str(ctx.exception))

    def test_preflight_aborts_if_altboot_selected_or_running(self) -> None:
        mock1 = MockBoot1Transport(altboot="Ok(AlternatePartition)")
        with self.assertRaises(bf.SafetyError):
            bf.run_preflight(bf.Boot1Client(mock1, cmd_idle_s=0.01, silent_wait_s=0.01))

        mock2 = MockBoot1Transport(pc_loc="altboot1")
        with self.assertRaises(bf.SafetyError):
            bf.run_preflight(bf.Boot1Client(mock2, cmd_idle_s=0.01, silent_wait_s=0.01))

    def test_preflight_fail_closed_on_missing_boot_partition_and_pc_loc(self) -> None:
        # HIGH-5: missing audit boot_partition MUST fail closed
        mock_no_part = MockBoot1Transport(audit_include_boot_partition=False)
        with self.assertRaises(bf.SafetyError) as ctx:
            bf.run_preflight(bf.Boot1Client(mock_no_part, cmd_idle_s=0.01, silent_wait_s=0.01))
        self.assertIn("boot partition", str(ctx.exception))

        # HIGH-5: Err(PrimaryPartition) MUST fail closed (not substring match!)
        mock_err_part = MockBoot1Transport(altboot="Err(PrimaryPartition)")
        with self.assertRaises(bf.SafetyError):
            bf.run_preflight(bf.Boot1Client(mock_err_part, cmd_idle_s=0.01, silent_wait_s=0.01))

        # HIGH-5: pc_loc is None on newer boot1 (0.10.2) MUST fail closed
        mock_no_pc_v10 = MockBoot1Transport(pc_loc=None, semver="0.10.2-mock")
        with self.assertRaises(bf.SafetyError) as ctx:
            bf.run_preflight(bf.Boot1Client(mock_no_pc_v10, cmd_idle_s=0.01, silent_wait_s=0.01))
        self.assertIn("Program counter", str(ctx.exception))

        # HIGH-5: pc_loc is None with missing semver MUST fail closed
        mock_no_pc_no_ver = MockBoot1Transport(pc_loc=None, semver=None)
        with self.assertRaises(bf.SafetyError):
            bf.run_preflight(bf.Boot1Client(mock_no_pc_no_ver, cmd_idle_s=0.01, silent_wait_s=0.01))

        # HIGH-5: pc_loc == "altboot1" even on v0.9.16 MUST fail closed
        mock_v0916_altpc = MockBoot1Transport(
            pc_loc="altboot1", semver="v0.9.16-2158-gff5cfa7b1"
        )
        with self.assertRaises(bf.SafetyError):
            bf.run_preflight(bf.Boot1Client(mock_v0916_altpc, cmd_idle_s=0.01, silent_wait_s=0.01))

        # HIGH-5: pc_loc is None IS allowed specifically on Alpha-1 v0.9.16 (and SHA-512 omission too)
        mock_v0916_ok = MockBoot1Transport(
            pc_loc=None,
            semver="v0.9.16-2158-gff5cfa7b1",
            boot0_sha512=None,
            boot1_sha512=None,
        )
        pre = bf.run_preflight(bf.Boot1Client(mock_v0916_ok, cmd_idle_s=0.01, silent_wait_s=0.01))
        self.assertIsNone(pre.audit.pc_loc)
        self.assertIsNone(pre.audit.boot0_sha512)
        self.assertIsNone(pre.audit.boot1_sha512)

        # LOW-7a: missing boot0_sha512 or boot1_sha512 on non-v0.9.16 builds MUST fail closed
        mock_no_sha0 = MockBoot1Transport(boot0_sha512=None, semver="0.10.2-mock")
        with self.assertRaises(bf.SafetyError) as ctx:
            bf.run_preflight(bf.Boot1Client(mock_no_sha0, cmd_idle_s=0.01, silent_wait_s=0.01))
        self.assertIn("SHA-512", str(ctx.exception))

        mock_no_sha1 = MockBoot1Transport(boot1_sha512=None, semver="0.10.2-mock")
        with self.assertRaises(bf.SafetyError) as ctx:
            bf.run_preflight(bf.Boot1Client(mock_no_sha1, cmd_idle_s=0.01, silent_wait_s=0.01))
        self.assertIn("SHA-512", str(ctx.exception))

    def test_strict_command_allowlist_blocks_all_non_allowlisted_commands(self) -> None:
        mock_t = MockBoot1Transport()
        client = bf.Boot1Client(mock_t)
        for bad in (
            "bootwait disable",
            "bootwait toggle",
            "altboot toggle",
            "lockdown",
            "paranoid enable",
            "require-pq confirm",
            "self_destruct void_my_warrantee",
            "boardtype baosec",
            "usb_speed full",
            "probe1",
            "echo arbitrary",
            "echo __BAO_FLASH_EOF_1__ extra",
            "localecho",
            "localecho toggle",
            "boot now",
            " audit",
            "audit ",
            "uf2",
            "uf2 not!base64",
            "uf2 AAAA 1234",
            "uf2 AAAA 12345678 extra",
            "echo ok\rbootwait disable",
            "echo ok\n",
            "echo\x08ok",
            "echo\x7f",
            "echo \u00e9",
        ):
            with self.assertRaises(bf.SafetyError, msg=f"allowed non-allowlisted cmd {bad!r}"):
                client.send_raw_line(bad)
        self.assertEqual(mock_t.commands_seen, [])

        # Exact allowlisted commands MUST be permitted
        for good in (
            "localecho on",
            "localecho off",
            "bootwait check",
            "altboot",
            "audit",
            "has-crc",
            "usb_speed",
            "echo __BAO_FLASH_EOF_1__",
            "uf2 AAAA",
            "uf2 AAAA 0123abcd",
            "boot",
        ):
            client._assert_command_allowed(good)

    def test_parse_audit_positive_allowlist_and_post_flash_checks(self) -> None:
        # Positive allowlist accepts real v0.9.16, v0.10.2+, and exact `valid`
        for good_line in (
            "Boot0: key 2 (beta)",
            "Boot0: key 3 (dev )",
            'Boot0: arb 0, key 2/2 (beta), pq "No PQ sig" -> 60000000',
            'Boot0: arb 0|0, key 3/3 (dev ), pq "No PQ sig" -> 60060000',
            "Boot0: valid",
        ):
            info = bf.parse_audit_output(
                f"Board type reads as: Dabao\n{good_line}\nBoot1: key 2 (beta)\nNext stage: key 3 (dev )\n"
            )
            self.assertTrue(info.boot0_valid, msg=f"falsely rejected valid line: {good_line!r}")

        # Positive allowlist rejects failure markers, wildcard `valid ...` tails, and unknown strings
        for bad_line in (
            "Boot0: invalid signature",
            "Boot0: FAILED verification",
            "Boot0: error reading header",
            "Boot0: did not pass",
            "Boot0: revoked",
            "Boot0: unsigned",
            "Boot0: unverified",
            "Boot0: mismatch",
            "Boot0: expired",
            "Boot0: unknown key",
            "Boot0: rejected",
            "Boot0: false",
            "Boot0: No signature",
            "Boot0: key 2 (revoked)",
            "Boot0: key 2 (expired)",
            "Boot0: valid (key 2)",
            "Boot0: valid until revoked",
            "Boot0: valid error",
            'Boot0: arb 0, key 2/2 (beta), pq "PQ invalid" -> 60000000',
            "Boot0:",
        ):
            info = bf.parse_audit_output(
                f"Board type reads as: Dabao\n{bad_line}\nBoot1: key 2 (beta)\nNext stage: key 3 (dev )\n"
            )
            self.assertFalse(info.boot0_valid, msg=f"falsely marked valid: {bad_line!r}")

        for bad_line in (
            "Next stage: InvalidSignature",
            "Next stage: fail",
            "Next stage: error",
            "Next stage: did not validate",
            "Next stage: unsigned",
            "Next stage: revoked",
            "Next stage: expired",
            "Next stage: rejected",
            "Next stage: false",
            "Next stage: valid extra",
        ):
            info = bf.parse_audit_output(
                f"Board type reads as: Dabao\nBoot0: key 2 (beta)\nBoot1: key 2 (beta)\n{bad_line}\n"
            )
            self.assertFalse(info.next_stage_valid, msg=f"falsely marked valid: {bad_line!r}")

        # MED-2: sticky-fail on failure-then-valid and on duplicate audit lines!
        sticky_fail_then_ok = (
            "Board type reads as: Dabao\n"
            "Boot partition is: Ok(PrimaryPartition)\n"
            'Program counter is in: "boot1"\n'
            "Boot0 did not validate: InvalidSignature\n"
            "Boot0: key 2 (beta)\n"
            "Boot1: key 2 (beta)\n"
            "Boot1: key 2 (beta)\n"
            "Next stage: unsigned\n"
            "Next stage: key 3 (dev )\n"
        )
        info_dup = bf.parse_audit_output(sticky_fail_then_ok)
        self.assertFalse(info_dup.boot0_valid)
        self.assertFalse(info_dup.boot1_valid)
        self.assertFalse(info_dup.next_stage_valid)

        # Duplicate Boot partition or duplicate Program counter lines MUST fail closed!
        dup_part = bf.parse_audit_output(
            "Board type reads as: Dabao\n"
            "Boot partition is: Ok(PrimaryPartition)\n"
            "Boot partition is: Ok(AlternatePartition)\n"
            'Program counter is in: "boot1"\n'
            'Program counter is in: "boot1"\n'
            "Boot0: key 2 (beta)\n"
            "Boot1: key 2 (beta)\n"
        )
        self.assertIsNone(dup_part.boot_partition)
        self.assertNotEqual(dup_part.pc_loc, "boot1")
        self.assertIsNotNone(dup_part.pc_loc)

        # Post-flash audit detects changed boot_partition or pc_loc
        mock_t = MockBoot1Transport()
        client = bf.Boot1Client(mock_t, cmd_idle_s=0.01, silent_wait_s=0.01)
        pre = bf.run_preflight(client)

        mock_t.altboot = "Ok(AlternatePartition)"
        with self.assertRaises(bf.SafetyError):
            bf.verify_post_flash_audit(client, pre.audit)

        mock_t.altboot = "Ok(PrimaryPartition)"
        mock_t.pc_loc = "altboot1"
        with self.assertRaises(bf.SafetyError):
            bf.verify_post_flash_audit(client, pre.audit)

    def test_query_audit_uses_2s_silent_wait(self) -> None:
        mock_t = MockBoot1Transport()
        client = bf.Boot1Client(mock_t)
        captured: Dict[str, object] = {}
        real_run = client.run_command

        def _spy(cmd: str, **kwargs):
            captured["cmd"] = cmd
            captured.update(kwargs)
            return real_run(cmd, timeout_s=1.0, idle_s=0.01, silent_wait_s=0.01)

        with mock.patch.object(client, "run_command", side_effect=_spy):
            client.query_audit()
        self.assertEqual(captured["cmd"], "audit")
        self.assertGreaterEqual(captured["silent_wait_s"], 2.0)

    def test_cdc_max_retries_arg_validation_and_protocol_mismatch_not_skipped(self) -> None:
        img = bf.validate_uf2_bytes(make_uf2_image(0x6006_0000, b"\x42" * 256), allow_unsigned=True)
        mock_t = MockBoot1Transport(has_crc=True)
        client = bf.Boot1Client(mock_t, cmd_idle_s=0.01, silent_wait_s=0.01)

        for bad_r in (0, -1):
            with self.assertRaises(ValueError):
                bf.flash_via_cdc(img, client, has_crc=True, max_retries=bad_r)

        parser = bf.build_arg_parser()
        for bad_argv in (
            ["flash", "x.uf2", "--retries", "0"],
            ["flash", "x.uf2", "--retries", "-3"],
            ["flash", "x.uf2", "--settle-secs", "-0.1"],
            ["flash", "x.uf2", "--settle-secs", "nan"],
        ):
            with self.assertRaises(SystemExit) as cm:
                parser.parse_args(bad_argv)
            self.assertEqual(cm.exception.code, 2)

        for mismatch_reply in ("uf2 [base64 data]\r\n", "uf2 query malformed\r\n"):
            class MismatchTransport:
                def __init__(self, reply: str) -> None:
                    self.reply = reply
                    self.buf = bytearray()
                def write_bytes(self, data: bytes) -> None:
                    self.buf.extend(data.rstrip(b"\r") + b"\r\n" + self.reply.encode("ascii"))
                def flush(self) -> None:
                    pass
                def read_some(self, timeout_s: float) -> bytes:
                    out = bytes(self.buf)
                    self.buf.clear()
                    return out
                def close(self) -> None:
                    pass

            m_client = bf.Boot1Client(MismatchTransport(mismatch_reply), cmd_idle_s=0.0, silent_wait_s=0.0)
            with self.assertRaises(bf.FlashError):
                bf.flash_via_cdc(img, m_client, has_crc=True, max_retries=1, block_timeout_s=0.5)

    def test_monotonic_sentinel_exact_match_and_cdc_eof(self) -> None:
        class SubstringSentinelTransport:
            def __init__(self) -> None:
                self.sent: List[str] = []
                self.buf = bytearray()
            def write_bytes(self, data: bytes) -> None:
                line = data.decode("ascii").rstrip("\r")
                self.sent.append(line)
                if line == "altboot":
                    self.buf.extend(b"output containing __BAO_FLASH_EOF_1__ mid-line\r\nafter_line\r\n")
                elif line.startswith("echo "):
                    self.buf.extend((line[5:] + " \r\n").encode("ascii"))
            def flush(self) -> None:
                pass
            def read_some(self, timeout_s: float) -> bytes:
                out = bytes(self.buf)
                self.buf.clear()
                return out
            def close(self) -> None:
                pass

        tr = SubstringSentinelTransport()
        cl = bf.Boot1Client(tr, cmd_idle_s=0.0, silent_wait_s=0.0)
        out1 = cl.run_command("altboot")
        self.assertIn("output containing __BAO_FLASH_EOF_1__ mid-line", out1)
        self.assertIn("after_line", out1)
        cl.run_command("usb_speed")
        echo_cmds = [s for s in tr.sent if s.startswith("echo ")]
        self.assertEqual(len(echo_cmds), 2)
        self.assertRegex(echo_cmds[0], r"^echo __BAO_FLASH_EOF_1_[0-9a-f]{16}__$")
        self.assertRegex(echo_cmds[1], r"^echo __BAO_FLASH_EOF_2_[0-9a-f]{16}__$")
        self.assertNotEqual(echo_cmds[0][-18:], echo_cmds[1][-18:])

        r_fd, w_fd = os.pipe()
        os.close(w_fd)
        ser = object.__new__(bf.PosixCdcSerial)
        ser.path = "/dev/mock-cdc"
        ser.fd = r_fd
        try:
            with self.assertRaises(bf.FlashError):
                ser.read_some(0.1)
        finally:
            os.close(r_fd)

    def test_post_flash_audit_detects_boot0_or_boot1_tamper(self) -> None:
        mock_t = MockBoot1Transport()
        client = bf.Boot1Client(mock_t, cmd_idle_s=0.01, silent_wait_s=0.01)
        pre = bf.run_preflight(client)
        bf.verify_post_flash_audit(client, pre.audit)

        mock_t.boot1_sha512 = "c" * 128
        with self.assertRaises(bf.SafetyError):
            bf.verify_post_flash_audit(client, pre.audit)

        mock_t.boot1_sha512 = MOCK_BOOT1_SHA512
        mock_t.boot0_sha512 = "d" * 128
        with self.assertRaises(bf.SafetyError):
            bf.verify_post_flash_audit(client, pre.audit)

    def test_cdc_flash_2arg_crc_with_retry_recovery(self) -> None:
        payload = bytes((i * 19 + 7) & 0xFF for i in range(256 * 7))
        img = bf.validate_uf2_bytes(make_uf2_image(0x6006_0000, payload), allow_unsigned=True)
        mock_t = MockBoot1Transport(has_crc=True, inject_crc_error_on_block=2, local_echo=True)
        client = bf.Boot1Client(mock_t, cmd_idle_s=0.01, silent_wait_s=0.01)

        pre = bf.run_preflight(client)
        self.assertTrue(pre.has_crc)

        stats = bf.flash_via_cdc(img, client, has_crc=pre.has_crc, max_retries=3)
        self.assertEqual(stats["uf2_blocks"], 7)
        self.assertEqual(stats["retries"], 1)
        self.assertEqual(stats["has_crc"], 1)

        reconstructed = b"".join(mock_t.rram[0x6006_0000 + i * 256] for i in range(7))
        self.assertEqual(reconstructed, payload)
        bf.verify_post_flash_audit(client, pre.audit)

    def test_cdc_flash_1arg_legacy_protocol(self) -> None:
        payload = bytes((i * 53 + 3) & 0xFF for i in range(256 * 5))
        img = bf.validate_uf2_bytes(make_uf2_image(0x6006_0000, payload), allow_unsigned=True)
        mock_t = MockBoot1Transport(has_crc=False, local_echo=True)
        client = bf.Boot1Client(mock_t, cmd_idle_s=0.01, silent_wait_s=0.01)

        pre = bf.run_preflight(client)
        self.assertFalse(pre.has_crc)

        stats = bf.flash_via_cdc(img, client, has_crc=pre.has_crc)
        self.assertEqual(stats["uf2_blocks"], 5)
        self.assertEqual(stats["has_crc"], 0)
        self.assertEqual(stats["retries"], 0)

        reconstructed = b"".join(mock_t.rram[0x6006_0000 + i * 256] for i in range(5))
        self.assertEqual(reconstructed, payload)

    def test_ravenna_v0916_alpha1_verbatim_audit_and_usb_rx_concat_guard(self) -> None:
        class RavennaV0916BatchingMock(MockBoot1Transport):
            def __init__(self) -> None:
                super().__init__(has_crc=False, local_echo=True)
                self._unacked_write_t: Optional[float] = None

            def write_bytes(self, data: bytes) -> None:
                now = time.monotonic()
                if self._unacked_write_t is not None and (now - self._unacked_write_t) < 0.04:
                    raise AssertionError(
                        f"Back-to-back write within {(now - self._unacked_write_t)*1000:.1f}ms "
                        f"before prior response consumed would trigger USB_RX concatenation: {data!r}"
                    )
                self._unacked_write_t = now
                super().write_bytes(data)

            def read_some(self, timeout_s: float) -> bytes:
                out = super().read_some(timeout_s)
                if out:
                    self._unacked_write_t = None
                return out

            def _handle_cmd(self, cmdline: str) -> None:
                parts = cmdline.split()
                if parts and parts[0] == "audit":
                    self.commands_seen.append(cmdline)
                    self._emit(RAVENNA_V0916_AUDIT.replace("\n", "\r\n") + "\r\n")
                    return
                if parts and parts[0] == "usb_speed":
                    self.commands_seen.append(cmdline)
                    self._emit("Command not recognized: usb_speed\r\n")
                    return
                super()._handle_cmd(cmdline)

        mock_t = RavennaV0916BatchingMock()
        client = bf.Boot1Client(mock_t)
        pre = bf.run_preflight(client)

        self.assertEqual(pre.bootwait, "Enable")
        self.assertEqual(pre.altboot, "Ok(PrimaryPartition)")
        self.assertFalse(pre.has_crc)
        self.assertIsNone(pre.usb_speed)
        self.assertEqual(pre.audit.board_type, "Dabao")
        self.assertEqual(pre.audit.boot_partition, "Ok(PrimaryPartition)")
        self.assertEqual(pre.audit.semver, "v0.9.16-2158-gff5cfa7b1")
        self.assertEqual(pre.audit.description, "Alpha-1")
        self.assertIsNone(pre.audit.pc_loc)
        self.assertIsNone(pre.audit.stepping)
        self.assertIsNone(pre.audit.boot0_sha512)
        self.assertIsNone(pre.audit.boot1_sha512)
        self.assertTrue(pre.audit.boot0_valid)
        self.assertTrue(pre.audit.boot1_valid)
        self.assertEqual(pre.audit.boot0_sig_line, "Boot0: key 2 (beta)")
        self.assertEqual(pre.audit.boot1_sig_line, "Boot1: key 2 (beta)")
        self.assertTrue(pre.audit.next_stage_valid)
        self.assertEqual(pre.audit.next_stage_line, "Next stage: key 3 (dev )")

        payload = bytes((i * 7 + 1) & 0xFF for i in range(256 * 3))
        img = bf.validate_uf2_bytes(make_uf2_image(0x6006_0000, payload), allow_unsigned=True)
        stats = bf.flash_via_cdc(img, client, has_crc=pre.has_crc)
        self.assertEqual(stats["uf2_blocks"], 3)
        after = bf.verify_post_flash_audit(client, pre.audit)
        self.assertTrue(after.next_stage_valid)


class TestRawMscFlasher(unittest.TestCase):
    def test_raw_msc_flash_preserves_fat32_and_reconstructs_rram(self) -> None:
        payload = bytes((i * 29 + 11) & 0xFF for i in range(256 * 19))
        uf2 = make_uf2_image(0x6006_0000, payload)
        img = bf.validate_uf2_bytes(uf2, allow_unsigned=True)

        with tempfile.TemporaryDirectory() as td:
            mock_dev = os.path.join(td, "mock_bao_uf2.img")
            fat_mbr, fat_vbr, fat_root = make_mock_baochip_msc_image(mock_dev)

            with mock_block_device_for(mock_dev):
                stats = bf.flash_via_raw_msc(
                    img,
                    mock_dev,
                    start_offset=bf.MSC_DEFAULT_OFFSET,
                    use_direct=True,
                    settle_secs=0.0,
                )
            self.assertEqual(stats["uf2_blocks"], 19)
            self.assertEqual(stats["bytes_written"], 12288)
            self.assertEqual(stats["zero_pad_bytes"], 2560)

            with open(mock_dev, "rb") as f:
                f.seek(0)
                self.assertEqual(f.read(512), fat_mbr)
                f.seek(0x10000)
                self.assertEqual(f.read(512), fat_vbr)
                f.seek(0x410000)
                self.assertEqual(f.read(512), fat_root)

                f.seek(bf.MSC_DEFAULT_OFFSET)
                written_region = f.read(stats["bytes_written"])

            rram: Dict[int, bytes] = {}
            ignored_sectors = 0
            for off in range(0, len(written_region), 512):
                sec = written_region[off : off + 512]
                m0, m1, _, addr, psize, _, _, fam = struct.unpack_from("<8I", sec, 0)
                (mend,) = struct.unpack_from("<I", sec, 508)
                if (
                    m0 == bf.UF2_MAGIC_START0
                    and m1 == bf.UF2_MAGIC_START1
                    and mend == bf.UF2_MAGIC_END
                    and psize <= bf.UF2_MAX_PAYLOAD
                    and fam == bf.BAOCHIP_1X_UF2_FAMILY
                    and bf.RRAM_SAFE_START <= addr
                    and addr + psize <= bf.RRAM_SAFE_END
                ):
                    rram[addr] = sec[32 : 32 + psize]
                else:
                    ignored_sectors += 1

            self.assertEqual(len(rram), 19)
            self.assertEqual(ignored_sectors, 5)
            reconstructed = b"".join(rram[0x6006_0000 + i * 256] for i in range(19))
            self.assertEqual(reconstructed, payload)

    def test_raw_msc_rejects_unsafe_offsets(self) -> None:
        img = bf.validate_uf2_bytes(make_uf2_image(0x6006_0000, b"\xAA" * 256), allow_unsigned=True)
        with tempfile.TemporaryDirectory() as td:
            mock_dev = os.path.join(td, "mock.img")
            with open(mock_dev, "wb") as f:
                f.truncate(8 * 1024 * 1024)

            with self.assertRaises(bf.SafetyError):
                bf.flash_via_raw_msc(img, mock_dev, start_offset=0x410000, settle_secs=0.0)
            with self.assertRaises(bf.SafetyError):
                bf.flash_via_raw_msc(img, mock_dev, start_offset=0x500200, settle_secs=0.0)
            with self.assertRaises(bf.SafetyError):
                bf.flash_via_raw_msc(img, mock_dev, start_offset=0x01FF_F000, settle_secs=0.0)

    def test_raw_msc_rejects_non_block_and_invalid_fat32_signatures(self) -> None:
        img = bf.validate_uf2_bytes(make_uf2_image(0x6006_0000, b"\xAA" * 256), allow_unsigned=True)
        with tempfile.TemporaryDirectory() as td:
            dev = os.path.join(td, "mock_bao_uf2.img")
            make_mock_baochip_msc_image(dev)

            with self.assertRaises(bf.SafetyError) as ctx:
                bf.flash_via_raw_msc(img, dev, settle_secs=0.0)
            self.assertIn("not a block device", str(ctx.exception))

            fifo = os.path.join(td, "fake.fifo")
            os.mkfifo(fifo)
            with self.assertRaises(bf.SafetyError):
                bf.flash_via_raw_msc(img, fifo, settle_secs=0.0)

            bad_variants = [
                ("bad MBR sig", dict(mbr_sig=b"\x00\x00")),
                ("bad MBR part type", dict(part_type=0x0B)),
                ("bad MBR LBA", dict(part_lba=0x40)),
                ("bad VBR sig", dict(vbr_sig=b"\x00\x00")),
                ("bad VBR fs", dict(vbr_fs=b"EXFAT   ")),
                ("alt-boot1 ALTCHIP", dict(volume_label=b"ALTCHIP    \x08")),
                ("empty volume label", dict(volume_label=b"\x00" * 12)),
            ]
            for label, kwargs in bad_variants:
                make_mock_baochip_msc_image(dev, **kwargs)
                with mock_block_device_for(dev):
                    with self.assertRaises(bf.SafetyError, msg=f"accepted {label}"):
                        bf.flash_via_raw_msc(img, dev, settle_secs=0.0, use_direct=True)

    def test_sysfs_usb_vid_pid_and_cdc_msc_pairing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sysfs = os.path.join(td, "sys")
            dev_block = os.path.join(sysfs, "dev", "block")
            dev_char = os.path.join(sysfs, "dev", "char")
            os.makedirs(dev_block)
            os.makedirs(dev_char)

            def _make_usb_dev(name: str, vid: str, pid: str) -> str:
                u = os.path.join(sysfs, "devices", "pci0000:00", "usb1", name)
                os.makedirs(u, exist_ok=True)
                with open(os.path.join(u, "idVendor"), "w", encoding="ascii") as f:
                    f.write(vid + "\n")
                with open(os.path.join(u, "idProduct"), "w", encoding="ascii") as f:
                    f.write(pid + "\n")
                return u

            # Board A: Baochip 1d50:6196 with both CDC (166:0) and MSC (8:16)
            usb_a = _make_usb_dev("1-2", "1d50", "6196")
            cdc_a = os.path.join(usb_a, "1-2:1.0", "tty", "ttyACM0")
            msc_a = os.path.join(usb_a, "1-2:1.2", "host1", "target1", "block", "sdb")
            os.makedirs(cdc_a)
            os.makedirs(msc_a)
            os.symlink(cdc_a, os.path.join(dev_char, "166:0"))
            os.symlink(msc_a, os.path.join(dev_block, "8:16"))

            # Board B: Second Baochip 1d50:6196 on different USB port (MSC 8:32)
            usb_b = _make_usb_dev("1-3", "1d50", "6196")
            msc_b = os.path.join(usb_b, "1-3:1.2", "block", "sdc")
            os.makedirs(msc_b)
            os.symlink(msc_b, os.path.join(dev_block, "8:32"))

            # Non-Baochip USB stick 0781:5581 (MSC 8:48)
            usb_other = _make_usb_dev("1-4", "0781", "5581")
            msc_other = os.path.join(usb_other, "1-4:1.0", "block", "sdd")
            os.makedirs(msc_other)
            os.symlink(msc_other, os.path.join(dev_block, "8:48"))

            # Non-USB SATA/NVMe disk (MSC 8:0)
            sata_blk = os.path.join(sysfs, "devices", "pci0000:00", "ata1", "block", "sda")
            os.makedirs(sata_blk)
            os.symlink(sata_blk, os.path.join(dev_block, "8:0"))

            def _fake_stat(mode: int, maj: int, mino: int):
                return mock.Mock(st_mode=mode, st_rdev=os.makedev(maj, mino))

            msc_a_st = _fake_stat(stat.S_IFBLK | 0o600, 8, 16)
            cdc_a_st = _fake_stat(stat.S_IFCHR | 0o600, 166, 0)
            msc_b_st = _fake_stat(stat.S_IFBLK | 0o600, 8, 32)
            msc_other_st = _fake_stat(stat.S_IFBLK | 0o600, 8, 48)
            sata_st = _fake_stat(stat.S_IFBLK | 0o600, 8, 0)
            pty_st = _fake_stat(stat.S_IFCHR | 0o600, 136, 99)

            real_stat = os.stat

            def _stat_for(fake_map: Dict[str, object]):
                def _side(path, *args, **kwargs):
                    if path in fake_map:
                        return fake_map[path]
                    return real_stat(path, *args, **kwargs)
                return _side

            # 1. Matching Baochip CDC + MSC passes
            with mock.patch("os.stat", side_effect=_stat_for({"/dev/bao-cdc": cdc_a_st})):
                bf.verify_msc_usb_identity_and_pairing(
                    msc_a_st,
                    uf2_dev_path="/dev/bao-uf2",
                    cdc_dev_path="/dev/bao-cdc",
                    sysfs_root=sysfs,
                )

            # 2. HIGH-1: Unreadable idVendor / idProduct (vid or pid is None) MUST fail closed!
            with mock.patch("os.stat", side_effect=_stat_for({"/dev/bao-cdc": cdc_a_st})), mock.patch.object(
                bf, "_read_sysfs_hex", return_value=None
            ):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.verify_msc_usb_identity_and_pairing(
                        msc_a_st,
                        uf2_dev_path="/dev/bao-uf2",
                        cdc_dev_path="/dev/bao-cdc",
                        sysfs_root=sysfs,
                    )
            self.assertIn("USB VID:PID", str(ctx.exception))

            # Direct unit check on _check_baochip_vid_pid for partial/missing VID or PID
            for bad_vp in ((None, "6196"), ("1d50", None), (None, None)):
                with self.assertRaises(bf.SafetyError):
                    bf._check_baochip_vid_pid("test", bad_vp[0], bad_vp[1])

            # 3. Two DIFFERENT Baochip boards (CDC on 1-2, MSC on 1-3) MUST fail
            with mock.patch("os.stat", side_effect=_stat_for({"/dev/bao-cdc": cdc_a_st})):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.verify_msc_usb_identity_and_pairing(
                        msc_b_st,
                        uf2_dev_path="/dev/sdc",
                        cdc_dev_path="/dev/bao-cdc",
                        sysfs_root=sysfs,
                    )
            self.assertIn("DIFFERENT physical USB devices", str(ctx.exception))

            # 4. Wrong USB VID:PID (0781:5581) MUST fail
            with mock.patch("os.stat", side_effect=_stat_for({"/dev/bao-cdc": cdc_a_st})):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.verify_msc_usb_identity_and_pairing(
                        msc_other_st,
                        uf2_dev_path="/dev/sdd",
                        cdc_dev_path="/dev/bao-cdc",
                        sysfs_root=sysfs,
                    )
            self.assertIn("0781:5581", str(ctx.exception))

            # 5. Non-USB SATA/NVMe disk MUST fail
            with self.assertRaises(bf.SafetyError) as ctx:
                bf.verify_msc_usb_identity_and_pairing(
                    sata_st,
                    uf2_dev_path="/dev/sda",
                    sysfs_root=sysfs,
                )
            self.assertIn("not backed by a USB device", str(ctx.exception))

            # 6. Real USB MSC paired with non-sysfs CDC (e.g. PTY) MUST fail
            with mock.patch("os.stat", side_effect=_stat_for({"/dev/pts/99": pty_st})):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.verify_msc_usb_identity_and_pairing(
                        msc_a_st,
                        uf2_dev_path="/dev/bao-uf2",
                        cdc_dev_path="/dev/pts/99",
                        sysfs_root=sysfs,
                    )
            self.assertIn("no matching sysfs char entry", str(ctx.exception))

            # 7. MED-1: Real USB CDC paired with missing/mock MSC (cdc_info != None, msc_info == None) MUST fail
            mock_zero_rdev_msc = mock.Mock(st_mode=stat.S_IFBLK | 0o600, st_rdev=0)
            with mock.patch("os.stat", side_effect=_stat_for({"/dev/bao-cdc": cdc_a_st})):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.verify_msc_usb_identity_and_pairing(
                        mock_zero_rdev_msc,
                        uf2_dev_path="/dev/mock-uf2",
                        cdc_dev_path="/dev/bao-cdc",
                        sysfs_root=sysfs,
                    )
            self.assertIn("no matching sysfs block entry", str(ctx.exception))

            # 8. MED-1: On Linux when sysfs/dev/block exists, real non-zero rdev missing from /sys/dev/block MUST fail
            unlisted_blk_st = _fake_stat(stat.S_IFBLK | 0o600, 8, 99)
            with mock.patch.object(sys, "platform", "linux"):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.verify_msc_usb_identity_and_pairing(
                        unlisted_blk_st,
                        uf2_dev_path="/dev/sdz",
                        sysfs_root=sysfs,
                    )
            self.assertIn("no sysfs block entry", str(ctx.exception))

    def test_write_aligned_chunk_loops_partial_writes(self) -> None:
        chunks: List[bytes] = []

        def _partial_write(fd: int, data) -> int:
            b = bytes(data)
            n = min(len(b), 1000)
            chunks.append(b[:n])
            return n

        payload = bytes(range(256)) * 16
        with mock.patch("os.write", side_effect=_partial_write):
            bf._write_aligned_chunk(99, payload, False)
            self.assertEqual(b"".join(chunks), payload)
            chunks.clear()
            bf._write_aligned_chunk(99, payload, True)
            self.assertEqual(b"".join(chunks), payload)


class TestPosixPtyAndCliEndToEnd(unittest.TestCase):
    def _run_pty_boot1(self, mock_t: MockBoot1Transport):
        master_fd, slave_fd = os.openpty()
        slave_path = os.ttyname(slave_fd)
        stop_evt = threading.Event()

        def _pump() -> None:
            while not stop_evt.is_set():
                rlist, _, _ = select.select([master_fd], [], [], 0.02)
                if not rlist:
                    continue
                try:
                    data = os.read(master_fd, 4096)
                except OSError:
                    break
                if not data:
                    break
                mock_t.write_bytes(data)
                reply = mock_t.read_some(0.0)
                if reply:
                    os.write(master_fd, reply)

        th = threading.Thread(target=_pump, daemon=True)
        th.start()
        return master_fd, slave_fd, slave_path, stop_evt, th

    def test_cli_verify_preflight_dryrun_and_msc_flash_over_real_pty(self) -> None:
        code_payload = bytes((i * 13 + 5) & 0xFF for i in range(256 * 3))
        uf2 = make_signed_uf2_image(code_payload)
        expected_blocks = len(uf2) // bf.UF2_BLOCK_SIZE

        with tempfile.TemporaryDirectory() as td:
            uf2_path = os.path.join(td, "test.uf2")
            bad_uf2_path = os.path.join(td, "bad_boot1.uf2")
            mock_dev = os.path.join(td, "mock_bao_uf2")
            audit_out = os.path.join(td, "audit.txt")
            audit_target = os.path.join(td, "symlink_target.txt")
            audit_link = os.path.join(td, "audit_link.txt")
            with open(uf2_path, "wb") as f:
                f.write(uf2)
            with open(bad_uf2_path, "wb") as f:
                f.write(make_uf2_block(0x6002_0000, b"\x00" * 256, 0, 1))
            with open(audit_target, "w", encoding="utf-8") as f:
                f.write("DO_NOT_OVERWRITE")
            os.symlink(audit_target, audit_link)
            make_mock_baochip_msc_image(mock_dev)

            # 1. CLI verify passes on valid signed UF2, exits 2 on forbidden boot1 UF2
            self.assertEqual(bf.main(["verify", uf2_path]), 0)
            self.assertEqual(bf.main(["verify", bad_uf2_path]), 2)

            # 2. Live PTY preflight + --save-audit 0o600 + O_NOFOLLOW symlink rejection
            mock_t = MockBoot1Transport(has_crc=True, next_stage_valid=True)
            mfd, sfd, spath, stop_evt, th = self._run_pty_boot1(mock_t)
            try:
                pty_st = os.fstat(sfd)
                pty_rdev = (os.major(pty_st.st_rdev), os.minor(pty_st.st_rdev))
                with mock_baochip_sysfs(cdc_rdev=pty_rdev, msc_rdev=(8, 16)):
                    rc = bf.main(["preflight", "--cdc", spath, "--save-audit", audit_out])
                    self.assertEqual(rc, 0)
                    self.assertTrue(os.path.exists(audit_out))
                    self.assertEqual(stat.S_IMODE(os.stat(audit_out).st_mode), 0o600)

                    # Symlink target for --save-audit MUST fail with O_NOFOLLOW (exit 1) and leave target untouched
                    rc_link = bf.main(["preflight", "--cdc", spath, "--save-audit", audit_link])
                    self.assertEqual(rc_link, 1)
                    with open(audit_target, "r", encoding="utf-8") as f:
                        self.assertEqual(f.read(), "DO_NOT_OVERWRITE")

                    # LOW-1: FIFO target for --save-audit MUST fail without hanging (O_NONBLOCK -> ENXIO, exit 1)
                    audit_fifo = os.path.join(td, "audit.fifo")
                    os.mkfifo(audit_fifo)
                    rc_fifo = bf.main(["preflight", "--cdc", spath, "--save-audit", audit_fifo])
                    self.assertEqual(rc_fifo, 1)

                    # --dry-run MUST restore local_echo(True) in finally!
                    rc_dry = bf.main(["flash", uf2_path, "--cdc", spath, "--dry-run"])
                    self.assertEqual(rc_dry, 0)
                    self.assertTrue(mock_t.local_echo)
                    self.assertEqual(mock_t.rram, {})

                    with mock_block_device_for(mock_dev, rdev=(8, 16)):
                        rc = bf.main([
                            "flash", uf2_path,
                            "--method", "msc",
                            "--cdc", spath,
                            "--uf2-dev", mock_dev,
                            "--settle-secs", "0",
                            "--boot",
                        ])
                    self.assertEqual(rc, 0)
                    for _ in range(50):
                        if mock_t.boot_called:
                            break
                        select.select([], [], [], 0.01)
                    self.assertTrue(mock_t.boot_called)
            finally:
                stop_evt.set()
                os.close(mfd)
                os.close(sfd)
                th.join(timeout=2.0)

            # 3. Live PTY CDC flash refuses `--boot` when next_stage_valid=False (exit 2)
            mock_unsigned = MockBoot1Transport(has_crc=True, next_stage_valid=False)
            mfd, sfd, spath, stop_evt, th = self._run_pty_boot1(mock_unsigned)
            try:
                pty_st = os.fstat(sfd)
                pty_rdev = (os.major(pty_st.st_rdev), os.minor(pty_st.st_rdev))
                with mock_baochip_sysfs(cdc_rdev=pty_rdev):
                    rc = bf.main([
                        "flash", uf2_path,
                        "--method", "cdc",
                        "--cdc", spath,
                        "--boot",
                    ])
                self.assertEqual(rc, 2)
                self.assertFalse(mock_unsigned.boot_called)
                self.assertEqual(len(mock_unsigned.rram), expected_blocks)
                # Also restored local echo when --boot was refused
                self.assertTrue(mock_unsigned.local_echo)
            finally:
                stop_evt.set()
                os.close(mfd)
                os.close(sfd)
                th.join(timeout=2.0)


class TestAudit67LowsRegressions(unittest.TestCase):
    def test_posix_cdc_serial_rejects_non_char_device_and_handles_termios_error(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            reg_file = os.path.join(td, "not_a_tty")
            with open(reg_file, "wb") as f:
                f.write(b"hello")
            with self.assertRaises(bf.SafetyError) as ctx:
                bf.PosixCdcSerial(reg_file)
            self.assertIn("character device", str(ctx.exception))

            # main() returns 2 for SafetyError on non-char CDC target
            self.assertEqual(bf.main(["preflight", "--cdc", reg_file]), 2)

            # main() catches termios.error cleanly and exits 1 (no traceback)
            with mock.patch.object(bf, "PosixCdcSerial", side_effect=termios.error(5, "mock termios I/O error")):
                self.assertEqual(bf.main(["preflight", "--cdc", "/dev/mock-cdc"]), 1)

            # _cmd_flash finally: catches termios.error when restoring local echo
            uf2_path = os.path.join(td, "ok.uf2")
            with open(uf2_path, "wb") as f:
                f.write(make_signed_uf2_image(b"\xAA" * 256))
            mock_t = MockBoot1Transport(has_crc=True)

            class _FakeSerial:
                fd = -1
                def write_bytes(self, d: bytes) -> None:
                    mock_t.write_bytes(d)
                def flush(self) -> None:
                    mock_t.flush()
                def read_some(self, t: float) -> bytes:
                    return mock_t.read_some(t)
                def close(self) -> None:
                    pass

            real_set_echo = bf.Boot1Client.set_local_echo

            def _echo_fail_on_restore(self_c, enabled: bool) -> None:
                if enabled:
                    raise termios.error(5, "disconnected during restore")
                real_set_echo(self_c, enabled)

            with mock.patch.object(bf, "PosixCdcSerial", return_value=_FakeSerial()), mock.patch.object(
                bf.Boot1Client, "set_local_echo", _echo_fail_on_restore
            ):
                rc = bf.main(["flash", uf2_path, "--cdc", "/dev/mock-cdc", "--dry-run"])
            self.assertEqual(rc, 0)

    def test_unique_match_enforced_and_alpha1_semver_tightened(self) -> None:
        class _StaticReplyTransport:
            def __init__(self, reply_map: Dict[str, str]) -> None:
                self.reply_map = reply_map
                self.buf = bytearray()
            def write_bytes(self, data: bytes) -> None:
                line = data.decode("ascii").rstrip("\r")
                if line.startswith("echo "):
                    self.buf.extend((line[5:] + "\r\n").encode("ascii"))
                elif line in self.reply_map:
                    self.buf.extend(self.reply_map[line].encode("ascii"))
            def flush(self) -> None:
                pass
            def read_some(self, timeout_s: float) -> bytes:
                out = bytes(self.buf)
                self.buf.clear()
                return out
            def close(self) -> None:
                pass

        # Duplicate bootwait lines MUST fail closed
        c_bw = bf.Boot1Client(
            _StaticReplyTransport({"bootwait check": "bootwait is Enable\r\nbootwait is Disable\r\n"}),
            cmd_idle_s=0.0,
            silent_wait_s=0.0,
        )
        with self.assertRaises(bf.FlashError):
            c_bw.query_bootwait()

        # Duplicate altboot lines MUST fail closed
        c_ab = bf.Boot1Client(
            _StaticReplyTransport({
                "altboot": "Boot partition is: Ok(PrimaryPartition)\r\nBoot partition is: Ok(AlternatePartition)\r\n"
            }),
            cmd_idle_s=0.0,
            silent_wait_s=0.0,
        )
        with self.assertRaises(bf.FlashError):
            c_ab.query_altboot()

        # Ambiguous has-crc lines MUST fail closed
        for bad_crc in (
            "true\r\nCommand not recognized: has-crc\r\n",
            "true\r\ntrue\r\n",
        ):
            c_crc = bf.Boot1Client(
                _StaticReplyTransport({"has-crc": bad_crc}),
                cmd_idle_s=0.0,
                silent_wait_s=0.0,
            )
            with self.assertRaises(bf.FlashError):
                c_crc.query_has_crc()

        # Duplicate board_type and duplicate semver MUST yield None (fail closed)
        dup_audit = bf.parse_audit_output(
            "Board type reads as: Dabao\n"
            "Board type reads as: Baosec\n"
            "Boot partition is: Ok(PrimaryPartition)\n"
            "Semver is: 0.10.2\n"
            "Semver is: v0.9.16\n"
            "Boot0: key 2 (beta)\n"
            "Boot1: key 2 (beta)\n"
        )
        self.assertIsNone(dup_audit.board_type)
        self.assertIsNone(dup_audit.semver)

        # Tightened _is_alpha1_legacy_no_pc_loc regex (^v?0\.9\.16(?:[-+]|$))
        for ok_ver in ("0.9.16", "v0.9.16", "v0.9.16-2158-gff5cfa7b1", "0.9.16+dirty"):
            self.assertTrue(bf._is_alpha1_legacy_no_pc_loc(ok_ver), msg=f"rejected valid {ok_ver!r}")
        for bad_ver in ("0.9.16.1", "v0.9.16.0", "0.9.160", "0.10.2", "", None):
            self.assertFalse(bf._is_alpha1_legacy_no_pc_loc(bad_ver), msg=f"accepted invalid {bad_ver!r}")

    def test_rx_buf_1mib_cap_raises_flash_error(self) -> None:
        class _FloodTransport:
            def write_bytes(self, data: bytes) -> None:
                pass
            def flush(self) -> None:
                pass
            def read_some(self, timeout_s: float) -> bytes:
                return b"A" * (256 * 1024)
            def close(self) -> None:
                pass

        client = bf.Boot1Client(_FloodTransport(), default_timeout=2.0)
        with self.assertRaises(bf.FlashError) as ctx:
            client.read_line(timeout_s=2.0)
        self.assertIn("safety cap", str(ctx.exception))
        self.assertEqual(len(client._rx_buf), 0)

        with self.assertRaises(bf.FlashError):
            client.drain(wait_s=0.5)
        with self.assertRaises(bf.FlashError):
            client.settle_and_flush_rx(0.5)

    def test_uf2_cmd_base64_length_capped_at_684(self) -> None:
        client = bf.Boot1Client(MockBoot1Transport())
        client._assert_command_allowed("uf2 " + ("A" * 684))
        client._assert_command_allowed("uf2 " + ("A" * 684) + " 0123abcd")
        with self.assertRaises(bf.SafetyError):
            client._assert_command_allowed("uf2 " + ("A" * 685))
        with self.assertRaises(bf.SafetyError):
            client._assert_command_allowed("uf2 " + ("A" * 685) + " 0123abcd")

    def test_save_audit_drops_o_trunc_and_ftruncates_after_s_isreg(self) -> None:
        mock_t = MockBoot1Transport(has_crc=True)
        helper = TestPosixPtyAndCliEndToEnd()
        mfd, sfd, spath, stop_evt, th = helper._run_pty_boot1(mock_t)
        try:
            with tempfile.TemporaryDirectory() as td:
                audit_path = os.path.join(td, "existing_audit.txt")
                with open(audit_path, "w", encoding="utf-8") as f:
                    f.write("Z" * 8192)

                seen_flags: List[int] = []
                real_open = os.open

                def _spy_open(path, flags, *args, **kwargs):
                    if path == audit_path:
                        seen_flags.append(flags)
                    return real_open(path, flags, *args, **kwargs)

                pty_st = os.fstat(sfd)
                pty_rdev = (os.major(pty_st.st_rdev), os.minor(pty_st.st_rdev))
                with mock_baochip_sysfs(cdc_rdev=pty_rdev), mock.patch("os.open", side_effect=_spy_open):
                    rc = bf.main(["preflight", "--cdc", spath, "--save-audit", audit_path])
                self.assertEqual(rc, 0)
                self.assertEqual(len(seen_flags), 1)
                self.assertEqual(seen_flags[0] & os.O_TRUNC, 0, "os.open MUST NOT pass O_TRUNC before S_ISREG")
                with open(audit_path, "r", encoding="utf-8") as f:
                    content = f.read()
                self.assertIn("Board type reads as: Dabao", content)
                self.assertNotIn("ZZZZ", content)
        finally:
            stop_evt.set()
            os.close(mfd)
            os.close(sfd)
            th.join(timeout=2.0)

    def test_flash_via_cdc_calls_settle_before_block_0_attempt_1(self) -> None:
        payload = bytes((i * 11) & 0xFF for i in range(256 * 3))
        img = bf.validate_uf2_bytes(make_uf2_image(0x6006_0000, payload), allow_unsigned=True)
        mock_t = MockBoot1Transport(has_crc=True)
        client = bf.Boot1Client(mock_t, cmd_idle_s=0.0, silent_wait_s=0.0)

        settle_calls: List[float] = []
        real_settle = client.settle_and_flush_rx

        def _spy_settle(settle_s: float = 0.25) -> bytes:
            settle_calls.append(settle_s)
            return real_settle(0.0)

        with mock.patch.object(client, "settle_and_flush_rx", side_effect=_spy_settle):
            stats = bf.flash_via_cdc(img, client, has_crc=True)
        self.assertEqual(stats["uf2_blocks"], 3)
        self.assertEqual(stats["retries"], 0)
        self.assertEqual(settle_calls, [0.05])

    def test_raw_msc_rejects_mounted_target_and_undersized_device(self) -> None:
        img = bf.validate_uf2_bytes(make_uf2_image(0x6006_0000, b"\xAA" * 256), allow_unsigned=True)
        with tempfile.TemporaryDirectory() as td:
            dev = os.path.join(td, "mock_bao_uf2")
            make_mock_baochip_msc_image(dev, size=16 * 1024 * 1024)

            # 1. Mounted exact device path in /proc/self/mounts MUST be rejected
            mounts_exact = os.path.join(td, "mounts_exact")
            with open(mounts_exact, "w", encoding="utf-8") as f:
                f.write(f"{dev} /mnt/bao vfat rw,relatime 0 0\n")
            with mock_block_device_for(dev):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.flash_via_raw_msc(img, dev, settle_secs=0.0, mounts_path=mounts_exact)
            self.assertIn("mounted", str(ctx.exception))

            # 2. Mounted partition of device (e.g., dev + "p1") MUST also be rejected
            mounts_part = os.path.join(td, "mounts_part")
            with open(mounts_part, "w", encoding="utf-8") as f:
                f.write(f"{dev}p1 /mnt/bao vfat rw,relatime 0 0\n")
            with mock_block_device_for(dev):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.flash_via_raw_msc(img, dev, settle_secs=0.0, mounts_path=mounts_part)
            self.assertIn("mounted", str(ctx.exception))

            # 3. Undersized device (size == start_offset < end_offset) MUST be rejected
            small_dev = os.path.join(td, "small_bao_uf2")
            make_mock_baochip_msc_image(small_dev, size=bf.MSC_DEFAULT_OFFSET)
            empty_mounts = os.path.join(td, "empty_mounts")
            with open(empty_mounts, "w", encoding="utf-8") as f:
                f.write("")
            with mock_block_device_for(small_dev):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.flash_via_raw_msc(img, small_dev, settle_secs=0.0, mounts_path=empty_mounts)
            self.assertIn("undersized", str(ctx.exception))


class TestHelium99And101Regressions(unittest.TestCase):
    def test_high1_sha256_pinning_and_ed25519ph_signature_verification(self) -> None:
        signed_uf2 = make_signed_uf2_image(b"\x13\x00\x00\x00" + b"\x42" * 512)
        unsigned_uf2 = make_signed_uf2_image(b"\x13\x00\x00\x00" + b"\x42" * 512, sign=False)
        synthetic_uf2 = make_uf2_image(0x6006_0000, b"\xAA" * 512)
        good_sha = hashlib.sha256(signed_uf2).hexdigest()
        bad_sha = "0" * 64

        # 1. Valid Ed25519ph-signed image passes default verification and SHA-256 pin (case-insensitive)
        img = bf.validate_uf2_bytes(signed_uf2, expected_sha256=good_sha.upper())
        self.assertEqual(img.signature_key, "key 3 (dev )")

        # 2. Unsigned / zero-sig / synthetic images MUST fail closed by default!
        for bad in (unsigned_uf2, synthetic_uf2):
            with self.assertRaises(bf.SafetyError):
                bf.validate_uf2_bytes(bad)
        # Escape hatch --allow-unsigned / allow_unsigned=True permits synthetic/unsigned offline test
        self.assertIsNone(bf.validate_uf2_bytes(synthetic_uf2, allow_unsigned=True).signature_key)

        # 3. Flipping 1 bit in the signed payload MUST fail Ed25519ph verification!
        tampered = bytearray(signed_uf2)
        tampered[3 * 512 + 32 + 10] ^= 0x01
        with self.assertRaises(bf.SafetyError) as ctx:
            bf.validate_uf2_bytes(bytes(tampered))
        self.assertIn("Ed25519ph", str(ctx.exception))

        # 4. --expected-sha256 mismatch on `flash` fails BEFORE opening /dev/bao-cdc or /dev/bao-uf2!
        with tempfile.TemporaryDirectory() as td:
            uf2_path = os.path.join(td, "signed.uf2")
            with open(uf2_path, "wb") as f:
                f.write(signed_uf2)
            self.assertEqual(bf.main(["verify", uf2_path, "--expected-sha256", good_sha]), 0)
            self.assertEqual(bf.main(["verify", uf2_path, "--expected-sha256", bad_sha]), 2)
            with mock.patch.object(bf, "PosixCdcSerial", side_effect=AssertionError("must not open CDC")), \
                 mock.patch.object(bf, "flash_via_raw_msc", side_effect=AssertionError("must not open MSC")):
                self.assertEqual(
                    bf.main(["flash", uf2_path, "--expected-sha256", bad_sha]),
                    2,
                )

    def test_med3_check_msc_not_mounted_fails_closed_on_linux_oserror(self) -> None:
        st = mock.Mock(st_mode=stat.S_IFBLK | 0o600, st_rdev=os.makedev(8, 16))
        with mock.patch.object(sys, "platform", "linux"):
            with self.assertRaises(bf.SafetyError) as ctx:
                bf._check_msc_not_mounted("/dev/bao-uf2", st, mounts_path="/nonexistent/proc/mounts")
        self.assertIn("mount table", str(ctx.exception))

    def test_med4_flash_via_raw_msc_passes_o_excl_for_linux_block_device(self) -> None:
        img = bf.validate_uf2_bytes(make_uf2_image(0x6006_0000, b"\xAA" * 256), allow_unsigned=True)
        with tempfile.TemporaryDirectory() as td:
            dev = os.path.join(td, "mock_bao_uf2")
            make_mock_baochip_msc_image(dev)
            seen_flags: List[int] = []
            real_open = os.open
            real_stat = os.stat
            target_st = real_stat(dev)

            def _fake_stat(p, *args, **kwargs):
                st = real_stat(p, *args, **kwargs)
                if p == dev:
                    return os.stat_result((
                        stat.S_IFBLK | stat.S_IMODE(st.st_mode),
                        st.st_ino, st.st_dev, st.st_nlink, st.st_uid, st.st_gid,
                        st.st_size, st.st_atime, st.st_mtime, st.st_ctime,
                    ))
                return st

            def _spy_open(path, flags, *args, **kwargs):
                if path == dev:
                    seen_flags.append(flags)
                return real_open(path, flags, *args, **kwargs)

            with mock.patch.object(sys, "platform", "linux"), \
                 mock.patch("os.stat", side_effect=_fake_stat), \
                 mock.patch("os.open", side_effect=_spy_open), \
                 mock_block_device_for(dev):
                bf.flash_via_raw_msc(img, dev, settle_secs=0.0)
            self.assertEqual(len(seen_flags), 1)
            self.assertNotEqual(seen_flags[0] & os.O_EXCL, 0, "MED-4: O_EXCL must be set for Linux S_ISBLK")

            # EBUSY from O_EXCL converts cleanly into SafetyError
            with mock.patch.object(sys, "platform", "linux"), \
                 mock.patch("os.open", side_effect=OSError(os.errno.EBUSY if hasattr(os, "errno") else 16, "busy")):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.flash_via_raw_msc(img, dev, settle_secs=0.0)
            self.assertIn("O_EXCL", str(ctx.exception))

    def test_med5_posix_cdc_serial_verifies_sysfs_usb_vid_pid(self) -> None:
        mfd, sfd = os.openpty()
        spath = os.ttyname(sfd)
        try:
            pty_st = os.fstat(sfd)
            pty_rdev = (os.major(pty_st.st_rdev), os.minor(pty_st.st_rdev))
            # 1. Raw PTY with real /sys (no /sys/dev/char/136:N entry) MUST fail closed!
            with self.assertRaises(bf.SafetyError):
                bf.PosixCdcSerial(spath)

            # 2. Wrong USB VID:PID (0403:6001) MUST fail closed!
            with mock_baochip_sysfs(cdc_rdev=pty_rdev, vid="0403", pid="6001"):
                with self.assertRaises(bf.SafetyError) as ctx:
                    bf.PosixCdcSerial(spath)
                self.assertIn("0403:6001", str(ctx.exception))

            # 3. Correct Baochip VID:PID (1d50:6196) succeeds!
            with mock_baochip_sysfs(cdc_rdev=pty_rdev):
                ser = bf.PosixCdcSerial(spath)
                ser.close()
        finally:
            os.close(mfd)
            os.close(sfd)

    def test_med6_post_flash_audit_rejects_semver_or_board_type_change(self) -> None:
        mock_t = MockBoot1Transport(board_type="Dabao", semver="0.10.2-mock")
        client = bf.Boot1Client(mock_t, cmd_idle_s=0.01, silent_wait_s=0.01)
        pre = bf.run_preflight(client)

        mock_t.semver = "0.10.3-tampered"
        with self.assertRaises(bf.SafetyError) as ctx:
            bf.verify_post_flash_audit(client, pre.audit)
        self.assertIn("semver", str(ctx.exception))

        mock_t.semver = "0.10.2-mock"
        mock_t.board_type = "Baosec"
        with self.assertRaises(bf.SafetyError) as ctx2:
            bf.verify_post_flash_audit(client, pre.audit)
        self.assertIn("Board type", str(ctx2.exception))

    def test_low11_anchored_parsers_low13_sanitize_and_dead_code_removed(self) -> None:
        self.assertFalse(hasattr(bf, "SENTINEL_TOKEN"))

        class _StaticTransport:
            def __init__(self, reply_map: Dict[str, str]) -> None:
                self.reply_map = reply_map
                self.buf = bytearray()
            def write_bytes(self, data: bytes) -> None:
                line = data.decode("ascii").rstrip("\r")
                if line.startswith("echo "):
                    self.buf.extend((line[5:] + "\r\n").encode("ascii"))
                elif line in self.reply_map:
                    self.buf.extend(self.reply_map[line].encode("ascii"))
            def flush(self) -> None:
                pass
            def read_some(self, timeout_s: float) -> bytes:
                out = bytes(self.buf)
                self.buf.clear()
                return out
            def close(self) -> None:
                pass

        # Unanchored prefix/suffix junk MUST be rejected!
        for method, reply_map in (
            ("query_bootwait", {"bootwait check": "prefix bootwait is Enable\r\n"}),
            ("query_bootwait", {"bootwait check": "bootwait is Enable trailing\r\n"}),
            ("query_altboot", {"altboot": "prefix Boot partition is: Ok(PrimaryPartition)\r\n"}),
            ("query_has_crc", {"has-crc": "prefix Command not recognized: has-crc\r\n"}),
        ):
            cl = bf.Boot1Client(_StaticTransport(reply_map), cmd_idle_s=0.0, silent_wait_s=0.0)
            with self.assertRaises(bf.FlashError, msg=f"{method} accepted unanchored {reply_map!r}"):
                getattr(cl, method)()

        # LOW-13: control characters and ANSI escapes MUST be escaped before display
        dirty = "Dabao\x1b[31mRED\x07\r\n\x9b2J"
        clean = bf._sanitize_display(dirty)
        self.assertNotIn("\x1b", clean)
        self.assertNotIn("\x07", clean)
        self.assertNotIn("\r", clean)
        self.assertNotIn("\n", clean)
        self.assertNotIn("\x9b", clean)
        self.assertIn("\\x1b[31mRED\\x07\\x0d\\x0a\\x9b2J", clean)

    def test_helium110_med1_rejects_mutated_unsigned_entry_word(self) -> None:
        signed_uf2 = make_signed_uf2_image(b"\x13\x00\x00\x00" + b"\x42" * 512)
        # Valid image passes
        img = bf.validate_uf2_bytes(signed_uf2)
        self.assertEqual(img.signature_key, "key 3 (dev )")
        # Mutating any byte in image[0:4] (block 0 payload offset 32..36, unsigned jal at 0x6006_0000)
        # MUST be rejected by verify_baochip_uf2_signature()!
        tampered = bytearray(signed_uf2)
        tampered[32] ^= 0x01
        with self.assertRaises(bf.SafetyError) as ctx:
            bf.validate_uf2_bytes(bytes(tampered))
        self.assertIn("entry word", str(ctx.exception))

        tampered2 = bytearray(signed_uf2)
        struct.pack_into("<I", tampered2, 32, 0x0000_0013)  # nop instead of jal x0, +0x300
        with self.assertRaises(bf.SafetyError) as ctx2:
            bf.validate_uf2_bytes(bytes(tampered2))
        self.assertIn("0x3000006f", str(ctx2.exception))

    def test_helium110_low3_anchored_uf2_ack_crc_and_usb_speed(self) -> None:
        self.assertIsNotNone(bf.RE_UF2_ACK_CRC.fullmatch("Wrote 256 to 0x60060000 crc 0123abcd"))
        self.assertIsNone(bf.RE_UF2_ACK_CRC.fullmatch("junk Wrote 256 to 0x60060000 crc 0123abcd"))
        self.assertIsNone(bf.RE_UF2_ACK_CRC.fullmatch("Wrote 256 to 0x60060000 crc 0123abcd junk"))
        self.assertIsNotNone(bf.RE_UF2_ACK_NOCRC.fullmatch("Wrote 256 to 0x60060000"))
        self.assertIsNone(bf.RE_UF2_ACK_NOCRC.fullmatch("prefix Wrote 256 to 0x60060000"))
        self.assertIsNone(bf.RE_UF2_ACK_NOCRC.fullmatch("Wrote 256 to 0x60060000 suffix"))
        self.assertIsNotNone(bf.RE_CRC_ERROR.fullmatch("CRC error 0xdeadbeef"))
        self.assertIsNone(bf.RE_CRC_ERROR.fullmatch("prefix CRC error 0xdeadbeef"))
        self.assertIsNone(bf.RE_CRC_ERROR.fullmatch("CRC error 0xdeadbeef suffix"))

        class _SpeedTransport:
            def __init__(self, reply: str) -> None:
                self.reply = reply
                self.buf = bytearray()
            def write_bytes(self, data: bytes) -> None:
                line = data.decode("ascii").rstrip("\r")
                if line.startswith("echo "):
                    self.buf.extend((line[5:] + "\r\n").encode("ascii"))
                elif line == "usb_speed":
                    self.buf.extend(self.reply.encode("ascii"))
            def flush(self) -> None:
                pass
            def read_some(self, timeout_s: float) -> bytes:
                out = bytes(self.buf)
                self.buf.clear()
                return out
            def close(self) -> None:
                pass

        cl_ok = bf.Boot1Client(_SpeedTransport("USB speed: High\r\n"), cmd_idle_s=0.0, silent_wait_s=0.0)
        self.assertEqual(cl_ok.query_usb_speed(), "High")
        for bad_reply in ("prefix USB speed: High\r\n", "USB speed: High trailing\r\n"):
            cl_bad = bf.Boot1Client(_SpeedTransport(bad_reply), cmd_idle_s=0.0, silent_wait_s=0.0)
            self.assertIsNone(cl_bad.query_usb_speed(), msg=f"accepted unanchored {bad_reply!r}")

    def test_bao_usb_reboot_boot1_validates_ep0_transfer_o_nofollow_and_s_ischr(self) -> None:
        self.assertEqual(burb.BM_REQUEST_TYPE, 0x40)
        self.assertEqual(burb.B_REQUEST, 0xB1)
        self.assertEqual(burb.W_VALUE, 0xBA01)
        self.assertEqual(burb.W_INDEX, 0xB007)

        with tempfile.TemporaryDirectory() as td:
            reg = os.path.join(td, "not_chr")
            with open(reg, "wb") as f:
                f.write(b"x")
            self.assertFalse(burb.is_char_device(reg))
            self.assertFalse(burb.is_char_device(os.path.join(td, "missing")))

            # Non-char regular file MUST be refused via S_ISCHR without calling ioctl
            with mock.patch("fcntl.ioctl", side_effect=AssertionError("must not ioctl non-chr")):
                with self.assertRaises(RuntimeError) as ctx:
                    burb.send_ep0_reboot(reg)
            self.assertIn("non-character", str(ctx.exception))

            # Symlink MUST be rejected by O_NOFOLLOW
            link = os.path.join(td, "sym_dev")
            os.symlink(reg, link)
            if hasattr(os, "O_NOFOLLOW"):
                with self.assertRaises(OSError):
                    burb.send_ep0_reboot(link)

            # Character device (PTY) succeeds with O_NOFOLLOW + S_ISCHR + exact EP0 vendor setup
            mfd, sfd = os.openpty()
            try:
                spath = os.ttyname(sfd)
                self.assertTrue(burb.is_char_device(spath))

                seen_flags: List[int] = []
                seen_ioctls: List[Tuple[int, burb.UsbDevFsCtrlTransfer]] = []
                real_open = os.open

                def _spy_open(path, flags, *args, **kwargs):
                    if path == spath:
                        seen_flags.append(flags)
                    return real_open(path, flags, *args, **kwargs)

                def _spy_ioctl(fd, req, arg):
                    seen_ioctls.append((req, arg))
                    return 0

                with mock.patch("os.open", side_effect=_spy_open), \
                     mock.patch("fcntl.ioctl", side_effect=_spy_ioctl):
                    burb.send_ep0_reboot(spath)

                self.assertEqual(len(seen_flags), 1)
                if hasattr(os, "O_NOFOLLOW"):
                    self.assertNotEqual(seen_flags[0] & os.O_NOFOLLOW, 0)
                self.assertEqual(len(seen_ioctls), 1)
                req, ctrl = seen_ioctls[0]
                self.assertEqual(req, burb._ioctl_iowr_u0())
                self.assertEqual(ctrl.bRequestType, 0x40)
                self.assertEqual(ctrl.bRequest, 0xB1)
                self.assertEqual(ctrl.wValue, 0xBA01)
                self.assertEqual(ctrl.wIndex, 0xB007)
                self.assertEqual(ctrl.wLength, 0)
            finally:
                os.close(mfd)
                os.close(sfd)


if __name__ == "__main__":
    unittest.main(verbosity=2)
