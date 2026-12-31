#!/usr/bin/env python3
"""
ncm_ep0_diag.py — Zero-dependency Linux `usbfs` EP0 Vendor Diagnostic tool
for Baochip-1x CDC-NCM (`bao1x-usb-ncm`, VID:PID `1d50:6196`).

Uses raw `USBDEVFS_CONTROL` (`fcntl.ioctl` on `/dev/bus/usb/BBB/DDD`) with
`bmRequestType=0xC0` (`USB_RECIP_DEVICE`, IN, Vendor) and `bRequest=0xBA`
(`VENDOR_REQ_BAO_DIAG`) — requires NO root, NO `pyusb`/`libusb`, and does NOT
detach the active Linux `cdc_ncm` kernel driver (`bao0`)!

Supported Vendor EP0 pages (`wValue`):
  0 — 64-byte LE `NcmDiag` + `EPENABLE`/`EPRUNNING` + RX/TX/parse state (`"BAOD"`)
  1 — First 64 bytes (`0x00..0x40`) of last received `EP2 OUT` `NTB16` buffer
  2 — First 64 bytes (`0x00..0x40`) of last transmitted `EP2 IN` `NTB16` buffer
  3 — Bytes `0x80..0xC0` (`128..192`) of last received `EP2 OUT` `NTB16` buffer
"""

from __future__ import annotations

import argparse
import ctypes
import dataclasses
import errno
import fcntl
import json
import os
import struct
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

# Default Baochip-1x CDC-NCM VID:PID (also overridable via --vid / --pid)
DEFAULT_VID = 0x1D50
DEFAULT_PID = 0x6196

# Vendor EP0 diagnostic request parameters (crates/bao1x-usb-ncm/src/descriptors.rs)
BM_REQUEST_TYPE_VENDOR_IN_DEV = 0xC0  # Device-to-Host | Vendor | Device recipient
B_REQUEST_BAO_DIAG = 0xBA
VENDOR_DIAG_MAGIC = b"BAOD"
DIAG_PAGE_LEN = 64

# Linux asm-generic/ioctl.h encoding helpers
_IOC_NRBITS = 8
_IOC_TYPEBITS = 8
_IOC_SIZEBITS = 14
_IOC_DIRBITS = 2

_IOC_NRSHIFT = 0
_IOC_TYPESHIFT = _IOC_NRSHIFT + _IOC_NRBITS
_IOC_SIZESHIFT = _IOC_TYPESHIFT + _IOC_TYPEBITS
_IOC_DIRSHIFT = _IOC_SIZESHIFT + _IOC_SIZEBITS

_IOC_WRITE = 1
_IOC_READ = 2


def _iowr(ioc_type: int, nr: int, size: int) -> int:
    return (
        ((_IOC_READ | _IOC_WRITE) << _IOC_DIRSHIFT)
        | (ioc_type << _IOC_TYPESHIFT)
        | (nr << _IOC_NRSHIFT)
        | (size << _IOC_SIZESHIFT)
    )


class UsbdevfsCtrlTransfer(ctypes.Structure):
    """Exact ABI match for Linux `<linux/usbdevice_fs.h>` `struct usbdevfs_ctrltransfer`.

    On 64-bit Linux (`x86_64` / `aarch64` / `riscv64`):
      0x00: __u8  bRequestType
      0x01: __u8  bRequest
      0x02: __u16 wValue
      0x04: __u16 wIndex
      0x06: __u16 wLength
      0x08: __u32 timeout (ms)
      0x0C: [4 bytes alignment padding]
      0x10: void *data (8 bytes)
      sizeof == 24 bytes -> USBDEVFS_CONTROL == 0xC0185500
    """

    _fields_ = [
        ("bRequestType", ctypes.c_uint8),
        ("bRequest", ctypes.c_uint8),
        ("wValue", ctypes.c_uint16),
        ("wIndex", ctypes.c_uint16),
        ("wLength", ctypes.c_uint16),
        ("timeout", ctypes.c_uint32),
        ("data", ctypes.c_void_p),
    ]


USBDEVFS_CONTROL = _iowr(ord("U"), 0, ctypes.sizeof(UsbdevfsCtrlTransfer))

# Exact 64-byte LE layout of `CorigineNcm::encode_vendor_diag_page0`
# (crates/bao1x-usb-ncm/src/ncm.rs:1737-1772)
PAGE0_STRUCT = struct.Struct("<4sIIIIIIIIBBBBIIIBBHII")
assert PAGE0_STRUCT.size == DIAG_PAGE_LEN

# NtbError::to_code() (crates/bao1x-usb-ncm/src/ntb16.rs:95-111)
NTB_PARSE_ERR_NAMES: Dict[int, str] = {
    0: "Ok",
    1: "BufferTooSmall",
    2: "Full",
    3: "Empty",
    4: "InvalidFrameLen",
    5: "InvalidNthHeader",
    6: "InvalidBlockLength",
    7: "InvalidNdpOffset",
    8: "InvalidNdpHeader",
    9: "MalformedNdpEntry",
    10: "NdpCycleOrOverlap",
    11: "DatagramOutOfBounds",
    12: "DatagramOverlap",
    13: "TooManyDatagrams",
}

# Corigine Event TRB CompletionCode (crates/bao1x-usb-ncm/src/trb.rs:112-127)
COMPLETION_CODE_NAMES: Dict[int, str] = {
    0: "Invalid",
    1: "Success",
    4: "UsbTransactionError",
    13: "ShortPacket",
    21: "EventRingFullError",
    23: "MissedServiceError",
    26: "Stopped",
    27: "StoppedLengthInvalid",
    192: "ProtocolStallError",
    193: "SetupTagMismatchError",
    194: "Halted",
    195: "HaltedLengthInvalid",
    196: "DisabledError",
    255: "Unknown",
}

# Corigine PortSpeed (crates/bao1x-usb-ncm/src/trb.rs:154-159)
PORT_SPEED_NAMES: Dict[int, str] = {
    0: "Invalid",
    1: "FullSpeed",
    2: "LowSpeed",
    3: "HighSpeed",
}

PAGE_DESCRIPTIONS: Dict[int, Tuple[str, int]] = {
    0: ("NcmDiag Live Telemetry Snapshot", 0x00),
    1: ("Last RX EP2 OUT NTB16 Head (0x00..0x40)", 0x00),
    2: ("Last TX EP2 IN NTB16 Head (0x00..0x40)", 0x00),
    3: ("Last RX EP2 OUT NTB16 Mid (0x80..0xC0)", 0x80),
}


class UsbfsError(RuntimeError):
    """Error raised when opening or querying a Linux `usbfs` device."""


@dataclass(frozen=True)
class UsbDeviceInfo:
    sysfs_name: str
    dev_path: str
    vid: int
    pid: int
    busnum: int
    devnum: int
    manufacturer: str = ""
    product: str = ""
    serial: str = ""
    speed: str = ""


@dataclass(frozen=True)
class NcmDiagPage0:
    magic: str
    rx_ntbs_ok: int
    rx_ntbs_malformed: int
    rx_frames: int
    tx_ntbs: int
    tx_completes: int
    tx_frames: int
    last_rx_actual_len: int
    last_rx_residual: int
    last_parse_err: int
    last_parse_err_name: str
    last_rx_comp_code: int
    last_rx_comp_name: str
    tx_inflight_count: int
    flags: int
    configured: bool
    link_up: bool
    data_alt1: bool
    ep2_in_en: bool
    ep2_out_en: bool
    ep1_in_en: bool
    speed_code: int
    speed_name: str
    hw_epenable: int
    hw_eprunning: int
    xfer_errors: int
    last_err_pei: int
    last_err_comp: int
    last_err_comp_name: str
    last_tx_len: int
    rx_nak_backpressure: int
    tx_full_drops: int
    ep0_stalls: int

    def to_dict(self) -> Dict[str, Any]:
        return dataclasses.asdict(self)


def _read_sysfs_str(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8", errors="replace").strip()
    except OSError:
        return ""


def _read_sysfs_hex(path: Path) -> Optional[int]:
    txt = _read_sysfs_str(path)
    if not txt:
        return None
    try:
        return int(txt, 16)
    except ValueError:
        return None


def _read_sysfs_int(path: Path) -> Optional[int]:
    txt = _read_sysfs_str(path)
    if not txt:
        return None
    try:
        return int(txt, 10)
    except ValueError:
        return None


def discover_usb_devices(
    vid: int = DEFAULT_VID,
    pid: int = DEFAULT_PID,
    sysfs_root: Path = Path("/sys/bus/usb/devices"),
    dev_root: Path = Path("/dev/bus/usb"),
) -> List[UsbDeviceInfo]:
    """Scan `/sys/bus/usb/devices` for USB devices matching `(vid, pid)`."""
    matches: List[UsbDeviceInfo] = []
    if not sysfs_root.is_dir():
        return matches

    for entry in sorted(sysfs_root.iterdir(), key=lambda p: p.name):
        # Skip USB interface entries (e.g. "1-2:1.0") and non-directories
        if ":" in entry.name or not entry.is_dir():
            continue
        dev_vid = _read_sysfs_hex(entry / "idVendor")
        dev_pid = _read_sysfs_hex(entry / "idProduct")
        if dev_vid != vid or dev_pid != pid:
            continue
        busnum = _read_sysfs_int(entry / "busnum")
        devnum = _read_sysfs_int(entry / "devnum")
        if busnum is None or devnum is None:
            continue
        dev_path = str(dev_root / f"{busnum:03d}" / f"{devnum:03d}")
        matches.append(
            UsbDeviceInfo(
                sysfs_name=entry.name,
                dev_path=dev_path,
                vid=dev_vid,
                pid=dev_pid,
                busnum=busnum,
                devnum=devnum,
                manufacturer=_read_sysfs_str(entry / "manufacturer"),
                product=_read_sysfs_str(entry / "product"),
                serial=_read_sysfs_str(entry / "serial"),
                speed=_read_sysfs_str(entry / "speed"),
            )
        )
    return matches


def control_transfer_in(
    fd: int,
    bm_request_type: int,
    b_request: int,
    w_value: int,
    w_index: int = 0,
    w_length: int = DIAG_PAGE_LEN,
    timeout_ms: int = 1000,
    ioctl_fn: Callable[[int, int, Any, bool], int] = fcntl.ioctl,
) -> bytes:
    """Execute a raw Linux `USBDEVFS_CONTROL` IN transfer without claiming any interface."""
    if not (0 <= w_length <= 4096):
        raise ValueError(f"w_length out of range: {w_length}")
    rx_buf = (ctypes.c_uint8 * w_length)()
    ctrl = UsbdevfsCtrlTransfer(
        bRequestType=bm_request_type & 0xFF,
        bRequest=b_request & 0xFF,
        wValue=w_value & 0xFFFF,
        wIndex=w_index & 0xFFFF,
        wLength=w_length & 0xFFFF,
        timeout=timeout_ms & 0xFFFFFFFF,
        data=ctypes.addressof(rx_buf) if w_length > 0 else 0,
    )
    try:
        nbytes = ioctl_fn(fd, USBDEVFS_CONTROL, ctrl, True)
    except OSError as exc:
        if exc.errno == errno.EPIPE:
            raise UsbfsError(
                f"EP0 STALL (EPIPE) on request 0x{bm_request_type:02X}/0x{b_request:02X} "
                f"wValue={w_value} — firmware may not implement VENDOR_REQ_BAO_DIAG or invalid page"
            ) from exc
        if exc.errno == errno.ENODEV:
            raise UsbfsError("USB device disconnected (ENODEV)") from exc
        if exc.errno in (errno.ETIMEDOUT, errno.ETIME):
            raise UsbfsError(f"EP0 control transfer timed out after {timeout_ms} ms") from exc
        raise UsbfsError(f"USBDEVFS_CONTROL ioctl failed: {exc}") from exc

    if not isinstance(nbytes, int) or nbytes < 0:
        raise UsbfsError(f"Unexpected USBDEVFS_CONTROL return value: {nbytes!r}")
    return bytes(rx_buf[: min(nbytes, w_length)])


def read_diag_page(
    fd: int,
    w_value: int,
    length: int = DIAG_PAGE_LEN,
    timeout_ms: int = 1000,
    ioctl_fn: Callable[[int, int, Any, bool], int] = fcntl.ioctl,
) -> bytes:
    """Read a `VENDOR_REQ_BAO_DIAG` (`0xC0 / 0xBA`) page from an open usbfs fd."""
    return control_transfer_in(
        fd=fd,
        bm_request_type=BM_REQUEST_TYPE_VENDOR_IN_DEV,
        b_request=B_REQUEST_BAO_DIAG,
        w_value=w_value,
        w_index=0,
        w_length=length,
        timeout_ms=timeout_ms,
        ioctl_fn=ioctl_fn,
    )


def decode_diag_page0(raw: bytes) -> NcmDiagPage0:
    """Decode the 64-byte LE `wValue=0` `NcmDiag` telemetry page."""
    if len(raw) < PAGE0_STRUCT.size:
        raise ValueError(
            f"Diagnostic page 0 truncated: expected {PAGE0_STRUCT.size} bytes, got {len(raw)}"
        )
    (
        magic_bytes,
        rx_ntbs_ok,
        rx_ntbs_malformed,
        rx_frames,
        tx_ntbs,
        tx_completes,
        tx_frames,
        last_rx_actual_len,
        last_rx_residual,
        last_parse_err,
        last_rx_comp_code,
        tx_inflight_count,
        flags,
        hw_epenable,
        hw_eprunning,
        xfer_errors,
        last_err_pei,
        last_err_comp,
        last_tx_len,
        rx_nak_backpressure,
        stall_drop,
    ) = PAGE0_STRUCT.unpack_from(raw, 0)

    if magic_bytes != VENDOR_DIAG_MAGIC:
        raise ValueError(
            f"Bad diagnostic magic: expected {VENDOR_DIAG_MAGIC!r}, got {magic_bytes!r}"
        )

    speed_code = (flags >> 6) & 0x03
    tx_full_drops = stall_drop & 0xFFFF
    ep0_stalls = (stall_drop >> 16) & 0xFFFF

    return NcmDiagPage0(
        magic=magic_bytes.decode("ascii"),
        rx_ntbs_ok=rx_ntbs_ok,
        rx_ntbs_malformed=rx_ntbs_malformed,
        rx_frames=rx_frames,
        tx_ntbs=tx_ntbs,
        tx_completes=tx_completes,
        tx_frames=tx_frames,
        last_rx_actual_len=last_rx_actual_len,
        last_rx_residual=last_rx_residual,
        last_parse_err=last_parse_err,
        last_parse_err_name=NTB_PARSE_ERR_NAMES.get(
            last_parse_err, f"Unknown({last_parse_err})"
        ),
        last_rx_comp_code=last_rx_comp_code,
        last_rx_comp_name=COMPLETION_CODE_NAMES.get(
            last_rx_comp_code, f"Unknown({last_rx_comp_code})"
        ),
        tx_inflight_count=tx_inflight_count,
        flags=flags,
        configured=bool(flags & 0x01),
        link_up=bool(flags & 0x02),
        data_alt1=bool(flags & 0x04),
        ep2_in_en=bool(flags & 0x08),
        ep2_out_en=bool(flags & 0x10),
        ep1_in_en=bool(flags & 0x20),
        speed_code=speed_code,
        speed_name=PORT_SPEED_NAMES.get(speed_code, f"Unknown({speed_code})"),
        hw_epenable=hw_epenable,
        hw_eprunning=hw_eprunning,
        xfer_errors=xfer_errors,
        last_err_pei=last_err_pei,
        last_err_comp=last_err_comp,
        last_err_comp_name=COMPLETION_CODE_NAMES.get(
            last_err_comp, f"Unknown({last_err_comp})"
        ),
        last_tx_len=last_tx_len,
        rx_nak_backpressure=rx_nak_backpressure,
        tx_full_drops=tx_full_drops,
        ep0_stalls=ep0_stalls,
    )


def decode_pei_mask(mask: int) -> List[str]:
    """Decode Corigine `EPENABLE`/`EPRUNNING` bitmask into human-readable PEI names."""
    names: List[str] = []
    for pei in range(10):
        if mask & (1 << pei):
            ep_num = pei // 2
            direction = "OUT" if (pei & 1) else "IN"
            names.append(f"PEI{pei}(EP{ep_num}_{direction})")
    return names


def decode_ntb16_head(raw: bytes) -> Optional[Dict[str, Any]]:
    """Decode `NTH16` (and inline `NDP16` if present within `raw`) from a captured 64 B buffer."""
    if len(raw) < 12 or raw[0:4] != b"NCMH":
        return None
    hdr_len, seq, block_len, ndp_idx = struct.unpack_from("<HHHH", raw, 4)
    info: Dict[str, Any] = {
        "nth16_sig": "NCMH",
        "wHeaderLength": hdr_len,
        "wSequence": seq,
        "wBlockLength": block_len,
        "wNdpIndex": ndp_idx,
    }
    if 12 <= ndp_idx <= len(raw) - 8:
        ndp_sig = raw[ndp_idx : ndp_idx + 4]
        ndp_len, next_ndp = struct.unpack_from("<HH", raw, ndp_idx + 4)
        datagrams: List[Tuple[int, int]] = []
        pos = ndp_idx + 8
        limit = min(len(raw), ndp_idx + ndp_len) if ndp_len >= 8 else len(raw)
        while pos + 4 <= limit:
            dg_idx, dg_len = struct.unpack_from("<HH", raw, pos)
            if dg_idx == 0 and dg_len == 0:
                break
            datagrams.append((dg_idx, dg_len))
            pos += 4
        info["ndp16"] = {
            "sig": ndp_sig.decode("ascii", errors="replace"),
            "wLength": ndp_len,
            "wNextNdpIndex": next_ndp,
            "datagrams_in_head": datagrams,
        }
    return info


def format_hex_dump(data: bytes, base_offset: int = 0, width: int = 16) -> str:
    """Format canonical 16-byte-per-line hex + ASCII dump."""
    lines: List[str] = []
    for off in range(0, len(data), width):
        chunk = data[off : off + width]
        hex_left = " ".join(f"{b:02x}" for b in chunk[:8])
        hex_right = " ".join(f"{b:02x}" for b in chunk[8:])
        hex_col = f"{hex_left:<23}  {hex_right:<23}"
        ascii_col = "".join(chr(b) if 0x20 <= b <= 0x7E else "." for b in chunk)
        lines.append(f"  0x{base_offset + off:04x}: {hex_col}  |{ascii_col}|")
    return "\n".join(lines)


def format_page0_text(d: NcmDiagPage0, prev: Optional[NcmDiagPage0] = None) -> str:
    """Format decoded `NcmDiagPage0` into a compact, readable diagnostic report."""

    def delta(cur: int, field: str) -> str:
        if prev is None:
            return ""
        diff = cur - getattr(prev, field)
        return f" ({diff:+d})" if diff != 0 else ""

    en_peis = ", ".join(decode_pei_mask(d.hw_epenable)) or "none"
    run_peis = ", ".join(decode_pei_mask(d.hw_eprunning)) or "none"
    lines = [
        f"  Magic / State : {d.magic}  speed={d.speed_name}({d.speed_code})  "
        f"configured={int(d.configured)} link_up={int(d.link_up)} data_alt1={int(d.data_alt1)} "
        f"(flags=0x{d.flags:02x})",
        f"  Endpoints     : ep1_in={int(d.ep1_in_en)} ep2_in={int(d.ep2_in_en)} ep2_out={int(d.ep2_out_en)} "
        f"tx_inflight={d.tx_inflight_count}",
        f"  HW EPENABLE   : 0x{d.hw_epenable:08x} [{en_peis}]",
        f"  HW EPRUNNING  : 0x{d.hw_eprunning:08x} [{run_peis}]",
        f"  RX Counters   : ntbs_ok={d.rx_ntbs_ok}{delta(d.rx_ntbs_ok, 'rx_ntbs_ok')}  "
        f"malformed={d.rx_ntbs_malformed}{delta(d.rx_ntbs_malformed, 'rx_ntbs_malformed')}  "
        f"frames={d.rx_frames}{delta(d.rx_frames, 'rx_frames')}  "
        f"nak_bp={d.rx_nak_backpressure}{delta(d.rx_nak_backpressure, 'rx_nak_backpressure')}",
        f"  TX Counters   : ntbs={d.tx_ntbs}{delta(d.tx_ntbs, 'tx_ntbs')}  "
        f"completes={d.tx_completes}{delta(d.tx_completes, 'tx_completes')}  "
        f"frames={d.tx_frames}{delta(d.tx_frames, 'tx_frames')}  "
        f"full_drops={d.tx_full_drops}{delta(d.tx_full_drops, 'tx_full_drops')}  "
        f"last_tx_len={d.last_tx_len}",
        f"  Last RX State : actual_len={d.last_rx_actual_len}  residual={d.last_rx_residual}  "
        f"comp={d.last_rx_comp_code}({d.last_rx_comp_name})  "
        f"parse_err={d.last_parse_err}({d.last_parse_err_name})",
        f"  Errors        : xfer_errors={d.xfer_errors}{delta(d.xfer_errors, 'xfer_errors')}  "
        f"last_err_pei={d.last_err_pei}  last_err_comp={d.last_err_comp}({d.last_err_comp_name})  "
        f"ep0_stalls={d.ep0_stalls}{delta(d.ep0_stalls, 'ep0_stalls')}",
    ]
    return "\n".join(lines)


def open_usbfs_device(dev_path: str) -> int:
    """Open a `/dev/bus/usb/BBB/DDD` node with `O_RDWR` (needed by Linux `USBDEVFS_CONTROL`)."""
    try:
        return os.open(dev_path, os.O_RDWR)
    except PermissionError as exc:
        raise UsbfsError(
            f"Permission denied opening {dev_path} (O_RDWR). "
            "Ensure your user owns/has rw access to the USB device node via udev rules."
        ) from exc
    except OSError as exc:
        raise UsbfsError(f"Failed to open {dev_path}: {exc}") from exc


def resolve_device_path(
    dev_path: Optional[str] = None,
    vid: int = DEFAULT_VID,
    pid: int = DEFAULT_PID,
    index: int = 0,
    sysfs_root: Path = Path("/sys/bus/usb/devices"),
    dev_root: Path = Path("/dev/bus/usb"),
) -> Tuple[str, Optional[UsbDeviceInfo]]:
    """Resolve an explicit `--dev` path or auto-discover `(vid, pid)` in sysfs."""
    if dev_path:
        return dev_path, None
    matches = discover_usb_devices(vid=vid, pid=pid, sysfs_root=sysfs_root, dev_root=dev_root)
    if not matches:
        raise UsbfsError(
            f"No USB device found matching {vid:04x}:{pid:04x} under {sysfs_root}. "
            "Is Baochip-1x running CDC-NCM firmware?"
        )
    if index < 0 or index >= len(matches):
        raise UsbfsError(
            f"Device index {index} out of range (found {len(matches)} device(s) matching {vid:04x}:{pid:04x})"
        )
    chosen = matches[index]
    return chosen.dev_path, chosen


def query_diag_pages(
    dev_path: str,
    pages: Sequence[int] = (0, 1),
    timeout_ms: int = 1000,
    ioctl_fn: Callable[[int, int, Any, bool], int] = fcntl.ioctl,
    open_fn: Callable[[str], int] = open_usbfs_device,
    close_fn: Callable[[int], None] = os.close,
) -> Dict[str, Any]:
    """Query the requested EP0 diagnostic pages and return a structured dictionary."""
    fd = open_fn(dev_path)
    try:
        result: Dict[str, Any] = {
            "dev_path": dev_path,
            "timestamp_unix": time.time(),
            "pages": {},
        }
        for page in pages:
            raw = read_diag_page(fd, w_value=page, length=DIAG_PAGE_LEN, timeout_ms=timeout_ms, ioctl_fn=ioctl_fn)
            if page == 0:
                decoded = decode_diag_page0(raw)
                result["page0"] = decoded.to_dict()
                result["pages"]["0"] = {
                    "raw_hex": raw.hex(),
                    "decoded": decoded.to_dict(),
                }
            else:
                entry: Dict[str, Any] = {
                    "length": len(raw),
                    "raw_hex": raw.hex(),
                }
                if page in (1, 2):
                    ntb = decode_ntb16_head(raw)
                    if ntb is not None:
                        entry["ntb16"] = ntb
                result["pages"][str(page)] = entry
        return result
    finally:
        close_fn(fd)


def _parse_hex_u16(value: str) -> int:
    v = int(value, 16)
    if not (0 <= v <= 0xFFFF):
        raise argparse.ArgumentTypeError(f"Expected 16-bit hex value, got {value!r}")
    return v


def _parse_pages(spec: str) -> List[int]:
    if spec.strip().lower() == "all":
        return [0, 1, 2, 3]
    out: List[int] = []
    for tok in spec.split(","):
        tok = tok.strip()
        if not tok:
            continue
        p = int(tok, 0)
        if p not in (0, 1, 2, 3):
            raise argparse.ArgumentTypeError(f"Unsupported page {p} (valid: 0, 1, 2, 3, or 'all')")
        if p not in out:
            out.append(p)
    if not out:
        raise argparse.ArgumentTypeError("At least one page must be specified")
    return out


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        prog="ncm_ep0_diag.py",
        description=(
            "Zero-dependency Linux usbfs EP0 Vendor Diagnostic reader "
            "(bmRequestType=0xC0, bRequest=0xBA) for Baochip-1x CDC-NCM (1d50:6196)"
        ),
    )
    ap.add_argument("--dev", default=None, help="Explicit usbfs path (e.g. /dev/bus/usb/001/005)")
    ap.add_argument(
        "--vid",
        type=_parse_hex_u16,
        default=DEFAULT_VID,
        help=f"USB Vendor ID in hex (default: {DEFAULT_VID:04x})",
    )
    ap.add_argument(
        "--pid",
        type=_parse_hex_u16,
        default=DEFAULT_PID,
        help=f"USB Product ID in hex (default: {DEFAULT_PID:04x})",
    )
    ap.add_argument("--index", type=int, default=0, help="Device index if multiple match VID:PID (default: 0)")
    ap.add_argument(
        "--page",
        type=_parse_pages,
        default=[0, 1],
        help="Pages to read: comma-separated subset of 0,1,2,3 or 'all' (default: 0,1)",
    )
    ap.add_argument("--all", action="store_true", help="Read all 4 diagnostic pages (0,1,2,3)")
    ap.add_argument("--timeout-ms", type=int, default=1000, help="EP0 control transfer timeout in ms (default: 1000)")
    ap.add_argument("--watch", type=float, default=0.0, help="Poll continuously every N seconds (0 = single shot)")
    ap.add_argument("--json", action="store_true", dest="as_json", help="Emit machine-readable JSON output")
    return ap


def _render_report(
    dev_path: str,
    dev_info: Optional[UsbDeviceInfo],
    pages: Sequence[int],
    raw_pages: Dict[int, bytes],
    prev_page0: Optional[NcmDiagPage0] = None,
) -> Tuple[str, Optional[NcmDiagPage0]]:
    lines: List[str] = []
    if dev_info is not None:
        desc = f"{dev_info.vid:04x}:{dev_info.pid:04x} ({dev_info.product or 'Baochip-1x'} sn={dev_info.serial or '?'})"
        lines.append(f"=== Baochip-1x NCM EP0 Diag: {dev_path} [{desc} speed={dev_info.speed or '?'} Mbps] ===")
    else:
        lines.append(f"=== Baochip-1x NCM EP0 Diag: {dev_path} ===")

    cur_page0: Optional[NcmDiagPage0] = None
    for page in pages:
        raw = raw_pages[page]
        title, base_off = PAGE_DESCRIPTIONS.get(page, (f"Vendor Page {page}", 0))
        lines.append(f"\n[wValue={page}] {title} ({len(raw)} B):")
        if page == 0:
            cur_page0 = decode_diag_page0(raw)
            lines.append(format_page0_text(cur_page0, prev=prev_page0))
        else:
            if page in (1, 2):
                ntb = decode_ntb16_head(raw)
                if ntb is not None:
                    hdr = (
                        f"  NTH16: sig={ntb['nth16_sig']} hdr_len={ntb['wHeaderLength']} "
                        f"seq={ntb['wSequence']} block_len={ntb['wBlockLength']} ndp_idx={ntb['wNdpIndex']}"
                    )
                    lines.append(hdr)
                    ndp = ntb.get("ndp16")
                    if ndp:
                        lines.append(
                            f"  NDP16: sig={ndp['sig']!r} len={ndp['wLength']} "
                            f"next={ndp['wNextNdpIndex']} datagrams={ndp['datagrams_in_head']}"
                        )
            lines.append(format_hex_dump(raw, base_offset=base_off))
    return "\n".join(lines), cur_page0


def main(
    argv: Optional[Sequence[str]] = None,
    ioctl_fn: Callable[[int, int, Any, bool], int] = fcntl.ioctl,
    open_fn: Callable[[str], int] = open_usbfs_device,
    close_fn: Callable[[int], None] = os.close,
    sysfs_root: Path = Path("/sys/bus/usb/devices"),
    dev_root: Path = Path("/dev/bus/usb"),
) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    pages = [0, 1, 2, 3] if args.all else list(args.page)

    dev_path, dev_info = resolve_device_path(
        dev_path=args.dev,
        vid=args.vid,
        pid=args.pid,
        index=args.index,
        sysfs_root=sysfs_root,
        dev_root=dev_root,
    )

    prev_p0: Optional[NcmDiagPage0] = None
    while True:
        if args.as_json:
            payload = query_diag_pages(
                dev_path=dev_path,
                pages=pages,
                timeout_ms=args.timeout_ms,
                ioctl_fn=ioctl_fn,
                open_fn=open_fn,
                close_fn=close_fn,
            )
            if dev_info is not None:
                payload["device"] = dataclasses.asdict(dev_info)
            print(json.dumps(payload, indent=2))
        else:
            fd = open_fn(dev_path)
            try:
                raw_pages = {
                    p: read_diag_page(fd, w_value=p, length=DIAG_PAGE_LEN, timeout_ms=args.timeout_ms, ioctl_fn=ioctl_fn)
                    for p in pages
                }
            finally:
                close_fn(fd)
            text, prev_p0 = _render_report(dev_path, dev_info, pages, raw_pages, prev_page0=prev_p0)
            print(text)

        if args.watch <= 0:
            return 0
        try:
            time.sleep(args.watch)
        except KeyboardInterrupt:
            return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (UsbfsError, ValueError, OSError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
