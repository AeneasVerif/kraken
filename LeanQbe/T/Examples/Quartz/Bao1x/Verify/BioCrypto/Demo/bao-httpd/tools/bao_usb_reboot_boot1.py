#!/usr/bin/env python3
"""Local-USB-only Baochip-1x graceful reboot into boot1 via EP0 vendor control transfer.

Uses Linux usbdevfs (`USBDEVFS_CONTROL` ioctl) on `/dev/bus/usb/BBB/DDD` (owned by
`bao:0600` via `/etc/udev/rules.d/99-bao.rules`). Physically unreachable from IP/UDP/TCP/WAN.

Anti-lockout safety (composite CDC-NCM + CDC-ACM):
  Detects `boot1` strictly via sysfs USB interface classes on `1d50:6196` (presence of
  USB Mass Storage class `08` + IF 00 CDC-ACM `02/02` and ABSENCE of CDC-NCM `02/0d`),
  never trusting `/dev/bao-cdc` alone. That guarantees reliable EP0 reboot even on hosts
  whose `99-bao.rules` predates the composite CDC-ACM `/dev/bao-log` interface.

Request encoding (must match `crates/bao1x-usb-ncm/src/ncm.rs`):
  bmRequestType = 0x40 (Host-to-Device | Vendor | Device)
  bRequest      = 0xB1 (VENDOR_REQ_BAO_REBOOT_BOOT1)
  wValue        = 0xBA01
  wIndex        = 0xB007
  wLength       = 0
"""

import ctypes
import fcntl
import glob
import os
import stat
import sys
import time
from typing import Optional, Set, Tuple

VENDOR_ID = "1d50"
PRODUCT_ID = "6196"
BM_REQUEST_TYPE = 0x40
B_REQUEST = 0xB1
W_VALUE = 0xBA01
W_INDEX = 0xB007
TIMEOUT_MS = 1000


class UsbDevFsCtrlTransfer(ctypes.Structure):
    _fields_ = [
        ("bRequestType", ctypes.c_uint8),
        ("bRequest", ctypes.c_uint8),
        ("wValue", ctypes.c_uint16),
        ("wIndex", ctypes.c_uint16),
        ("wLength", ctypes.c_uint16),
        ("timeout", ctypes.c_uint32),
        ("data", ctypes.c_void_p),
    ]


def _ioctl_iowr_u0() -> int:
    size = ctypes.sizeof(UsbDevFsCtrlTransfer)
    return (3 << 30) | (size << 16) | (ord("U") << 8) | 0


def _read_ascii(path: str) -> Optional[str]:
    try:
        with open(path, "r", encoding="ascii") as f:
            return f.read().strip().lower()
    except OSError:
        return None


def is_char_device(path: str) -> bool:
    try:
        st = os.stat(path)
    except OSError:
        return False
    return stat.S_ISCHR(st.st_mode)


def inspect_baochip_interfaces(dev_dir: str) -> Tuple[Set[Tuple[str, str, str]], Optional[str]]:
    """Return (set of (ifnum, class, subclass), tty_devnode_for_if00) for a USB device dir."""
    dev_name = os.path.basename(dev_dir)
    ifaces: Set[Tuple[str, str, str]] = set()
    if00_tty: Optional[str] = None
    for if_dir in sorted(glob.glob(os.path.join(dev_dir, f"{dev_name}:*"))):
        ifnum = _read_ascii(os.path.join(if_dir, "bInterfaceNumber"))
        cls = _read_ascii(os.path.join(if_dir, "bInterfaceClass"))
        sub = _read_ascii(os.path.join(if_dir, "bInterfaceSubClass"))
        if ifnum is None or cls is None or sub is None:
            continue
        ifaces.add((ifnum, cls, sub))
        if ifnum == "00" and cls == "02" and sub == "02":
            for tty_dir in sorted(glob.glob(os.path.join(if_dir, "tty", "ttyACM*"))):
                cand = os.path.join("/dev", os.path.basename(tty_dir))
                if is_char_device(cand):
                    if00_tty = cand
                    break
    return ifaces, if00_tty


def is_boot1_interfaces(ifaces: Set[Tuple[str, str, str]]) -> bool:
    """True iff sysfs interfaces match boot1 (IF00 CDC-ACM + USB Mass Storage, NO CDC-NCM)."""
    has_if00_acm = ("00", "02", "02") in ifaces
    has_msc = any(cls == "08" for (_, cls, _) in ifaces)
    has_ncm = any(cls == "02" and sub == "0d" for (_, cls, sub) in ifaces)
    return has_if00_acm and has_msc and not has_ncm


def find_baochip_usb_device(
    sysfs_root: str = "/sys/bus/usb/devices",
) -> Tuple[str, Set[Tuple[str, str, str]], Optional[str]]:
    """Return (usb_devnode, interfaces, if00_tty) for Baochip-1x (1d50:6196)."""
    for vid_path in sorted(glob.glob(os.path.join(sysfs_root, "*", "idVendor"))):
        dev_dir = os.path.dirname(vid_path)
        vid = _read_ascii(vid_path)
        pid = _read_ascii(os.path.join(dev_dir, "idProduct"))
        if vid != VENDOR_ID or pid != PRODUCT_ID:
            continue
        bus_s = _read_ascii(os.path.join(dev_dir, "busnum"))
        dev_s = _read_ascii(os.path.join(dev_dir, "devnum"))
        if bus_s is None or dev_s is None:
            continue
        try:
            bus = int(bus_s, 10)
            dev = int(dev_s, 10)
        except ValueError:
            continue
        node = f"/dev/bus/usb/{bus:03d}/{dev:03d}"
        if not is_char_device(node):
            continue
        ifaces, if00_tty = inspect_baochip_interfaces(dev_dir)
        return node, ifaces, if00_tty
    raise RuntimeError(f"Baochip-1x ({VENDOR_ID}:{PRODUCT_ID}) not found under {sysfs_root}")


def find_boot1_cdc(sysfs_root: str = "/sys/bus/usb/devices") -> Optional[str]:
    """Return boot1 CDC tty path iff Baochip-1x is genuinely in boot1 (not running bao1x-httpd)."""
    try:
        _, ifaces, if00_tty = find_baochip_usb_device(sysfs_root)
    except RuntimeError:
        return None
    if not is_boot1_interfaces(ifaces):
        return None
    if is_char_device("/dev/bao-cdc"):
        return "/dev/bao-cdc"
    return if00_tty


def send_ep0_reboot(devnode: str) -> None:
    fd = os.open(devnode, os.O_RDWR | getattr(os, "O_NOFOLLOW", 0))
    try:
        st = os.fstat(fd)
        if not stat.S_ISCHR(st.st_mode):
            raise RuntimeError(f"Refusing non-character USB devnode: {devnode}")
        ctrl = UsbDevFsCtrlTransfer(
            bRequestType=BM_REQUEST_TYPE,
            bRequest=B_REQUEST,
            wValue=W_VALUE,
            wIndex=W_INDEX,
            wLength=0,
            timeout=TIMEOUT_MS,
            data=None,
        )
        fcntl.ioctl(fd, _ioctl_iowr_u0(), ctrl)
    finally:
        os.close(fd)


def main() -> int:
    cdc = find_boot1_cdc()
    if cdc is not None:
        print(f"{cdc} already ready (boot1)")
        return 0

    node, ifaces, _ = find_baochip_usb_device()
    if is_boot1_interfaces(ifaces):
        print("/dev/bao-cdc already ready (boot1)")
        return 0

    print(f"Sending USB EP0 vendor reboot to {node} ({VENDOR_ID}:{PRODUCT_ID})...")
    send_ep0_reboot(node)

    for _ in range(48):
        time.sleep(0.25)
        cdc = find_boot1_cdc()
        if cdc is not None:
            print(f"{cdc} ready (boot1)")
            return 0

    print("ERROR: boot1 CDC device did not appear after USB EP0 reboot", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
