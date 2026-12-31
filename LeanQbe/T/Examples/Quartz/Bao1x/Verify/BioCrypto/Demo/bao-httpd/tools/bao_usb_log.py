#!/usr/bin/env python3
"""Stream Baochip-1x (`bao1x-httpd`) live & boot/crash USB CDC-ACM logs over USB or SSH.

Auto-discovers the firmware's CDC-ACM log interface (`1d50:6196`, IF 02 in composite
CDC-NCM+CDC-ACM mode, or IF 00 in log-only crash-hold mode when USB Mass Storage is absent)
without depending on `99-bao.rules` having created `/dev/bao-log`. Pure Python 3 stdlib.

Examples:
  python3 bao_usb_log.py                  # stream live until Ctrl-C
  python3 bao_usb_log.py --dump 2.0       # capture buffered boot/crash log for 2s and exit
  ssh pi 'python3 ~/bao_usb_log.py --dump 2.0'
"""

import argparse
import glob
import os
import select
import stat
import sys
import termios
import time
from typing import Optional

VENDOR_ID = "1d50"
PRODUCT_ID = "6196"


def _read_ascii(path: str) -> Optional[str]:
    try:
        with open(path, "r", encoding="ascii") as f:
            return f.read().strip().lower()
    except OSError:
        return None


def _is_char(path: str) -> bool:
    try:
        return stat.S_ISCHR(os.stat(path).st_mode)
    except OSError:
        return False


def find_bao_log_tty(sysfs_root: str = "/sys/bus/usb/devices") -> str:
    if _is_char("/dev/bao-log"):
        return "/dev/bao-log"

    for vid_path in sorted(glob.glob(os.path.join(sysfs_root, "*", "idVendor"))):
        dev_dir = os.path.dirname(vid_path)
        if _read_ascii(vid_path) != VENDOR_ID:
            continue
        if _read_ascii(os.path.join(dev_dir, "idProduct")) != PRODUCT_ID:
            continue
        dev_name = os.path.basename(dev_dir)
        has_msc = False
        if02_tty: Optional[str] = None
        if00_tty: Optional[str] = None
        for if_dir in sorted(glob.glob(os.path.join(dev_dir, f"{dev_name}:*"))):
            ifnum = _read_ascii(os.path.join(if_dir, "bInterfaceNumber"))
            cls = _read_ascii(os.path.join(if_dir, "bInterfaceClass"))
            sub = _read_ascii(os.path.join(if_dir, "bInterfaceSubClass"))
            if cls == "08":
                has_msc = True
            if cls == "02" and sub == "02":
                for tty_dir in sorted(glob.glob(os.path.join(if_dir, "tty", "ttyACM*"))):
                    cand = os.path.join("/dev", os.path.basename(tty_dir))
                    if _is_char(cand):
                        if ifnum == "02":
                            if02_tty = cand
                        elif ifnum == "00":
                            if00_tty = cand
        if if02_tty:
            return if02_tty
        if if00_tty and not has_msc:
            return if00_tty
    raise RuntimeError(
        "Baochip-1x CDC-ACM log port not found (is bao1x-httpd running, or is the board in boot1?)"
    )


def configure_raw_tty(fd: int) -> None:
    attrs = termios.tcgetattr(fd)
    attrs[0] = 0  # iflag
    attrs[1] = 0  # oflag
    attrs[2] = termios.CS8 | termios.CREAD | termios.CLOCAL | termios.HUPCL
    attrs[3] = 0  # lflag
    attrs[4] = termios.B115200
    attrs[5] = termios.B115200
    attrs[6][termios.VMIN] = 0
    attrs[6][termios.VTIME] = 0
    termios.tcsetattr(fd, termios.TCSANOW, attrs)


def main() -> int:
    ap = argparse.ArgumentParser(description="Stream Baochip-1x USB CDC-ACM boot/runtime/crash log")
    ap.add_argument("--dev", default=None, help="Explicit tty path (default: auto-detect)")
    ap.add_argument(
        "--dump",
        type=float,
        default=0.0,
        help="Read for N seconds (or until idle) and exit (0 = stream forever)",
    )
    args = ap.parse_args()

    path = args.dev or find_bao_log_tty()
    fd = os.open(path, os.O_RDWR | os.O_NOCTTY | os.O_NONBLOCK | getattr(os, "O_NOFOLLOW", 0))
    try:
        configure_raw_tty(fd)
        deadline = (time.monotonic() + args.dump) if args.dump > 0 else None
        out = sys.stdout.buffer
        while True:
            timeout = 0.25
            if deadline is not None:
                rem = deadline - time.monotonic()
                if rem <= 0:
                    break
                timeout = min(timeout, rem)
            r, _, _ = select.select([fd], [], [], timeout)
            if not r:
                continue
            try:
                data = os.read(fd, 4096)
            except BlockingIOError:
                continue
            if not data:
                break
            out.write(data)
            out.flush()
    except KeyboardInterrupt:
        pass
    finally:
        os.close(fd)
    return 0


if __name__ == "__main__":
    sys.exit(main())
