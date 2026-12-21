#!/usr/bin/env python3
"""A stand-in for vmm-kvm and vmm-hvf for development: runs the kvm guest under QEMU's system
emulator (TCG), with the same command line, protocol and exit status (see kvm.py).

    qemu-vmm.py QEMU GUEST INPUT OUTPUT OUTSIZE TIMEOUT_S [CPU]

QEMU is the path of qemu-system-aarch64. The machine is `virt` (RAM from 0x40000000, PSCI over
HVC at EL1) with `-cpu max` and 128 MiB. QEMU puts its device tree at the start of RAM unless it
boots a kernel, so the guest goes in as one (`-kernel`: loaded at 0x40080000 and entered at EL1
from QEMU's boot stub; the guest uses no absolute address of its own); the input is loaded with
the generic loader, and the output region is saved over QMP once the guest powers off. CPU is
ignored.

What TCG can show: that the guest works (page tables, EL0 entry and exit, the records) and the
configurations QEMU implements (alignment checking, big-endian EL0 data, top-byte-ignore). It does
not check SP alignment (`SCTLR_EL1.SA0`), so the misaligned-SP tests complete there whatever the
configuration. It is not hardware: the kvm step's results come from KVM or Hypervisor.framework.
"""

import json
import os
import select
import socket
import subprocess
import sys
import tempfile
import time

RAM_MB = 128
INPUT_ADDR, OUTPUT_ADDR = 0x40400000, 0x41000000


def main():
    if len(sys.argv) not in (7, 8):
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    qemu, guest, inp, out, outsize, timeout = sys.argv[1:7]
    outsize, timeout = int(outsize, 0), float(timeout)
    with tempfile.TemporaryDirectory(prefix="kasl-qemu-") as tmp:
        sock = os.path.join(tmp, "qmp")
        cmd = [qemu, "-machine", "virt,gic-version=3", "-cpu", "max", "-accel", "tcg",
               "-m", f"{RAM_MB}M", "-display", "none", "-serial", "none", "-monitor", "none",
               "-nodefaults", "-no-shutdown", "-qmp", f"unix:{sock},server=on,wait=off",
               "-kernel", guest,
               "-device", f"loader,file={inp},addr={INPUT_ADDR:#x},force-raw=on"]
        # (paused until QMP is ready, so that no event is missed)
        p = subprocess.Popen(cmd + ["-S"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        deadline = time.monotonic() + timeout
        s = None
        while time.monotonic() < deadline and p.poll() is None:
            try:
                s = socket.socket(socket.AF_UNIX)
                s.connect(sock)
                break
            except OSError:
                s = None
                time.sleep(0.05)
        if s is None:
            p.kill()
            print(f"vmm: error cannot start {qemu}: {p.communicate()[1].decode()[:500]}")
            return 2
        buf = b""
        events = []

        def message(until):
            """The next QMP message, or None at `until`."""
            nonlocal buf
            while b"\n" not in buf:
                left = until - time.monotonic()
                if left <= 0 or not select.select([s], [], [], left)[0]:
                    return None
                chunk = s.recv(65536)
                if not chunk:
                    return None
                buf += chunk
            line, buf = buf.split(b"\n", 1)
            return json.loads(line)

        def send(cmd, **args):
            s.sendall((json.dumps({"execute": cmd, "arguments": args} if args else
                                  {"execute": cmd}) + "\n").encode())
            while True:
                m = message(time.monotonic() + 30)
                if m is None:
                    return {"error": "no answer"}
                if "return" in m or "error" in m:
                    return m
                events.append(m)

        message(time.monotonic() + 30)
        send("qmp_capabilities")
        send("cont")
        status = 3
        while status:
            if any(e.get("event") == "SHUTDOWN" for e in events):
                status = 0
                break
            m = message(deadline)
            if m is None:
                break
            events.append(m)
        if status:
            send("stop")
        r = send("pmemsave", val=OUTPUT_ADDR, size=outsize, filename=os.path.abspath(out))
        send("quit")
        try:
            p.wait(timeout=10)
        except subprocess.TimeoutExpired:
            p.kill()
        if "error" in r:
            print(f"vmm: error pmemsave: {r['error']}")
            return 2
        print("vmm: ok (qemu)" if status == 0 else f"vmm: timeout after {timeout:g} s (qemu)")
        return status


if __name__ == "__main__":
    sys.exit(main())
