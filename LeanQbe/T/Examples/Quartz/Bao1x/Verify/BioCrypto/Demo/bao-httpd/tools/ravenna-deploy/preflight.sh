#!/bin/sh
# preflight.sh — Read-only host & boot1 pre-flight check for the Baochip-1x edge host (Alpine Linux / BusyBox ash).
# NEVER mutates RRAM, OWC, or boot1 state.

set -eu

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
CDC_DEV="${BAO_CDC:-/dev/bao-cdc}"
UF2_DEV="${BAO_UF2:-/dev/bao-uf2}"
TAP_IF="${BAO_TAP:-bao0}"
BRIDGE_BIN="${SCRIPT_DIR}/bin/bao-usb-bridge"
if [ -f "${SCRIPT_DIR}/bao_flash.py" ]; then
    FLASHER="${SCRIPT_DIR}/bao_flash.py"
else
    FLASHER="${SCRIPT_DIR}/../bao_flash.py"
fi
AUDIT_OUT="${BAO_AUDIT_OUT:-${SCRIPT_DIR}/last_boot1_audit.txt}"
HOST_ONLY=0

for arg in "$@"; do
    case "$arg" in
        --host-only) HOST_ONLY=1 ;;
        -h|--help)
            echo "Usage: $0 [--host-only]"
            echo "Env overrides: BAO_CDC=/dev/bao-cdc BAO_UF2=/dev/bao-uf2 BAO_TAP=bao-tap0 BAO_AUDIT_OUT=..."
            exit 0
            ;;
        *)
            echo "Unknown argument: $arg" >&2
            exit 2
            ;;
    esac
done

echo "=== [1/4] Host Environment ==="
echo "  User   : $(id)"
echo "  Kernel : $(uname -srm)"
if [ -f /etc/os-release ]; then
    . /etc/os-release
    echo "  Distro : ${PRETTY_NAME:-unknown}"
fi
if command -v python3 >/dev/null 2>&1; then
    echo "  Python : $(python3 --version 2>&1)"
else
    echo "  [FAIL] python3 not found in PATH" >&2
    exit 1
fi

if pgrep -x ModemManager >/dev/null 2>&1; then
    echo "  [WARN] ModemManager is RUNNING! Probing /dev/ttyACM* can permanently wedge Corigine USB PHY!" >&2
else
    echo "  ModemManager : not running (OK)"
fi

echo "=== [2/4] Device Nodes & TAP Interface ==="
for dev in "$CDC_DEV" "$UF2_DEV" /dev/net/tun; do
    if [ -e "$dev" ]; then
        ls -lL "$dev"
    else
        echo "  [WARN] Missing device: $dev"
    fi
done

if command -v ip >/dev/null 2>&1; then
    if ip link show dev "$TAP_IF" >/dev/null 2>&1; then
        ip -brief addr show dev "$TAP_IF"
    else
        echo "  [WARN] TAP interface '$TAP_IF' not present"
    fi
fi

if command -v lsusb >/dev/null 2>&1; then
    echo "  USB Baochip devices:"
    lsusb | grep -iE '1d50:6196|1209:01b0|1209:01b1|baochip' || echo "    (none matched by VID:PID)"
fi

if command -v uhubctl >/dev/null 2>&1; then
    echo "  uhubctl available (read-only probe):"
    uhubctl 2>&1 | head -n 20 || true
else
    echo "  uhubctl : not installed"
fi

echo "=== [3/4] Optional Legacy bao-usb-bridge Check ==="
if [ -x "$BRIDGE_BIN" ]; then
    "$BRIDGE_BIN" --help >/dev/null
    echo "  [OK] $BRIDGE_BIN executes cleanly"
else
    echo "  [INFO] $BRIDGE_BIN not present (not required for native USB-HS CDC-NCM 'bao0')"
fi

if [ "$HOST_ONLY" -eq 1 ]; then
    echo "=== [4/4] Skipping live boot1 CDC probe (--host-only) ==="
    exit 0
fi

echo "=== [4/4] Live boot1 Read-Only Reconnaissance ($CDC_DEV) ==="
if [ ! -r "$CDC_DEV" ] || [ ! -w "$CDC_DEV" ]; then
    echo "  [FAIL] Cannot read/write $CDC_DEV (is Dabao in boot1 mode?)" >&2
    exit 1
fi

python3 "$FLASHER" preflight --cdc "$CDC_DEV" --save-audit "$AUDIT_OUT"
echo "=== Preflight complete ==="
