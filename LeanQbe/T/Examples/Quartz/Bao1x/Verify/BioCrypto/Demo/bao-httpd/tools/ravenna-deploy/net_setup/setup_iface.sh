#!/bin/sh
# setup_iface.sh — Configure Baochip-1x host network interface on Alpine Linux edge host.
# Supports:
#   1) Native USB CDC-NCM / CDC-ECM (`bao0`, 10.77.0.1/30)
#   2) Userspace `bao-usbfs-bridge` / `bao-usb-bridge` TAP (`bao-tap0`, 10.77.0.1/30)
#   3) Read-only `status` inspection
#
# POSIX sh / BusyBox ash compatible.

set -eu

CIDR="${BAO_HOST_CIDR:-10.77.0.1/30}"
BAO_IP="${BAO_IP:-10.77.0.2}"
OWNER="${BAO_OWNER:-bao}"
MTU="${BAO_MTU:-1500}"
SKIP_FORWARD=0

usage() {
    cat <<EOF
Usage:
  $0 ncm [OPTIONS]      Configure native USB CDC-NCM/CDC-ECM interface (default: bao0)
  $0 tap [OPTIONS]      Create/configure persistent TAP for bao-usbfs-bridge (default: bao-tap0)
  $0 status [OPTIONS]   Show interface, route, sysctl, and nftables status (read-only)

Options:
  --iface <NAME>        Interface name (default: bao0 for ncm, bao-tap0 for tap)
  --cidr <IP/PREFIX>    Host point-to-point IPv4 CIDR (default: $CIDR)
  --mtu <BYTES>         Link MTU (default: $MTU)
  --owner <USER>        TAP owner user for unprivileged bridge (default: $OWNER)
  --no-forward          Do not toggle net.ipv4.ip_forward=1
  -h, --help            Show this help
EOF
}

if [ $# -lt 1 ]; then
    usage >&2
    exit 2
fi

MODE="$1"
shift

case "$MODE" in
    ncm)    IFACE="bao0" ;;
    tap)    IFACE="bao-tap0" ;;
    status) IFACE="" ;;
    -h|--help) usage; exit 0 ;;
    *) echo "[ERROR] Unknown mode: $MODE" >&2; usage >&2; exit 2 ;;
esac

while [ $# -gt 0 ]; do
    case "$1" in
        --iface) IFACE="$2"; shift 2 ;;
        --cidr) CIDR="$2"; shift 2 ;;
        --mtu) MTU="$2"; shift 2 ;;
        --owner) OWNER="$2"; shift 2 ;;
        --no-forward) SKIP_FORWARD=1; shift ;;
        -h|--help) usage; exit 0 ;;
        *) echo "[ERROR] Unknown option: $1" >&2; usage >&2; exit 2 ;;
    esac
done

require_root() {
    if [ "$(id -u)" -ne 0 ]; then
        echo "[ERROR] '$MODE' requires root (run with doas/sudo)" >&2
        exit 1
    fi
}

enable_forwarding() {
    if [ "$SKIP_FORWARD" -eq 1 ]; then
        return 0
    fi
    sysctl -w net.ipv4.ip_forward=1 >/dev/null
    # Avoid gratuitous IPv6 router-solicitation/autoconf traffic toward Baochip if unneeded
    if [ -w "/proc/sys/net/ipv6/conf/${IFACE}/disable_ipv6" ]; then
        sysctl -w "net.ipv6.conf.${IFACE}.disable_ipv6=1" >/dev/null 2>&1 || true
    fi
    # Loose reverse-path filter ensures clean DNAT + outbound NAT return paths
    if [ -w "/proc/sys/net/ipv4/conf/${IFACE}/rp_filter" ]; then
        sysctl -w "net.ipv4.conf.${IFACE}.rp_filter=2" >/dev/null 2>&1 || true
    fi
}

configure_ip() {
    ip link set dev "$IFACE" mtu "$MTU"
    ip addr flush dev "$IFACE" scope global 2>/dev/null || true
    ip addr replace "$CIDR" dev "$IFACE"
    ip link set dev "$IFACE" up
    enable_forwarding
}

do_status() {
    echo "=== Interfaces ==="
    for dev in bao0 bao-tap0 usb0; do
        if ip link show dev "$dev" >/dev/null 2>&1; then
            ip -brief addr show dev "$dev"
        fi
    done
    echo "=== IPv4 Forwarding & Routes (10.77.0.0/30) ==="
    echo "  net.ipv4.ip_forward = $(cat /proc/sys/net/ipv4/ip_forward 2>/dev/null || echo unknown)"
    ip route show 10.77.0.0/30 2>/dev/null || true
    ip route show default 2>/dev/null || true
    echo "=== USB Baochip Devices ==="
    if command -v lsusb >/dev/null 2>&1; then
        lsusb | grep -iE '1d50:6196|1209:01b0|1209:01b1|baochip' || echo "  (none matched)"
    fi
    echo "=== nftables (ip bao_edge) ==="
    if command -v nft >/dev/null 2>&1; then
        nft list table ip bao_edge 2>/dev/null || echo "  (table ip bao_edge not loaded or requires root)"
    else
        echo "  nft not installed"
    fi
}

case "$MODE" in
    status)
        do_status
        ;;
    ncm)
        require_root
        if ! ip link show dev "$IFACE" >/dev/null 2>&1; then
            echo "[ERROR] Interface '$IFACE' not found." >&2
            echo "  Hint: check 'ip -brief link' and 'dmesg | grep -iE \"cdc_ncm|cdc_ether|usb\"'." >&2
            echo "  If kernel named it 'usb0', either install 99-baochip-net.rules or pass '--iface usb0'." >&2
            exit 1
        fi
        configure_ip
        echo "[OK] Native USB interface '$IFACE' configured:"
        ip -brief addr show dev "$IFACE"
        echo "  ip_forward=$(cat /proc/sys/net/ipv4/ip_forward)"
        echo "  Next: ping -c 3 $BAO_IP"
        ;;
    tap)
        require_root
        if [ ! -e /dev/net/tun ]; then
            modprobe tun 2>/dev/null || true
        fi
        if ! ip link show dev "$IFACE" >/dev/null 2>&1; then
            ip tuntap add dev "$IFACE" mode tap user "$OWNER"
            echo "[OK] Created persistent TAP '$IFACE' owned by '$OWNER'"
        else
            echo "[OK] Reusing existing TAP '$IFACE'"
        fi
        configure_ip
        echo "[OK] TAP interface '$IFACE' configured:"
        ip -brief addr show dev "$IFACE"
        echo "  ip_forward=$(cat /proc/sys/net/ipv4/ip_forward)"
        echo "  Next (as unprivileged user '$OWNER'):"
        echo "    bao-usbfs-bridge bridge --vid 1d50 --pid 6196 --tap $IFACE --urbs 12 --urb-size 8192"
        echo "    # OR legacy CDC-ACM bridge:"
        echo "    ~/ravenna-deploy/bridge_tap.sh --tap $IFACE --wait 10 --crc"
        ;;
esac
