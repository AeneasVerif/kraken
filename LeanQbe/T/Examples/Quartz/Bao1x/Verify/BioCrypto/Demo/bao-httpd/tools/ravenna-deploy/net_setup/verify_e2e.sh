#!/bin/sh
# verify_e2e.sh — End-to-end verification ladder for Baochip-1x on the edge host.
#
# Stages:
#   ping     -> ICMP reachability (10.77.0.2)
#   curl     -> HTTPS GET / (Brotli/gzip) + /stats
#   tls      -> OpenSSL TLS 1.3 handshake + PQ group negotiation probe
#   loadgen  -> Static hn-loadgen suite (burst, mixed, pq-ch, slowloris)
#   all      -> Runs ping -> curl -> tls -> loadgen sequentially
#
# POSIX sh / BusyBox ash compatible.

set -eu

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
LOADGEN_BIN="${SCRIPT_DIR}/bin/hn-loadgen"
BAO_IP="${BAO_IP:-10.77.0.2}"
BAO_HOST="${BAO_HOST:-$BAO_IP}"
BAO_PORT="${BAO_PORT:-443}"
RESULTS_DIR="${RESULTS_DIR:-${SCRIPT_DIR}/results}"
DURATION="${DURATION:-15s}"
BURST_RATE="${BURST_RATE:-250}"
MIXED_RATE="${MIXED_RATE:-400}"
CONCURRENCY="${CONCURRENCY:-32}"
SLOW_CONNS="${SLOW_CONNS:-64}"
CACERT="${CACERT:-}"

usage() {
    cat <<EOF
Usage: $0 [ping|curl|tls|loadgen|all] [OPTIONS]

Options:
  --ip <ADDR>           Baochip IPv4 address (default: $BAO_IP)
  --host <NAME>         SNI / Host header (default: same as --ip)
  --port <PORT>         HTTPS port (default: $BAO_PORT)
  --cacert <PEM>        Verify TLS cert against this Root CA PEM (instead of -k)
  --duration <DUR>      Duration per hn-loadgen profile (default: $DURATION)
  --results <DIR>       Directory for JSON loadgen reports (default: $RESULTS_DIR)
  -h, --help            Show this help
EOF
}

STAGE="${1:-all}"
if [ $# -gt 0 ]; then
    case "$STAGE" in
        -h|--help) usage; exit 0 ;;
        ping|curl|tls|loadgen|all) shift ;;
        *) STAGE="all" ;;
    esac
fi

while [ $# -gt 0 ]; do
    case "$1" in
        --ip) BAO_IP="$2"; shift 2 ;;
        --host) BAO_HOST="$2"; shift 2 ;;
        --port) BAO_PORT="$2"; shift 2 ;;
        --cacert) CACERT="$2"; shift 2 ;;
        --duration) DURATION="$2"; shift 2 ;;
        --results) RESULTS_DIR="$2"; shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) echo "[ERROR] Unknown option: $1" >&2; usage >&2; exit 2 ;;
    esac
done

TARGET_URL="https://${BAO_IP}:${BAO_PORT}"

run_ping() {
    echo "=== [1/4] ICMP Reachability: ping $BAO_IP ==="
    ping -c 4 -W 2 "$BAO_IP"
}

run_curl() {
    echo "=== [2/4] HTTPS + Compression + /stats: $TARGET_URL ==="
    CURL_TLS_ARGS="-k"
    if [ -n "$CACERT" ]; then
        CURL_TLS_ARGS="--cacert $CACERT"
    fi
    # shellcheck disable=SC2086
    curl -sS -D - -o /dev/null $CURL_TLS_ARGS --compressed \
        --resolve "${BAO_HOST}:${BAO_PORT}:${BAO_IP}" \
        "https://${BAO_HOST}:${BAO_PORT}/"
    echo "--- /stats ---"
    # shellcheck disable=SC2086
    curl -sS $CURL_TLS_ARGS \
        --resolve "${BAO_HOST}:${BAO_PORT}:${BAO_IP}" \
        "https://${BAO_HOST}:${BAO_PORT}/stats" || true
    echo ""
}

run_tls() {
    echo "=== [3/4] OpenSSL TLS 1.3 + X25519MLKEM768 / X25519 Probe ==="
    if ! command -v openssl >/dev/null 2>&1; then
        echo "[WARN] openssl not installed; skipping OpenSSL probe" >&2
        return 0
    fi
    echo "  OpenSSL: $(openssl version)"
    SNI_ARGS=""
    if [ "$BAO_HOST" != "$BAO_IP" ]; then
        SNI_ARGS="-servername $BAO_HOST"
    fi
    CA_ARGS=""
    if [ -n "$CACERT" ]; then
        CA_ARGS="-CAfile $CACERT -verify_return_error"
    fi

    # Try hybrid PQ group preference first (OpenSSL 3.5+); fall back cleanly to X25519 on older OpenSSL
    # shellcheck disable=SC2086
    if ! printf 'HEAD / HTTP/1.1\r\nHost: %s\r\nConnection: close\r\n\r\n' "$BAO_HOST" \
        | openssl s_client -tls1_3 -groups '*X25519MLKEM768:*X25519' \
            -connect "${BAO_IP}:${BAO_PORT}" $SNI_ARGS $CA_ARGS -brief 2>&1; then
        echo "[INFO] Retrying with classical X25519 (host OpenSSL may be < 3.5)"
        # shellcheck disable=SC2086
        printf 'HEAD / HTTP/1.1\r\nHost: %s\r\nConnection: close\r\n\r\n' "$BAO_HOST" \
            | openssl s_client -tls1_3 -groups X25519 \
                -connect "${BAO_IP}:${BAO_PORT}" $SNI_ARGS $CA_ARGS -brief 2>&1
    fi
}

run_loadgen() {
    echo "=== [4/4] Static hn-loadgen Torture Suite (target=$TARGET_URL, duration=$DURATION) ==="
    if [ ! -x "$LOADGEN_BIN" ]; then
        echo "[ERROR] Missing executable: $LOADGEN_BIN" >&2
        exit 1
    fi
    mkdir -p "$RESULTS_DIR"
    TS="$(date -u +%Y%m%dT%H%M%SZ)"
    EXTRA_HOST_ARGS=""
    if [ "$BAO_HOST" != "$BAO_IP" ]; then
        EXTRA_HOST_ARGS="-host $BAO_HOST -sni $BAO_HOST"
    fi

    echo "--- [4a] Mode: burst (full TLS 1.3 handshakes, rate=$BURST_RATE) ---"
    # shellcheck disable=SC2086
    "$LOADGEN_BIN" -mode burst -target "$TARGET_URL" $EXTRA_HOST_ARGS \
        -duration "$DURATION" -concurrency "$CONCURRENCY" -rate "$BURST_RATE" \
        -stats-poll -json-out "${RESULTS_DIR}/${TS}_burst.json"

    echo "--- [4b] Mode: mixed (keep-alive + PSK resumption + new, rate=$MIXED_RATE) ---"
    # shellcheck disable=SC2086
    "$LOADGEN_BIN" -mode mixed -target "$TARGET_URL" $EXTRA_HOST_ARGS \
        -duration "$DURATION" -concurrency "$CONCURRENCY" -rate "$MIXED_RATE" \
        -stats-poll -json-out "${RESULTS_DIR}/${TS}_mixed.json"

    echo "--- [4c] Mode: pq-ch (1850B 3-segment X25519MLKEM768 ClientHello, 0 HRR) ---"
    # shellcheck disable=SC2086
    "$LOADGEN_BIN" -mode pq-ch -target "$TARGET_URL" $EXTRA_HOST_ARGS \
        -pq-count 50 -concurrency 8 -pq-size 1850 -pq-segments 3 -pq-no-hrr \
        -stats-poll -json-out "${RESULTS_DIR}/${TS}_pqch.json"

    echo "--- [4d] Mode: slowloris ($SLOW_CONNS slow sockets + live visitor probes) ---"
    # shellcheck disable=SC2086
    "$LOADGEN_BIN" -mode slowloris -target "$TARGET_URL" $EXTRA_HOST_ARGS \
        -duration "$DURATION" -slow-conns "$SLOW_CONNS" -probe-rate 20 \
        -stats-poll -json-out "${RESULTS_DIR}/${TS}_slowloris.json"

    echo "[OK] All 4 hn-loadgen profiles PASSED. JSON reports saved in: $RESULTS_DIR"
}

case "$STAGE" in
    ping)    run_ping ;;
    curl)    run_curl ;;
    tls)     run_tls ;;
    loadgen) run_loadgen ;;
    all)
        run_ping
        run_curl
        run_tls
        run_loadgen
        ;;
esac
