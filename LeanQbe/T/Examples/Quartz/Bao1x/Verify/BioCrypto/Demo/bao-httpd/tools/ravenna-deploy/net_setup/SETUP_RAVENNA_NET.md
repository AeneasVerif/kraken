# Edge Host Networking, Production `nftables` Routing & Verification Runbook (Alpine Linux `x86_64` musl)

> **Core Security Invariant:** Whether using native USB `CDC-NCM` (`bao0`) or `bao-usbfs-bridge` (`bao-tap0`), the edge host acts **strictly as a dumb L3 IP packet forwarder / NAT router**. **100% of TCP (`smoltcp`), TLS 1.3 (`X25519` / `X25519MLKEM768`), ACME v2 validation (`HTTP-01` / `TLS-ALPN-01`), and long-term P-256 private keys stay exclusively inside Baochip-1x silicon (`10.77.0.2`).** Never install a reverse proxy (`nginx`/`caddy`/`haproxy`) or `nftables synproxy` in front of ports `80`/`443`.

---

## Package Contents (`tools/ravenna-deploy/net_setup/`)

| Artifact | Purpose | Details |
| :--- | :--- | :--- |
| ``bin/hn-loadgen`` | Zero-dep HN load & chaos generator (`burst`, `mixed`, `pq-ch`, `slowloris`, `stats-poll`) | **100% static** Linux `x86_64` (`CGO_ENABLED=0`), `6.64 MiB` (`6,963,360 B`), zero `PT_INTERP` / `DT_NEEDED` (runs natively on Alpine musl) |
| ``bin/bao-mock-ca`` | Local RFC 8555 / RFC 8737 ACME v2 test CA (`HTTP-01` & `TLS-ALPN-01`) for `10.77.0.1` ↔ `10.77.0.2` | **100% static** Linux `x86_64` (`CGO_ENABLED=0`), `7.25 MiB` (`7,598,240 B`), zero `PT_INTERP` / `DT_NEEDED` |
| [`nftables-bao-edge.nft`](nftables-bao-edge.nft) | Minimal production `table ip bao_edge` DNAT (`80/443 → 10.77.0.2`) + outbound NAT (`10.77.0.0/30`) | Scoped strictly to `table ip bao_edge` — **never** runs `flush ruleset` or touches host SSH |
| [`setup_iface.sh`](setup_iface.sh) | Alpine POSIX `sh` helper for `bao0` (`CDC-NCM`), `bao-tap0` (`bao-usbfs-bridge`), or read-only `status` | Sets `10.77.0.1/30`, `ip_forward=1`, `rp_filter=2`, disables noisy IPv6 RA on Bao link |
| [`apply_nft.sh`](apply_nft.sh) | Safe `nft` validator (`--dry-run`), atomic applier (`--apply`), inspector (`--status`), and remover (`--remove`) | Auto-detects `WAN_IF`; parameterizes `--bao-if bao0` or `--bao-if bao-tap0` |
| [`verify_e2e.sh`](verify_e2e.sh) | End-to-end verification ladder (`ping` → `curl` → `openssl` → `hn-loadgen` 4-mode suite) | Saves structured JSON reports under `./results/` |
| [`99-baochip-net.rules`](99-baochip-net.rules) | Alpine `eudev` rule naming native Baochip `CDC-ECM`/`CDC-NCM` deterministically as `bao0` | Matches `1209:01b0` / `1209:01b1` |

### Deploying This Package to the Edge Host

```sh
export BAO_SSH_HOST="${BAO_SSH_HOST:-bao@bao.example.com}"
export BAO_SSH_PORT="${BAO_SSH_PORT:-22}"
scp -P "$BAO_SSH_PORT" -r tools/ravenna-deploy/net_setup "${BAO_SSH_HOST}:~/ravenna-deploy/net_setup"
ssh -p "$BAO_SSH_PORT" "$BAO_SSH_HOST" 'cd ~/ravenna-deploy/net_setup && ./setup_iface.sh status'
```

---

## Step 1: Configure the Baochip Host Interface (`10.77.0.1/30` ↔ `10.77.0.2/30`)

Baochip-1x uses the point-to-point `/30` transit subnet `10.77.0.0/30`:
- **Edge host (gateway):** `10.77.0.1/30`
- **Baochip-1x (`smoltcp`):** `10.77.0.2/30` (default route `10.77.0.1`, DNS `1.1.1.1` / `9.9.9.9`)

Choose **Option A** (native USB `CDC-NCM` — zero userspace bridge) **OR** **Option B** (`bao-usbfs-bridge` ↔ `bao-tap0`):

### Option A: Native USB `CDC-NCM` (`bao0`, Recommended for Production)

1. *(One-time, as root)* Install deterministic `bao0` naming rule (`eudev`) and ensure `cdc_ncm` module is available:
   ```sh
   doas cp ~/ravenna-deploy/net_setup/99-baochip-net.rules /etc/udev/rules.d/99-baochip-net.rules
   doas udevadm control --reload-rules
   doas udevadm trigger --subsystem-match=net
   doas modprobe cdc_ncm
   ```
2. Configure `bao0` (`10.77.0.1/30`) + enable IPv4 forwarding:
   ```sh
   doas ~/ravenna-deploy/net_setup/setup_iface.sh ncm --iface bao0 --cidr 10.77.0.1/30
   ```
   *(Or manually copy-paste:)*
   ```sh
   doas ip link set dev bao0 mtu 1500
   doas ip addr replace 10.77.0.1/30 dev bao0
   doas ip link set dev bao0 up
   doas sysctl -w net.ipv4.ip_forward=1
   doas sysctl -w net.ipv4.conf.bao0.rp_filter=2
   doas sysctl -w net.ipv6.conf.bao0.disable_ipv6=1
   ```
   *(Optional Alpine persistence in `/etc/network/interfaces` so hot-plugging Baochip auto-configures `bao0`:)*
   ```ini
   allow-hotplug bao0
   iface bao0 inet static
       address 10.77.0.1/30
       mtu 1500
   ```

### Option B: Userspace `bao-usbfs-bridge` ↔ `bao-tap0` (Multi-URB Direct `usbfs`)

1. *(One-time per boot, as root)* Create persistent `bao-tap0` owned by unprivileged user `bao` and assign `10.77.0.1/30`:
   ```sh
   doas ~/ravenna-deploy/net_setup/setup_iface.sh tap --iface bao-tap0 --cidr 10.77.0.1/30 --owner bao
   ```
   *(Or manually copy-paste:)*
   ```sh
   doas modprobe tun
   doas ip tuntap add dev bao-tap0 mode tap user bao
   doas ip addr replace 10.77.0.1/30 dev bao-tap0
   doas ip link set dev bao-tap0 up
   doas sysctl -w net.ipv4.ip_forward=1
   doas sysctl -w net.ipv4.conf.bao-tap0.rp_filter=2
   doas sysctl -w net.ipv6.conf.bao-tap0.disable_ipv6=1
   ```
2. *(As unprivileged user `bao`)* Launch `bao-usbfs-bridge` (12× 8 KiB async IN/OUT URBs, zero `ttyACM` overhead):
   ```sh
   # Direct usbfs multi-URB bridge (recommended when running raw bulk / framed firmware):
   bao-usbfs-bridge bridge --vid 1d50 --pid 6196 --tap bao-tap0 --urbs 12 --urb-size 8192 --stats-secs 5

   # OR legacy CDC-ACM framed bridge (from tools/ravenna-deploy/):
   ~/ravenna-deploy/bridge_tap.sh --tap bao-tap0 --wait 10 --crc
   ```

---

## Step 2: Production `nftables` DNAT (`80/443 → 10.77.0.2`) & Outbound NAT

This ruleset:
- **Forwards** public WAN TCP `80` (ACME `HTTP-01` + HTTPS redirect) and `443` (TLS 1.3 + `TLS-ALPN-01`) directly to `10.77.0.2` via `dnat to 10.77.0.2` (preserving real client source IPs!).
- **Masquerades** outbound packets from `10.77.0.0/30` out `$WAN_IF` so Baochip-1x can reach:
  - Let's Encrypt ACME v2 (`TCP 443`)
  - Recursive DNS (`UDP/TCP 53`)
  - SNTP `pool.ntp.org` (`UDP 123`)
- **NEVER runs `flush ruleset` and NEVER touches host `input` chains or host SSH.**

### Dry-Run & Apply (Using `apply_nft.sh`)

```sh
# 1. Inspect generated ruleset + kernel syntax check (replace bao0 with bao-tap0 for Option B):
doas ~/ravenna-deploy/net_setup/apply_nft.sh --bao-if bao0 --dry-run

# 2. Atomically apply table ip bao_edge:
doas ~/ravenna-deploy/net_setup/apply_nft.sh --bao-if bao0 --apply

# 3. Inspect live packet/byte counters:
doas ~/ravenna-deploy/net_setup/apply_nft.sh --status

# (Rollback: remove ONLY table ip bao_edge without touching any other rules)
# doas ~/ravenna-deploy/net_setup/apply_nft.sh --remove
```

### Raw Copy-Pasteable `nftables` Commands (If Editing Manually)

```sh
# Check WAN interface name (typically eth0)
ip -4 route get 1.1.1.1

# Edit WAN_IF / BAO_IF at top of nftables-bao-edge.nft if needed, then validate & load:
doas nft -c -f ~/ravenna-deploy/net_setup/nftables-bao-edge.nft
doas nft -f ~/ravenna-deploy/net_setup/nftables-bao-edge.nft
doas nft list table ip bao_edge
```

### Persist Across Reboots on Alpine Linux (OpenRC)

```sh
# 1. Persist IPv4 forwarding
printf 'net.ipv4.ip_forward = 1\n' | doas tee /etc/sysctl.d/99-bao-forward.conf
doas rc-update add sysctl boot

# 2. Save bao_edge into /etc/nftables.d/ (included by Alpine's /etc/nftables.nft)
doas apk add --no-cache nftables
doas ~/ravenna-deploy/net_setup/apply_nft.sh --bao-if bao0 --write /etc/nftables.d/bao-edge.nft
# Verify /etc/nftables.nft contains: include "/etc/nftables.d/*.nft"
grep -q 'nftables.d' /etc/nftables.nft || echo 'include "/etc/nftables.d/*.nft"' | doas tee -a /etc/nftables.nft
doas rc-update add nftables default
doas rc-service nftables reload
```

> **Note for Local `bao-mock-ca` Testing:** If the edge host runs a strict host `input` firewall, temporarily allow Baochip `10.77.0.2` to reach `10.77.0.1:14000` (local `bao-mock-ca`) on `bao0`/`bao-tap0`:
> ```sh
> doas nft add rule inet filter input iifname "bao0" ip saddr 10.77.0.2 tcp dport 14000 accept
> ```

---

## Step 3: Exact End-to-End Verification Ladder

Run these steps **in order** directly on the edge host (zero internet jitter!) before pointing public DNS:

### 3.1 L3 Link Check (`ping`)

```sh
ping -c 4 -W 2 10.77.0.2
```
Expected: `0% packet loss`, RTT `< 1–3 ms` over USB-HS (`bao0` / `bao-tap0`).

### 3.2 HTTPS + Compression + Telemetry (`curl`)

```sh
curl -k -i --compressed https://10.77.0.2/
curl -k -sS https://10.77.0.2/stats
```
Expected: `HTTP/1.1 200 OK`, `Content-Encoding: br` (or `gzip`), valid HTML body, and JSON `/stats` with non-zero uptime and bounded `heap_peak_bytes`.

### 3.3 TLS 1.3 + Post-Quantum `X25519MLKEM768` / `X25519` Handshake (`openssl`)

```sh
printf 'HEAD / HTTP/1.1\r\nHost: 10.77.0.2\r\nConnection: close\r\n\r\n' \
  | openssl s_client -tls1_3 -groups '*X25519MLKEM768:*X25519' -connect 10.77.0.2:443 -brief
```
Expected:
- `Protocol version: TLSv1.3`
- `Ciphersuite: TLS_AES_128_GCM_SHA256` (hardware SCE AES-128-GCM)
- `Peer Temp Key: X25519MLKEM768` (or `X25519` when Classical fallback is negotiated with **0 HRR**!)
- *(Note: OpenSSL 3.5+ supports `X25519MLKEM768`; on older Alpine OpenSSL versions, use `bin/hn-loadgen -mode pq-ch` in Step 3.5 which speaks native RFC 10024 `0x11EC` directly!)*

### 3.4 Live On-Silicon Local ACME v2 Issuance (`bao-mock-ca`: `10.77.0.1` ↔ `10.77.0.2`)

Test **real on-silicon `HTTP-01` and `TLS-ALPN-01` issuance** on the private `10.77.0.0/30` link before ever touching public DNS or Let's Encrypt rate limits!

1. **Terminal 1 (on the edge host)** — start static `bao-mock-ca` listening on `10.77.0.1:14000`, calling back Baochip at `10.77.0.2` (port `80` for `HTTP-01`, port `443` for `TLS-ALPN-01`), and exporting the Test Root CA PEM:
   ```sh
   ~/ravenna-deploy/net_setup/bin/bao-mock-ca \
     -listen 10.77.0.1:14000 \
     -target-host 10.77.0.2 \
     -http01-port 80 \
     -alpn01-port 443 \
     -ca-out /tmp/bao-mock-root.pem \
     -verbose
   ```
   *(Pass `-tls` if your firmware requires an `https://` ACME directory URL; the Root CA is also downloadable from `http://10.77.0.1:14000/root.pem`.)*

2. **Point Baochip-1x's ACME client** at directory URL `http://10.77.0.1:14000/directory` for test domain e.g. `bao-test.local` (first with `ChallengeKind::Http01`, then with `ChallengeKind::TlsAlpn01`).
   - Watch Terminal 1 logs confirm:
     `created account` → `created order` → `http-01 PASS` (or `tls-alpn-01 PASS`) → `finalized order` → `serving PEM certificate chain`.

3. **Terminal 2 (on the edge host)** — verify Baochip's newly hot-reloaded TLS certificate chains cleanly to `/tmp/bao-mock-root.pem` (NO `-k` flag!):
   ```sh
   # Verify full X.509 chain & hostname match against Test Root CA:
   curl --cacert /tmp/bao-mock-root.pem \
     --resolve bao-test.local:443:10.77.0.2 \
     --compressed -i https://bao-test.local/

   openssl s_client -tls1_3 -connect 10.77.0.2:443 -servername bao-test.local \
     -CAfile /tmp/bao-mock-root.pem -verify_return_error </dev/null
   ```
   Expected: `Verify return code: 0 (ok)` with `Issuer: CN = Bao-Min Test Root CA` and `Subject: CN = bao-test.local`!

### 3.5 Local Zero-Jitter Hacker News Torture Suite (`bin/hn-loadgen`)

Run all 4 HN load/chaos profiles directly on the edge host against `https://10.77.0.2/` (or run all at once with `./verify_e2e.sh all`):

```sh
LOADGEN=~/ravenna-deploy/net_setup/bin/hn-loadgen
mkdir -p ~/hn-results

# 1) Full TLS 1.3 handshake burst (exercises 4-core BIO X25519 + P-256 signing)
"$LOADGEN" -mode burst -target https://10.77.0.2/ \
  -duration 20s -concurrency 32 -rate 250 \
  -stats-poll -json-out ~/hn-results/burst.json

# 2) Mixed HN traffic (keep-alive + TLS 1.3 PSK session resumption + cold handshakes)
"$LOADGEN" -mode mixed -target https://10.77.0.2/ \
  -duration 20s -concurrency 32 -rate 500 \
  -stats-poll -json-out ~/hn-results/mixed.json

# 3) Post-quantum 1850-byte 3-segment X25519MLKEM768 ClientHello (MUST have 0 HRR!)
"$LOADGEN" -mode pq-ch -target https://10.77.0.2/ \
  -pq-count 100 -concurrency 8 -pq-size 1850 -pq-segments 3 -pq-no-hrr \
  -stats-poll -json-out ~/hn-results/pqch.json

# 4) Slowloris / half-ClientHello DoS torture + concurrent live visitor probes
"$LOADGEN" -mode slowloris -target https://10.77.0.2/ \
  -duration 20s -slow-conns 64 -probe-rate 20 \
  -stats-poll -json-out ~/hn-results/slowloris.json
```

Or run the entire automated ladder (`ping` → `curl` → `openssl` → all 4 `hn-loadgen` modes):
```sh
~/ravenna-deploy/net_setup/verify_e2e.sh all --ip 10.77.0.2 --duration 15s
```

### 3.6 Public DNS → Let's Encrypt Staging → Production Promotion Checklist

Only proceed after Steps **3.1–3.5** are 100% green and `table ip bao_edge` is active:

1. **Verify DNS A record** points your public domain (e.g., `bao.example.com`) to the edge host's public IPv4.
2. **Verify outbound NAT from Baochip** (`nft list table ip bao_edge` counters increment):
   - Baochip SNTP (`UDP 123` → `pool.ntp.org`) syncs wall-clock UTC (or HTTP `Date` fallback from ACME directory).
   - Baochip DNS (`UDP 53`) resolves `acme-staging-v02.api.letsencrypt.org`.
3. **Verify inbound DNAT from an external host** (outside the edge host):
   ```sh
   curl -k -I http://bao.example.com/
   curl -k -I https://bao.example.com/
   ```
   Confirm `dnat to 10.77.0.2` counters increment in `doas nft list table ip bao_edge`.
4. **Issue from Let's Encrypt Staging FIRST** (high rate limits; never burns production quota!):
   - Directory URL: **`https://acme-staging-v02.api.letsencrypt.org/directory`**
   - Challenge: `HTTP-01` (port 80) or `TLS-ALPN-01` (port 443)
   - Verify issued cert chain shows `(STAGING) Artificial Apricot R3` / `(STAGING) Counterfeit Cashew R10` and survives a Baochip power-cycle (A/B RRAM `NvStore` persistence check!):
     ```sh
     openssl s_client -tls1_3 -connect bao.example.com:443 -servername bao.example.com </dev/null \
       | openssl x509 -noout -subject -issuer -dates
     ```
5. **Switch to Let's Encrypt Production**:
   - Directory URL: **`https://acme-v02.api.letsencrypt.org/directory`**
   - Clear staging account/cert slot (or rotate) and trigger issuance.
   - Verify globally trusted HTTPS from an external host (zero `-k`, zero custom `--cacert`):
     ```sh
     curl --compressed -i https://bao.example.com/
     openssl s_client -tls1_3 -groups '*X25519MLKEM768:*X25519' \
       -connect bao.example.com:443 -servername bao.example.com -verify_return_error </dev/null
     ```
   - Confirm `Verify return code: 0 (ok)`, `TLSv1.3`, and valid 90-day Let's Encrypt leaf + intermediate chain!

---

## Rebuilding the Static Alpine Go Binaries (Reproducible)

From the `bao-httpd` repository root on any Linux/macOS workstation with Go 1.24+:

```sh
# 1) Static hn-loadgen
(cd tools/hn-loadgen && \
  CGO_ENABLED=0 GOOS=linux GOARCH=amd64 go build -trimpath -ldflags="-s -w" \
    -o ../ravenna-deploy/net_setup/bin/hn-loadgen .)

# 2) Static bao-mock-ca
(cd tools/ravenna-deploy/net_setup/mock_ca && \
  CGO_ENABLED=0 GOOS=linux GOARCH=amd64 go build -trimpath -ldflags="-s -w" \
    -o ../bin/bao-mock-ca .)

# Verify 100% static (no libc / no PT_INTERP)
file tools/ravenna-deploy/net_setup/bin/hn-loadgen tools/ravenna-deploy/net_setup/bin/bao-mock-ca
```
