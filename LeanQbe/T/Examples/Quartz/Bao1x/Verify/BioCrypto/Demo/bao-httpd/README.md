# Hosting & Customizing a Baochip-1x Website (`bao-httpd`)

This repository contains the bare-metal `#![no_std]` Rust HTTPS/TLS 1.3 webserver and post-quantum SSH-2 / SFTP v3 firmware for the **Baochip-1x (Dabao)** RISC-V SoC (**Bao1x tech demo — not for production use**). Static assets, live hardware telemetry, full compile-time build configuration, and the `/src/` source tree are compiled directly into on-chip RRAM, alongside a persistent `148 KiB` Copy-on-Write in-RRAM filesystem (`/`) and ephemeral `48 KiB` SRAM `/tmp/` editable live over SFTP v3 and served directly over USB-HS CDC-NCM with end-to-end TLS 1.3 (including hybrid post-quantum `X25519MLKEM768`) terminated directly on the chip.

---

## 1. Architecture & Endpoints

- **Hardware crypto & networking on-chip:**
  - **TCP/IP:** Zero-copy `bao-tcp-fast` over USB-HS 480 Mbps CDC-NCM (`NTB16`, direct-to-IFRAM1 zero-copy TX, `10.77.0.2/30` on `bao0`)
  - **TLS 1.3:** `tls-slim` (`144 B`/conn, `TLS_AES_128_GCM_SHA256`, `X25519` + hybrid post-quantum `X25519MLKEM768` `0x11EC`)
  - **Asymmetric crypto:** Hardware SCE PKE `X25519` (ephemeral keypair pool) + 3-core BIO (`Cores 0..2`) time-shared between precomputed hedged ECDSA P-256 nonces (`~25 µs` online sign) and autonomous 3-core `2K+1P` ML-KEM-768 encapsulation
  - **Symmetric crypto:** VexRiscv `Zkne` AES-128-CTR + persistent BIO Core 3 700 MHz DMA Shoup GHASH + SCE TRNG
  - **Certificates:** Outbound Let's Encrypt ACME v2 (`TLS-ALPN-01` on port 443) with leaf cert + key persisted in on-chip RRAM (`0x603B_0000..0x603B_4000`)
  - **Post-quantum SSH-2 & SFTP v3 (Port 22):** `ssh-slim` + `bao-sftp` over `bao-tcp-fast` with hybrid PQ `mlkem768x25519-sha256` + `curve25519-sha256` KEX, persistent `ecdsa-sha2-nistp256` host key, compile-time `authorized_keys` supporting both `ssh-ed25519` and OpenSSH 10.6 hybrid PQ `ssh-mldsa44-ed25519`, live dynamic-domain `SSH_MSG_USERAUTH_BANNER`, read-only `exec` commands (`status`, `stats`, `log`, `df`, `help`), and SFTP v3 subsystem over the `148 KiB` power-loss-safe CoW in-RRAM filesystem (`/`, `0x603B_4000..0x603D_9000`) and ephemeral `48 KiB` SRAM `/tmp/`
- **Served HTTPS endpoints:**
  - `/` — serves RRAM `/index.html` if present via SFTP, falling back to the built-in live 1 Hz minimal semantic HTML homepage (`<= 1,410 B`, fits in a single TCP MSS)
  - `/<path>` and `/tmp/<path>` — arbitrary files uploaded via SFTP to persistent RRAM `/` (`148 KiB`) or ephemeral SRAM `/tmp/` (`48 KiB`) served directly over HTTPS
  - `/status`, `/status.json`, `/status.txt` — built-in detailed live hardware telemetry + full compile-time build configuration (HTML / JSON / curl-friendly plain text; never shadowed by VFS files)
  - `/stats` — built-in 10 ms cached compact JSON server counters & boot diagnostics
  - `/src/` and `/src.tar.gz` — built-in self-hosted read-only source browser & reproducible offline-build tarball (when built with `--features embed-source`)
  - `/.well-known/acme-challenge/*` — built-in ACME validation route
  - `/robots.txt`, `/favicon.svg` — pre-compressed XIP static assets (fallback when not overridden in VFS)

---

## 2. Linux Host Setup (USB-HS CDC-NCM, NAT, Port 443 Forwarding)

The Baochip-1x connects to any Linux host (tested on Alpine Linux 3.25+ and Debian/Ubuntu) over a single USB-C cable (`VID:PID 1d50:6196`). The host does **not** terminate TLS—it acts purely as a transparent L3 IPv4 router forwarding TCP/443 straight to the chip (`10.77.0.2`) and NATing the chip's outbound ACME/SNTP/DNS traffic.

### Network Addressing
- **Linux host (`bao0`):** `10.77.0.1/30` (gateway for the chip)
- **Baochip-1x firmware:** `10.77.0.2/30` (defined in `bins/bao1x-httpd/src/lib.rs`)
- **Inbound HTTPS:** Host public IP TCP `443` → DNAT to `10.77.0.2:443` (also required for Let's Encrypt `TLS-ALPN-01` validation)
- **Inbound SSH / SFTP (optional):** Connect locally via `10.77.0.2:22` or DNAT TCP `22` → `10.77.0.2:22`
- **Outbound ACME / SNTP / DNS:** `10.77.0.2` → MASQUERADE out the host's WAN interface (for `acme-v02.api.letsencrypt.org:443`, UDP/53 DNS, and UDP/123 SNTP)

### Step 1: Persistent `udev` Rules (Non-Root Flashing + Low-Latency CDC-NCM Tuning)

Create `/etc/udev/rules.d/99-bao.rules` (replace `bao` with the non-root user that manages flashing/reboots):

```udev
# Allow non-root USB EP0 control transfers (for tools/bao_usb_reboot_boot1.py),
# disable USB autosuspend, and stop ModemManager from probing bao1x CDC-ACM ttys
SUBSYSTEM=="usb", ATTR{idVendor}=="1d50", ATTR{idProduct}=="6196", OWNER="bao", MODE="0600", \
  ATTR{power/control}="on", ENV{ID_MM_DEVICE_IGNORE}="1"

# Stable boot1 recovery symlinks (IF 00 = boot1 CDC REPL, raw UF2 MSC block device)
# and composite bao1x-httpd read-only USB serial log symlink (IF 02 = /dev/bao-log)
SUBSYSTEM=="tty", ATTRS{idVendor}=="1d50", ATTRS{idProduct}=="6196", ENV{ID_USB_INTERFACE_NUM}=="00", \
  OWNER="bao", MODE="0600", ENV{ID_MM_DEVICE_IGNORE}="1", SYMLINK+="bao-cdc"
SUBSYSTEM=="tty", ATTRS{idVendor}=="1d50", ATTRS{idProduct}=="6196", ENV{ID_USB_INTERFACE_NUM}=="02", \
  OWNER="bao", MODE="0600", ENV{ID_MM_DEVICE_IGNORE}="1", SYMLINK+="bao-log"
SUBSYSTEM=="block", ATTRS{idVendor}=="1d50", ATTRS{idProduct}=="6196", ENV{DEVTYPE}=="partition", \
  OWNER="bao", MODE="0600", SYMLINK+="bao-uf2"

# Rename CDC-NCM interface to bao0, configure 10.77.0.1/30, tune NCM coalescing, and attach fq_codel
SUBSYSTEM=="net", ACTION=="add", ATTRS{idVendor}=="1d50", ATTRS{idProduct}=="6196", NAME="bao0", \
  ATTR{cdc_ncm/min_tx_pkt}="0", ATTR{cdc_ncm/tx_timer_usecs}="25", \
  RUN+="/sbin/ip addr replace 10.77.0.1/30 dev bao0", \
  RUN+="/sbin/ip link set bao0 up", \
  RUN+="/sbin/tc qdisc replace dev bao0 root fq_codel"
```

Reload `udev` rules:

```bash
sudo udevadm control --reload-rules
sudo udevadm trigger
```

**Note for Debian / Raspberry Pi OS (`systemd-udevd` + NetworkManager):**
- `80-net-setup-link.rules` runs before `99-bao.rules` and can override `NAME="bao0"`, while NetworkManager may strip the static `10.77.0.1/30` IP. Add both of these if `bao0` appears as `enx...` or loses its IP:
  - `/etc/systemd/network/10-bao0.link`:
    ```ini
    [Match]
    Property=ID_VENDOR_ID=1d50 ID_MODEL_ID=6196

    [Link]
    Name=bao0
    ```
  - `/etc/NetworkManager/conf.d/99-bao-unmanaged.conf`:
    ```ini
    [keyfile]
    unmanaged-devices=interface-name:bao0
    ```
  Then reload NetworkManager (`sudo systemctl reload NetworkManager`) and replug USB.

**Reading live/boot/crash logs over USB (no UART wiring required):**
- `bao1x-httpd` exposes a read-only composite `CDC-ACM` log interface (`/dev/bao-log`, Xous-compatible USB serial) backed by the on-chip `BOOT_LOG` ring:
  ```bash
  python3 tools/bao_usb_log.py           # stream live + boot logs over USB
  python3 tools/bao_usb_log.py --dump 2  # dump buffered log for 2 seconds and exit
  ```

**Why those `cdc_ncm` + `fq_codel` settings matter:**
- Linux's default `cdc_ncm` `tx_timer_usecs` (`400 µs`) and `min_tx_pkt` batching add artificial RTT jitter to small TLS handshake packets. Setting `min_tx_pkt=0` and `tx_timer_usecs=25` keeps single-request keep-alive latency under `0.7 ms` while still coalescing bulk transfers into 8–16 KiB NTBs.
- `fq_codel` prevents head-of-line bufferbloat on `bao0` under high concurrency (`c=32..160`).

### Step 2: Enable IPv4 Forwarding

```bash
echo 'net.ipv4.ip_forward = 1' | sudo tee /etc/sysctl.d/99-bao-forward.conf
sudo sysctl -p /etc/sysctl.d/99-bao-forward.conf
```

### Step 3: Firewall & NAT (`nftables` Example)

Replace `eth0` with your host's WAN interface name:

```nft
table inet bao_nat {
    chain prerouting {
        type nat hook prerouting priority dstnat; policy accept;
        # Forward public HTTPS (including Let's Encrypt TLS-ALPN-01) straight to Baochip-1x
        iifname "eth0" tcp dport 443 dnat ip to 10.77.0.2:443
        # Optional: forward public SSH/SFTP (Port 22) straight to Baochip-1x
        # iifname "eth0" tcp dport 22 dnat ip to 10.77.0.2:22
    }

    chain postrouting {
        type nat hook postrouting priority srcnat; policy accept;
        # Allow Baochip-1x outbound ACME (443), DNS (53), and SNTP (123)
        ip saddr 10.77.0.2 oifname "eth0" masquerade
    }
}
```

Ensure your host's `forward` filter chain allows:
- `iifname "eth0" oifname "bao0" ip daddr 10.77.0.2 tcp dport 443 accept`
- `iifname "bao0" oifname "eth0" ip saddr 10.77.0.2 accept`
- `ct state established,related accept`

### Step 4: DNS & Let's Encrypt ACME v2

1. Point an `A` record for your domain (e.g. `bao.example.com`) to your Linux host's public IPv4 address.
2. Verify port `443` reaches `10.77.0.2:443` from the public internet.
3. On first boot with `--features acme-prod`, the chip automatically syncs its clock via SNTP (requiring 2-peer quorum), registers an ACME account key, completes `TLS-ALPN-01` on port `443`, persists the Let's Encrypt leaf certificate + chain in on-chip RRAM, and serves trusted HTTPS with zero manual cert steps.

### Step 5: Verify the Live Link

```bash
ip -br addr show bao0
curl -sS --resolve your.domain.example:443:10.77.0.2 https://your.domain.example/status.txt
```

---

## 3. Customizing Website Content & Domain Settings

### Changing Your Domain, SSH Keys & ACME Mode
1. Set your unified public DNS hostname (`SITE_DOMAIN` in `bins/bao1x-httpd/src/lib.rs`) at build time via `BAO_DOMAIN` (defaults to `bao.andres.systems` under `acme-prod`/`acme-staging`, or `bao.local` otherwise):
   ```bash
   BAO_DOMAIN=bao.example.com cargo build ...
   ```
   (Update `DEVICE_IP` / `GATEWAY_IP` in `bins/bao1x-httpd/src/{lib,main}.rs` only if you change the `10.77.0.0/30` subnet.)
2. Provision compile-time SSH `authorized_keys` (strictly excluded from `/src/` and `/src.tar.gz`; supports both `ssh-ed25519` and OpenSSH 10.6 hybrid PQ `ssh-mldsa44-ed25519` keys): copy `bins/bao1x-httpd/ssh_authorized_keys.pub.example` to `bins/bao1x-httpd/ssh_authorized_keys.pub` (or pass `BAO_SSH_AUTHORIZED_KEYS_FILE=/path/to/keys.pub`). When omitted, SSH fails closed with `0` authorized keys while still serving the live dynamic-domain `SSH_MSG_USERAUTH_BANNER`.
3. Choose the certificate feature when building:
   - `--features acme-prod` — Let's Encrypt Production (`TLS-ALPN-01` on port 443), persisted in RRAM.
   - `--features acme-staging` — Let's Encrypt Staging (for testing without production rate limits).
   - Neither flag — local self-signed P-256 certificate (no outbound ACME).

### Live SSH Commands & SFTP Content Hosting (`/`, `/tmp/`)
- **SSH `exec` commands (Port 22):** `ssh bao@10.77.0.2 <cmd>` supports `status`, `stats`, `log` (alias `dmesg`), `df`, and `help` (interactive `shell` / `pty-req` are disabled). Unauthenticated connections still receive the live dynamic-domain `SSH_MSG_USERAUTH_BANNER`.
- **SFTP v3 subsystem (`sftp bao@10.77.0.2`):**
  - `/` (`148 KiB` power-loss-safe CoW in-RRAM filesystem at `0x603B_4000..0x603D_9000`) — persists across reboots and power loss. Uploading `/index.html` immediately serves it at HTTPS `/` (removing `/index.html` seamlessly restores the built-in live status homepage).
  - `/tmp/` (`48 KiB` ephemeral SRAM filesystem) — volatile scratch/hosting cleared on reboot.
  - Built-in routes (`/status`, `/status.json`, `/status.txt`, `/stats`, `/src/`, `/src.tar.gz`, and ACME `/.well-known/acme-challenge/*`) always remain built-in and cannot be shadowed by SFTP uploads.

### Changing Static Website Content (`crates/http-core/site/`)
- `crates/http-core/site/favicon.svg` — `/favicon.svg`
- `crates/http-core/site/robots.txt` — `/robots.txt`

At compile time, `crates/http-core/build.rs` pre-compresses included files with Brotli (level 11), Gzip (level 9), and identity encodings, computes strong `ETag`s, and embeds complete HTTP/1.1 responses in XIP RRAM. Any file added to `crates/http-core/site/` is served at `/<filename>`. Note that `bins/bao1x-httpd/Cargo.toml` disables `http-core`'s default features (`embed-index` and `builtin-dynamic` are off in production builds to save RRAM).

### Customizing the `/` Homepage & Dynamic Endpoints
- **Default dynamic homepage (`/`):** Edit `render_home_html_pq` in `crates/status-page/src/html.rs` (keep the complete HTTP/1.1 response `<= 1,410 B` to stay within a single TCP MSS).
- **Optional static `index.html` at `/`:** Enable `http-core/embed-index`, add `crates/http-core/site/index.html` (`< 8 KiB` Brotli-compressed), and route `req.path == "/"` to `self.fallback.handle(...)` in `bins/bao1x-httpd/src/demo_app.rs` before `self.cache.serve_cached(...)`.
- **Status pages (`/status`, `/status.json`, `/status.txt`, `/stats`):** Implemented in `crates/status-page/src/{html,json,text,cache,http,buf}.rs`; compile-time build configuration is collected in `bins/bao1x-httpd/build.rs`.
- **Self-hosted source browser (`/src/`, `/src.tar.gz`):** Implemented in `crates/src-browser/{build.rs,src/lib.rs}` (gated by `--features embed-source`).

---

## 4. Building, Rebooting into `boot1`, and Flashing Firmware

### Prerequisites
- Rust toolchain with the bare-metal RISC-V target: `rustup target add riscv32imac-unknown-none-elf`
- Python 3.8+ (standard library only; zero external packages)

### Step 1: Build the RISC-V Release ELF

From `bins/bao1x-httpd` (append `--offline` when rebuilding offline from `/src.tar.gz` with a vendored cargo cache):

```bash
cd bins/bao1x-httpd
RUSTFLAGS="-C target-feature=+zkne" \
  cargo build --release --target riscv32imac-unknown-none-elf --features "acme-prod,embed-source"
```

Default features enabled in `bins/bao1x-httpd/Cargo.toml`: `transport-ncm`, `pke-x25519`, `bio-3plus1-ghash`, `fast-tcp`, `pq-mlkem768`, `ssh`. Omit `embed-source` if you do not want `/src/` and `/src.tar.gz` in RRAM, or swap `acme-prod` for `acme-staging` while testing. **Important:** pass `+zkne` only (not `+zkn`, since Baochip-1x VexRiscv does not implement `zbkb`/`zknh`).

### Step 2: Pack, Audit, and Sign the UF2 Image

```bash
python3 ../../crates/bao1x-boot-rt/tools/mkuf2.py \
  target/riscv32imac-unknown-none-elf/release/bao1x-httpd \
  -o bao1x-httpd.uf2 \
  --allow-literal-warnings
python3 ../../crates/bao1x-boot-rt/tools/mkuf2.py --verify bao1x-httpd.uf2
```

`mkuf2.py` enforces static anti-brick checks (WDT feed, zero `WFI`, zero `RRC_CR` reads, zero `BLEP-002` writes, RRAM address bounds `0x6006_0000..0x603B_0000`) and signs the UF2 image with the Baochip dev Ed25519ph key.

### Step 3: Enter `boot1` Recovery Mode (No Physical Access Needed)

When `bao-httpd` is already running over USB-HS on the host, trigger a local-USB-only EP0 vendor control reboot (`bmRequestType=0x40, bRequest=0xB1, wValue=0xBA01, wIndex=0xB007`) directly from the host—physically unreachable from IP/UDP/TCP/WAN and requiring no `sudo` when `/dev/bus/usb/*` is owned by your user via the `udev` rule above:

```bash
python3 ../../tools/bao_usb_reboot_boot1.py
```

The firmware cleanly scrubs crypto state, tears down USB, and reboots into `boot1`, exposing `/dev/bao-cdc` and `/dev/bao-uf2`. (If the board is cold/blank, connect USB while holding the board's boot button or keep `bootwait = Enable` in `boot1`.)

### Step 4: Verify & Flash with `bao_flash.py`

```bash
python3 ../../tools/bao_flash.py verify bao1x-httpd.uf2
python3 ../../tools/bao_flash.py flash bao1x-httpd.uf2 --method cdc --boot
```

- `bao_flash.py` verifies the UF2 Ed25519ph signature, RISC-V entry trampoline (`0x1000_006F` at `+0x300`, `_start` at `+0x400`), and RRAM bounds locally, checks live `bootwait == Enable` and `altboot == PrimaryPartition` on `/dev/bao-cdc`, flashes the image over `/dev/bao-cdc` (`--method cdc`, ~15 seconds for a ~2.5 MiB image), runs a post-flash `audit` verifying `boot0`/`boot1` integrity and next-stage signature validity, and only then sends `boot`.
- Always keep a known-good previous `.uf2` on the host so you can roll back immediately via `bao_usb_reboot_boot1.py` + `bao_flash.py flash <prev.uf2> --method cdc --boot`.
