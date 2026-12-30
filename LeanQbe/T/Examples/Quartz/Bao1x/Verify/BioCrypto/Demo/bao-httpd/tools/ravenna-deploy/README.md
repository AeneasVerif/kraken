# `tools/ravenna-deploy` — Unprivileged Edge Host Deployment Kit (Alpine Linux `x86_64` musl)

Self-contained, zero-root deployment toolkit for operating a remote Baochip-1x (Dabao) attached to an edge host (e.g., **`bao@bao.example.com`**, Alpine Linux `x86_64` musl).

## Contents

| File | Purpose |
| :--- | :--- |
| ``bin/bao-usb-bridge`` | **100% static PIE `x86_64-unknown-linux-musl`** build of `bao-usb-bridge` (zero `PT_INTERP`, zero `DT_NEEDED`, 676 KiB). Bridges `/dev/bao-cdc` ↔ `bao-tap0` (`10.77.0.1/30`). |
| ``bao_flash.py`` | Zero-dependency Python 3 (stdlib only) unprivileged UF2 flasher & hard safety gate supporting BOTH raw `/dev/bao-uf2` MSC writes (no `mount`!) and `boot1` CDC serial `uf2` (auto-detecting 1-arg vs 2-arg CRC32). |
| ``test_bao_flash.py`` | Local unit + live POSIX PTY integration test suite verifying all safety interlocks and both flashing transports (15/15 passing). |
| [`preflight.sh`](preflight.sh) | POSIX `sh` / BusyBox `ash` read-only host + `boot1` reconnaissance script (`bootwait`, `altboot`, `audit`, `has-crc`, TAP/device checks). |
| ``bridge_tap.sh`` | POSIX `sh` wrapper launching `bin/bao-usb-bridge` on `/dev/bao-cdc` ↔ `bao-tap0` (`--crc`, optional `--wait` across USB SE0 re-enumeration). |

---

## Verified `boot1` Mechanics (Grounded in `xous-core` Source)

### 1. Method A — Rootless Raw `/dev/bao-uf2` Virtual FAT32 MSC Flashing (NO `mount` Needed!)
Verified directly in `xous-core/bao1x-boot/boot1/src/platform/bao1x/usb/{handlers.rs, glue.rs, mod.rs, fat32_base.rs}` and `boot1/src/uf2.rs`:
- **Sector-level UF2 interception (`handlers.rs:234-271`, `glue.rs:192-232`)**: On every SCSI `WRITE(10)` (`0x2A`) or `WRITE(12)` (`0xAA`), `boot1` chunks incoming data into 512-byte sectors and passes each sector to `Uf2Sector::extend_from_slice()` → `Uf2Block::from_bytes()`. **Any** 512-byte sector matching UF2 magic (`0x0A324655` / `0x9E5D5157` / `0x0AB16F30`), `payload_size <= 476`, family ID `0xA7D76373`, and `0x6006_0000 <= target_addr < 0x603D_A000` is immediately written to RRAM via `rram.write_slice()`, **completely independent of FAT32 directory entries or filesystem mounting**.
- **Virtual FAT32 preservation (`handlers.rs:404-407`, `fat32_base.rs:442-569`)**: `boot1` only mirrors writes into its in-SRAM `disk` slice when `write_offset + len < disk.len()` (`RAMDISK_ACTUAL_LEN` ≈ 1.6 MiB), and `SPARSE_FILE_DATA` ends at `0x0041_0660`. Writing at **`0x0050_0000`** (5 MiB, LBA `0x2800`) leaves the virtual FAT32 filesystem completely untouched.
- **Verified `boot1` 16-bit LBA truncation quirk (`handlers.rs:852-853`)**: `process_write_command()` (`WRITE(10)`) only decodes `cdb[4..=5]` (16-bit LBA, max `0xFFFF` = byte offset `0x01FF_FE00` = 32 MiB). `bao_flash.py` enforces `end_offset <= 0x01FF_FE00`, leaving 27 MiB of clean linear address space (3.7× the max possible RRAM UF2 image size).
- **DMA chunking & alignment (`usb/mod.rs:11`)**: `APP_BUF_LEN = 8192` bytes (16 sectors). `bao_flash.py` writes 8 KiB chunks with `O_RDWR | O_SYNC` (plus optional `--direct` `O_DIRECT` with 4 KiB-aligned `mmap` buffers), zero-padding any final tail to 4 KiB (`Uf2Block::from_bytes` cleanly ignores all-zero sectors), followed by `os.fsync()`.

### 2. Method B — `boot1` Serial CDC `uf2` Protocol (`/dev/bao-cdc`)
Verified directly in `xous-core/bao1x-boot/boot1/src/repl.rs`:
- **Command termination (`repl.rs:61, 71`)**: Commands execute on `\r` (`0x0D`); `\n` is ignored.
- **Deterministic framing (`repl.rs:1363-1368`)**: `boot1` emits no prompt; `bao_flash.py` uses `echo __BAO_FLASH_EOF__` as a read-only end-of-response sentinel and disables `localecho off` during flashing.
- **Auto-detection of `has-crc` (`repl.rs:160-290`)**:
  - `has-crc` → `true` (`--features uf2-spim`): sends `uf2 <base64_512B> <crc32_8hex>\r` (IEEE 802.3 CRC-32 matching `zlib.crc32`), verifies `Wrote <len> to 0x<addr> crc <crc32>`, and auto-retries on `CRC error`.
  - `has-crc` → `Command not recognized: has-crc` (legacy build): sends `uf2 <base64_512B>\r` and verifies `Wrote <len> to 0x<addr>`.

---

## Hard Safety Interlocks (Non-Bypassable)

1. **Strict RRAM Address Bounds**: Refuses any UF2 block with `target_addr < 0x6006_0000` (`boot0`/`boot1`), `target_addr >= 0x603B_0000`, or `target_addr + payload_size > 0x603B_0000` (persisted NvStore A/B @ `0x603B_0000..0x603B_4000`, `"BKV1"` KeyVault @ `0x603D_9000`, OWC / ACL / Data Slots / Key Slots / IFR >= `0x603D_A000`, and SPI swap), wrong family ID (`!= 0xA7D76373`), invalid magic/length, or overlapping intervals.
2. **Mandatory Live Pre-Flight Gate**: Before writing a single byte (in BOTH `msc` and `cdc` modes), runs `bootwait check`, `altboot`, and `audit` over `/dev/bao-cdc` and **aborts** unless:
   - `bootwait is Enable` (preserves zero-touch remote recovery!)
   - `altboot` is `PrimaryPartition`
   - `Program counter is in: "boot1"` (never `"altboot1"`, preventing `xous-core#941` brick!)
3. **Command Blocklist**: `Boot1Client` refuses to transmit `bootwait disable`, `bootwait toggle`, `altboot toggle`, `lockdown`, `paranoid enable`, `require-pq`, `self_destruct`, `baosec-init`, `boardtype <arg>`, or `usb_speed <arg>`.
4. **Post-Flash Integrity Gate**: Re-runs `audit` after every flash and verifies `boot0 partition` and `boot1 partition` SHA-512 digests are byte-for-byte unchanged. `--boot` is opt-in and refused if `Next stage` failed signature validation (preventing `die_no_std()` hang).

---

## Deploying to the Edge Host

```bash
export BAO_SSH_HOST="${BAO_SSH_HOST:-bao@bao.example.com}"
export BAO_SSH_PORT="${BAO_SSH_PORT:-22}"

# Copy deployment kit to edge host (from dev workstation)
scp -P "$BAO_SSH_PORT" -r tools/ravenna-deploy "${BAO_SSH_HOST}:~/ravenna-deploy"

# On edge host: 1) Run read-only pre-flight check (saves baseline audit log)
ssh -p "$BAO_SSH_PORT" "$BAO_SSH_HOST" '~/ravenna-deploy/preflight.sh'

# On edge host: 2) Offline verify + dry-run against live boot1
python3 ~/ravenna-deploy/bao_flash.py verify firmware.uf2
python3 ~/ravenna-deploy/bao_flash.py flash firmware.uf2 --dry-run

# On edge host: 3a) Flash via CDC serial (per-block CRC32 + ACK, safest default)
python3 ~/ravenna-deploy/bao_flash.py flash firmware.uf2 --method cdc --boot

# On edge host: 3b) OR fast rootless raw MSC flash via /dev/bao-uf2 (no mount/root!)
python3 ~/ravenna-deploy/bao_flash.py flash firmware.uf2 --method msc --direct --boot

# On edge host: 4) Launch static musl USB<->TAP bridge (10.77.0.1/30 <-> Baochip)
~/ravenna-deploy/bridge_tap.sh --wait 10 --crc
```

---

## Rebuilding Static `musl` `bao-usb-bridge` (Without Modifying `tools/usb-bridge/`)

```bash
export PATH="$HOME/.cargo/bin:$PATH"
RUSTFLAGS="-C target-feature=+crt-static" cargo build \
  --manifest-path tools/usb-bridge/Cargo.toml \
  --locked --release \
  --target x86_64-unknown-linux-musl \
  --target-dir tools/ravenna-deploy/.cargo-target
cp tools/ravenna-deploy/.cargo-target/x86_64-unknown-linux-musl/release/bao-usb-bridge \
   tools/ravenna-deploy/bin/bao-usb-bridge
rm -rf tools/ravenna-deploy/.cargo-target
```
