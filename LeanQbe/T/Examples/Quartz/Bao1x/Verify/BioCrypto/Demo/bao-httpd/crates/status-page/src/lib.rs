#![no_std]
#![forbid(unsafe_code)]
//! Zero-allocation `#![no_std]` minimal semantic HTML `/status`, unified `/status.json`,
//! curl-friendly `/status.txt`, and 1 Hz `CachedStatusSnapshots` for `bao-httpd` on
//! Baochip-1x (`22nm RISC-V SoC` · `RRAM`).
//!
//! Guarantees:
//! - Strictly `#![no_std]`, **zero `alloc`**, **zero floats**, **zero CSS/SVG/JS**
//! - Plain semantic HTML `/status` (~1.5 KiB, fits in 1-2 TCP packets, zero polling DoS)
//! - 1 Hz `CachedStatusSnapshots` bounds hardware reads & formatting to 1/sec under surge
//! - 1-line integration with `bao1x-telemetry` via [`HwStatusInput::update_from_telemetry`]

pub mod buf;
pub mod cache;
pub mod html;
pub mod http;
pub mod json;
pub mod text;

pub use buf::BufFull;
pub use cache::{
    CachedStatsJson, CachedStatusSnapshots, DEFAULT_REFRESH_INTERVAL_MS, DEFAULT_STATS_TTL_MS,
    HOME_HTTP_CAP, HTML_HTTP_CAP, JSON_HTTP_CAP, STATS_HTTP_CAP, TEXT_HTTP_CAP,
};
pub use html::{render_home_html, render_status_html, render_status_html_with_conn};
pub use http::{
    handle_status_request, handle_status_request_with_conn, render_home_html_http,
    render_status_html_http, render_status_html_http_with_conn, render_status_json_http,
    render_status_text_http, render_status_text_http_with_conn,
};
pub use json::{render_stats_json, render_stats_json_with_pq, render_status_json};
pub use text::{render_ssh_userauth_banner, render_status_text, render_status_text_with_conn};

macro_rules! demo_notice { () => { "Bao1x tech demo — not for production use" }; }
pub(crate) use demo_notice;

use bao_traits::ServerMetrics;
use bao1x_telemetry::{ChipTelemetrySnapshot, PerfDelta, SiliconStepping, UsbLinkSpeed};

/// Optional per-request TLS/HTTP connection details for the `"Your Connection"` footer line.
///
/// Passed ephemerally on the stack per request — requires **zero server-side storage**.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConnInfo<'a> {
    pub tls_version: &'a str,
    pub kx_group: &'a str,
    pub cipher: &'a str,
    pub resumed: bool,
    pub encoding: &'a str,
}

/// Compile-time firmware build configuration rendered on `/status`, `/status.json`, and
/// `/status.txt` (zero heap allocation, `&'static str` slices in RRAM `.rodata`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuildConfig {
    /// Package version and Rust edition (e.g. `"0.1.0 (ed2024)"`).
    pub version: &'static str,
    /// Compiler version (`rustc -V`).
    pub rustc: &'static str,
    /// Cargo target triple (e.g. `"riscv32imac-unknown-none-elf"`).
    pub target: &'static str,
    /// Cargo profile summary (e.g. `"release (opt=z, lto=true, cgu=1, panic=abort, debug=false)"`).
    pub profile: &'static str,
    /// Sorted comma-separated enabled Cargo features.
    pub features: &'static str,
    /// Enabled target ISA features (`CARGO_CFG_TARGET_FEATURE`).
    pub target_features: &'static str,
    /// Sanitized codegen/linker flags (host paths and `--remap-path-prefix` stripped).
    pub codegen_flags: &'static str,
    /// Per-crate profile `opt-level` overrides parsed from `Cargo.toml`.
    pub crate_opts: &'static str,
}

/// Plain `Copy`, zero-heap Baochip-1x hardware telemetry snapshot for `/status`,
/// `/status.json`, and `/status.txt`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HwStatusInput {
    // CPU & Clocks (22nm RISC-V SoC · RV32IMAC + Zkne · 16 KiB I$/D$)
    /// BIO / PLL0 fast clock in MHz (default `700`).
    pub fclk_mhz: u16,
    /// VexRiscv CPU clock in MHz (default `350`).
    pub aclk_mhz: u16,
    /// Instructions per cycle scaled by 1000 (e.g. `740` = `0.740` IPC from `minstret/mcycle`).
    pub milli_ipc: u16,
    /// CPU busy utilization scaled by 1000 (e.g. `385` = `38.5%`).
    pub cpu_busy_permille: u16,
    /// Verified D-cache size in KiB decoded from VexRiscv CSR `0xCC0` (default `16`).
    pub dcache_kib: u16,
    /// Silicon stepping or target tag (e.g. `"A0"`, `"A1"`, `"sim"`).
    pub stepping: &'static str,
    /// Optional firmware build/version tag (e.g. `"0.1.0-g1a2b3c"`).
    pub build_version: Option<&'static str>,
    /// Optional compile-time full build configuration (rendered on `/status`, `/status.json`, `/status.txt`).
    pub build_config: Option<&'static BuildConfig>,

    // Power, Thermal & Watchdog
    /// 10-bit SARADC die temperature in tenths of °C (e.g. `Some(425)` = `42.5 °C`).
    pub die_temp_deci_c: Option<i16>,
    /// PMU `VDD85` digital core LDO trim target in mV (e.g. `Some(813)`).
    pub vdd85_target_mv: Option<u16>,
    /// `true` iff `PMU_FR == 0` (no sticky brownout/UV fault) and all PMU rails are ready.
    pub pmu_brownout_ok: bool,
    /// Watchdog timer remaining before reset in milliseconds.
    pub wdt_remaining_ms: u32,
    /// Last hardware reset cause (`"POR"`, `"WDT"`, `"SW"`, `"BOD"`, `"SEC"`).
    pub reset_reason: &'static str,

    // Crypto Engine (Locked Split: SCE PKE Ephemeral X25519 + BIO P-256 Sign)
    /// Measured SCE PKE X25519 scalar multiplication latency in microseconds.
    pub pke_x25519_us: u32,
    /// Available pre-generated X25519 ephemeral keypairs in the idle pool.
    pub ephemeral_pool_avail: u16,
    /// Capacity of the X25519 ephemeral keypair pool.
    pub ephemeral_pool_cap: u16,
    /// Active BIO P-256 table header label (e.g. `"BIO 4-core P-256"` or `"BIO 3+1-core"`).
    pub bio_label: &'static str,
    /// Active BIO P-256 signing mode label (e.g. `"BIO P-256 Sign"`).
    pub bio_mode: &'static str,
    /// Measured BIO ECDSA P-256 signing latency in microseconds.
    pub bio_p256_us: u32,
    /// Last BIO P-256 signing cycle count.
    pub bio_last_cycles: u32,
    /// Bitmask `[3:0]` of active BIO cores (`SFR_CTRL[3:0]`).
    pub bio_cores_active_mask: u8,

    // USB-HS / bao0 CDC-NCM Transport
    /// Active TCP stack label (e.g. `"bao-tcp-fast"` or `"smoltcp"`).
    pub tcp_stack: &'static str,
    /// Active L2 transport name (e.g. `"bao0 CDC-NCM"`).
    pub transport_name: &'static str,
    /// Negotiated USB link speed in Mbps (e.g. `480` for USB-HS).
    pub usb_speed_mbps: u16,
    /// Average Ethernet frames per CDC-NCM NTB scaled by 10 (e.g. `50` = `5.0`).
    pub ncm_frames_per_ntb_deci: u16,
    /// Cumulative received CDC-NCM NTBs.
    pub ncm_rx_ntbs: u64,
    /// Cumulative transmitted CDC-NCM NTBs.
    pub ncm_tx_ntbs: u64,
    pub rx_packets: u64,
    pub tx_packets: u64,
    /// Rolling 1-second transmit throughput in kbps.
    pub tx_kbps_1s: u32,
    /// Rolling 1-second receive throughput in kbps.
    pub rx_kbps_1s: u32,

    // TLS 1.3, ACME & PQ ClientHello Counter
    /// Active TLS 1.3 cipher suite (e.g. `"TLS_AES_128_GCM_SHA256"`).
    pub tls_cipher: &'static str,
    /// Certificate source label (e.g. `"Let's Encrypt"`, `"Self-Signed"`).
    pub cert_source: &'static str,
    /// Days remaining before leaf certificate expiration.
    pub cert_days_remaining: Option<u16>,
    /// Cumulative TLS ClientHellos advertising a PQ hybrid key share (e.g. X25519MLKEM768).
    pub pq_client_hellos: u64,
    /// `true` when live hybrid post-quantum `X25519MLKEM768` (`0x11EC`) is enabled.
    pub pq_enabled: bool,
    /// Cumulative completed TLS 1.3 handshakes negotiated with `X25519MLKEM768` (`0x11EC`).
    pub handshakes_pq: u64,
    /// `true` when the firmware embeds the read-only `/src/` code browser (`embed-source`).
    pub has_src_browser: bool,
}

impl HwStatusInput {
    /// Compile-time Baochip-1x default telemetry snapshot (`700 MHz` FCLK / `350 MHz` ACLK).
    pub const fn const_default() -> Self {
        Self {
            fclk_mhz: 700,
            aclk_mhz: 350,
            milli_ipc: 0,
            cpu_busy_permille: 0,
            dcache_kib: 16,
            stepping: "A1",
            build_version: None,
            build_config: None,
            die_temp_deci_c: None,
            vdd85_target_mv: None,
            pmu_brownout_ok: true,
            wdt_remaining_ms: 0,
            reset_reason: "POR",
            pke_x25519_us: 0,
            ephemeral_pool_avail: 0,
            ephemeral_pool_cap: 0,
            bio_label: "BIO 4-core P-256",
            bio_mode: "BIO P-256 Sign",
            bio_p256_us: 0,
            bio_last_cycles: 0,
            bio_cores_active_mask: 0,
            tcp_stack: "smoltcp",
            transport_name: "bao0 CDC-NCM",
            usb_speed_mbps: 480,
            ncm_frames_per_ntb_deci: 0,
            ncm_rx_ntbs: 0,
            ncm_tx_ntbs: 0,
            rx_packets: 0,
            tx_packets: 0,
            tx_kbps_1s: 0,
            rx_kbps_1s: 0,
            tls_cipher: "TLS_AES_128_GCM_SHA256",
            cert_source: "Let's Encrypt",
            cert_days_remaining: None,
            pq_client_hellos: 0,
            pq_enabled: false,
            handshakes_pq: 0,
            has_src_browser: false,
        }
    }

    /// Update hardware-sensed CPU, clock, cache, thermal, PMU, WDT, BIO, and USB fields
    /// directly from a `bao1x-telemetry` snapshot and performance delta.
    ///
    /// Preserves driver/software metrics (`pke_x25519_us`, `bio_p256_us`, `bio_last_cycles`,
    /// `ephemeral_pool_*`, `ncm_*`, `rx/tx_packets`, `pq_client_hellos`, `tls_*`, `cert_*`).
    pub fn update_from_telemetry(&mut self, snap: &ChipTelemetrySnapshot, perf: &PerfDelta) {
        self.fclk_mhz = snap.clocks.fclk_mhz;
        self.aclk_mhz = (snap.clocks.aclk_khz / 1_000) as u16;
        self.milli_ipc = perf.milli_ipc.min(u32::from(u16::MAX)) as u16;
        self.cpu_busy_permille = perf.active_duty_permille;

        let dcache_bytes = snap.cpu.dcache_total_bytes();
        if dcache_bytes > 0 {
            self.dcache_kib = (dcache_bytes / 1024) as u16;
        }

        self.stepping = match snap.stepping {
            SiliconStepping::A0 => "A0",
            SiliconStepping::A1 => "A1",
            SiliconStepping::Unknown => "unknown",
        };

        self.die_temp_deci_c = snap.power.die_temp_tenths_c();
        self.vdd85_target_mv = (snap.power.vdd85d_target_mv != 0)
            .then_some(snap.power.vdd85d_target_mv);
        self.pmu_brownout_ok = snap.power.pmu_fault_mask == 0 && snap.power.all_rails_ready();

        self.wdt_remaining_ms = snap.wdt.wdt_remaining_ms;
        self.reset_reason = if snap.wdt.reset_by_wdt() {
            "WDT"
        } else if snap.wdt.reset_by_voltage_detector() {
            "BOD"
        } else if snap.wdt.reset_by_security() {
            "SEC"
        } else if snap.wdt.reset_by_sw_chip() {
            "SW"
        } else if snap.wdt.reset_by_por() {
            "POR"
        } else {
            "UNK"
        };

        self.bio_cores_active_mask = if snap.bio.clock_enabled {
            snap.bio.cores_enabled_mask & 0x0F
        } else {
            0
        };

        self.usb_speed_mbps = if !snap.usb.clock_enabled {
            0
        } else {
            match snap.usb.speed() {
                UsbLinkSpeed::HighSpeed480Mbps => 480,
                UsbLinkSpeed::FullSpeed12Mbps => 12,
                UsbLinkSpeed::Disconnected => 0,
            }
        };
    }

    /// Compute the active PQ handshake / ClientHello share in tenths of a percent (`0..=1000`).
    #[inline]
    pub fn pq_permille(&self, metrics: &ServerMetrics) -> u16 {
        let pq_count = if self.pq_enabled {
            self.handshakes_pq
        } else {
            self.pq_client_hellos
        };
        pq_permille(metrics, pq_count)
    }
}

impl Default for HwStatusInput {
    fn default() -> Self {
        Self::const_default()
    }
}

/// Compute PQ ClientHello share in tenths of a percent (`0..=1000`, e.g. `642` = `64.2%`)
/// using overflow-safe integer math (zero floats, zero `u128` division).
#[inline]
pub fn pq_permille(metrics: &ServerMetrics, pq_client_hellos: u64) -> u16 {
    let total = metrics
        .handshakes_full
        .saturating_add(metrics.handshakes_resumed);
    if total == 0 || pq_client_hellos == 0 {
        return 0;
    }
    if pq_client_hellos >= total {
        return 1000;
    }
    if total <= u64::from(u32::MAX / 1000) {
        (((pq_client_hellos as u32) * 1000) / (total as u32)) as u16
    } else if pq_client_hellos <= u64::MAX / 1000 {
        ((pq_client_hellos * 1000) / total) as u16
    } else {
        let denom = (total / 1000).max(1);
        (pq_client_hellos / denom).min(1000) as u16
    }
}
