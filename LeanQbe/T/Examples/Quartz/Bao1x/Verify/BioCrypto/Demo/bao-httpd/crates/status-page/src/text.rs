//! Zero-alloc `GET /status.txt` curl-friendly plain-text diagnostics table (`<= 1.2 KiB`).

use bao_traits::ServerMetrics;

use crate::buf::{BufFull, ScratchBuf};
use crate::{ConnInfo, HwStatusInput};

/// Render a clean, aligned plain-text hardware diagnostics report for `curl .../status.txt`.
#[inline]
pub fn render_status_text(
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    render_status_text_with_conn(metrics, hw, None, out)
}

/// Render `/status.txt` with an optional per-request `CONN` line (zero server storage).
#[inline]
pub fn render_status_text_with_conn(
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    conn: Option<&ConnInfo<'_>>,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    render_status_text_pq(metrics, hw, conn, hw.pq_permille(metrics), out)
}

#[inline(never)]
pub(crate) fn render_status_text_pq(
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    conn: Option<&ConnInfo<'_>>,
    pq_pm: u16,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    let mut w = ScratchBuf::new(out);

    w.push_str_plain("== Baochip-1x · 22nm RISC-V SoC · RRAM (", hw.stepping);
    if let Some(ver) = hw.build_version {
        w.push_str_plain(" · ", ver);
    }

    // CPU & Clocks
    w.push_str(") ==\nCPU     : RV32IMAC + Zkne · ");
    w.push_cache_summary(hw.dcache_kib);
    w.push_str_u16(" | ", hw.fclk_mhz);
    w.push_str_u16("/", hw.aclk_mhz);
    w.push_str(" MHz | IPC ");
    w.push_millis_u16(hw.milli_ipc);
    w.push_str_tenths_u16(" | busy ", hw.cpu_busy_permille);

    // Crypto Engine (SCE PKE X25519 + BIO 4-core P-256 Sign)
    w.push_str_u32("%\nCRYPTO  : PKE X25519 ", hw.pke_x25519_us);
    w.push_str_u16(" us (pool ", hw.ephemeral_pool_avail);
    w.push_str_u16("/", hw.ephemeral_pool_cap);
    w.push_str_plain(") | ", hw.bio_mode);
    w.push_str_u32(" ", hw.bio_p256_us);
    w.push_str_u32(" us (", hw.bio_last_cycles);
    w.push_str(" cyc, ");
    w.push_bio_cores(hw.bio_cores_active_mask);

    // Network (bao0 CDC-NCM)
    w.push_str_plain(")\nLINK    : ", hw.transport_name);
    w.push_str_u16(" (", hw.usb_speed_mbps);
    w.push_str_tenths_u16(" Mbps) | ", hw.ncm_frames_per_ntb_deci);
    w.push_str_u64(" frm/NTB | NTBs ", hw.ncm_rx_ntbs);
    w.push_str_u64("/", hw.ncm_tx_ntbs);
    w.push_str_u32(" | tx/rx ", hw.tx_kbps_1s);
    w.push_str_u32("/", hw.rx_kbps_1s);
    w.push_str_u64(" kbps | pkts ", hw.rx_packets);
    w.push_str_u64("/", hw.tx_packets);

    // TLS 1.3, ACME & PQ
    w.push_str_plain("\nTLS 1.3 : ", hw.tls_cipher);
    w.push_str_plain(" | ", hw.cert_source);
    w.push_str_opt_u16_or_na(" (", hw.cert_days_remaining, "d");
    w.push_str_u64(") | hs ", metrics.handshakes_full);
    w.push_str_u64("/", metrics.handshakes_resumed);
    w.push_str_u64("/", metrics.handshakes_shed);
    w.push_str_u64("/", metrics.handshakes_timed_out);
    if hw.pq_enabled {
        w.push_str_tenths_u16(" | PQ X25519MLKEM768 + X25519 ", pq_pm);
        w.push_str_u64("% (", hw.handshakes_pq);
    } else {
        w.push_str_tenths_u16(" | PQ X25519MLKEM768 ", pq_pm);
        w.push_str_u64("% (", hw.pq_client_hellos);
    }

    // Server / SRAM
    w.push_str_uptime_compact(")\nSERVER  : up ", metrics.uptime_ms);
    w.push_str_u16(" | conns ", metrics.active_conns);
    w.push_str_u16("/", metrics.max_conns);
    w.push_str_u64(" (lru ", metrics.conns_evicted_lru);
    w.push_str_u64(") | reqs ", metrics.requests_total);
    w.push_str_bytes_human(" | tx ", metrics.bytes_tx_total);
    w.push_str_u16(" | bioQ ", metrics.bio_queue_depth);
    w.push_str_bytes_human(" | heap ", u64::from(metrics.heap_used_bytes));
    w.push_str_bytes_human("/", u64::from(metrics.heap_limit_bytes));
    w.push_str_bytes_human(" (pk ", u64::from(metrics.heap_peak_bytes));

    // Power, Thermal & Watchdog
    w.push_str_opt_tenths_i16_or_na(")\nHEALTH  : die ", hw.die_temp_deci_c, " C");
    w.push_str_opt_u16_or_na(" | VDD85 ", hw.vdd85_target_mv, " mV");
    w.push_str(if hw.pmu_brownout_ok {
        " | BOD OK"
    } else {
        " | BOD FAULT"
    });
    w.push_str_u32(" | WDT ", hw.wdt_remaining_ms);
    w.push_str_plain(" ms | reset ", hw.reset_reason);
    if let Some(cfg) = hw.build_config {
        w.push_str_plain("\nBUILD   : ", cfg.version);
        w.push_str_plain(" | ", cfg.rustc);
        w.push_str_plain(" | ", cfg.target);
        w.push_str_plain(" | ", cfg.profile);
        w.push_str_plain("\nFEATURES: ", cfg.features);
        w.push_str_plain("\nFLAGS   : ", cfg.target_features);
        if !cfg.codegen_flags.is_empty() {
            w.push_str_plain(" | ", cfg.codegen_flags);
        }
        if !cfg.crate_opts.is_empty() {
            w.push_str_plain("\nCRATE_O : ", cfg.crate_opts);
        }
    }
    w.push_str(concat!("\nNOTE    : ", crate::demo_notice!(), "\n"));

    if let Some(c) = conn {
        push_conn_info_text(&mut w, c);
    }

    w.finish()
}

#[inline(never)]
pub(crate) fn push_conn_info_text(w: &mut ScratchBuf<'_>, c: &ConnInfo<'_>) {
    w.push_str_plain("CONN    : ", c.tls_version);
    w.push_str_plain(" | ", c.kx_group);
    w.push_str_plain(" | ", c.cipher);
    w.push_str_plain(if c.resumed { " | resumed | " } else { " | full | " }, c.encoding);
    w.push_byte(b'\n');
}

/// Render a compact, zero-alloc live SSH userauth greeting banner (`<= 640 B`)
/// incorporating live `CPU`, `TLS 1.3`, `SERVER`, and `HEALTH` lines directly from the
/// 1 Hz cached `/status.txt` snapshot (zero extra hardware reads).
///
/// The HTTPS URL is formatted dynamically from `host` (`https://<host>/`).
#[inline(never)]
pub fn render_ssh_userauth_banner(
    host: &str,
    status_txt: &[u8],
    out: &mut [u8],
) -> Result<usize, BufFull> {
    const PREFIXES: [&[u8]; 4] = [b"CPU     :", b"TLS 1.3 :", b"SERVER  :", b"HEALTH  :"];

    let mut w = ScratchBuf::new(out);
    w.push_str("Welcome to Baochip-1x (22nm RISC-V RV32IMAC+Zkne · RRAM)\n");
    let clean_host = host.trim().trim_end_matches('/');
    if clean_host.is_empty() {
        w.push_str("Bare-metal #![no_std] Rust HTTPS + SSH\n");
    } else {
        w.push_str_plain("Bare-metal #![no_std] Rust HTTPS + SSH · https://", clean_host);
        w.push_str("/\n");
    }

    let mut seen_mask: u8 = 0;
    for raw_line in status_txt.split(|&b| b == b'\n') {
        let line = raw_line.strip_suffix(b"\r").unwrap_or(raw_line);
        let mut matched_bit = None;
        for (idx, prefix) in PREFIXES.iter().enumerate() {
            let bit = 1u8 << idx;
            if (seen_mask & bit) == 0 && line.starts_with(prefix) {
                matched_bit = Some(bit);
                break;
            }
        }
        if let Some(bit) = matched_bit {
            if let Ok(s) = core::str::from_utf8(line) {
                seen_mask |= bit;
                w.push_str_plain("", s);
                w.push_byte(b'\n');
                if seen_mask == 0x0F {
                    break;
                }
            }
        }
    }

    w.push_str(concat!(
        "Authorized public key required (ssh-ed25519, ssh-mldsa44-ed25519). ",
        crate::demo_notice!(),
        ".\n"
    ));

    w.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_status_txt() -> ([u8; 1536], usize) {
        let mut m = ServerMetrics::default();
        m.uptime_ms = 3 * 86_400_000 + 4 * 3_600_000;
        m.active_conns = 4;
        m.max_conns = 16;
        m.conns_evicted_lru = 0;
        m.requests_total = 9_876;
        m.bytes_tx_total = 12_897_484;
        m.bio_queue_depth = 0;
        m.heap_used_bytes = 4_300;
        m.heap_limit_bytes = 65_536;
        m.heap_peak_bytes = 8_294;
        m.handshakes_full = 1_234;
        m.handshakes_resumed = 567;
        m.handshakes_shed = 0;
        m.handshakes_timed_out = 0;

        let mut hw = HwStatusInput::const_default();
        hw.milli_ipc = 740;
        hw.cpu_busy_permille = 385;
        hw.die_temp_deci_c = Some(425);
        hw.vdd85_target_mv = Some(813);
        hw.wdt_remaining_ms = 14_950;
        hw.cert_days_remaining = Some(87);
        hw.pq_enabled = true;
        hw.handshakes_pq = 1_156;

        let mut buf = [0u8; 1536];
        let len = render_status_text(&m, &hw, &mut buf).expect("status.txt fits");
        (buf, len)
    }

    #[test]
    fn ssh_banner_uses_dynamic_host_and_extracts_live_status_lines() {
        let (status_buf, status_len) = sample_status_txt();
        let status_txt = &status_buf[..status_len];

        let mut out_a = [0u8; 768];
        let len_a = render_ssh_userauth_banner("bao.example.org", status_txt, &mut out_a)
            .expect("banner fits in 768 B");
        assert!(len_a <= 640, "banner should fit in <= 640 B, got {len_a} B");
        let banner_a = core::str::from_utf8(&out_a[..len_a]).expect("valid utf8");

        assert!(banner_a.contains("Welcome to Baochip-1x (22nm RISC-V RV32IMAC+Zkne · RRAM)\n"));
        assert!(banner_a.contains("Bare-metal #![no_std] Rust HTTPS + SSH · https://bao.example.org/\n"));
        assert!(banner_a.contains("\nCPU     : RV32IMAC + Zkne · 16 KiB I$/D$ | 700/350 MHz | IPC 0.740 | busy 38.5%\n"));
        assert!(banner_a.contains("\nTLS 1.3 : TLS_AES_128_GCM_SHA256 | Let's Encrypt (87d)"));
        assert!(banner_a.contains("\nSERVER  : up 3d 4h | conns 4/16"));
        assert!(banner_a.contains("\nHEALTH  : die 42.5 C | VDD85 813 mV | BOD OK | WDT 14950 ms | reset POR\n"));
        assert!(banner_a.ends_with("Authorized public key required (ssh-ed25519, ssh-mldsa44-ed25519). Bao1x tech demo — not for production use.\n"));
        // Verify non-selected lines from status_txt are NOT pulled into the compact banner.
        assert!(!banner_a.contains("CRYPTO  :"));
        assert!(!banner_a.contains("LINK    :"));
        assert!(!banner_a.contains("NOTE    :"));

        // Switch host dynamically and ensure the link updates cleanly.
        let mut out_b = [0u8; 768];
        let len_b = render_ssh_userauth_banner("chip-demo.example.net/", status_txt, &mut out_b)
            .expect("second banner fits");
        let banner_b = core::str::from_utf8(&out_b[..len_b]).expect("valid utf8");
        assert!(banner_b.contains("https://chip-demo.example.net/\n"));
        assert!(!banner_b.contains("bao.example.org"));
    }

    #[test]
    fn ssh_banner_handles_empty_truncated_corrupt_and_tiny_buffers_without_panicking() {
        // 1. Empty status_txt + empty host.
        let mut out = [0u8; 768];
        let n = render_ssh_userauth_banner("", b"", &mut out).expect("empty status fits");
        let s = core::str::from_utf8(&out[..n]).expect("valid utf8");
        assert!(s.contains("Welcome to Baochip-1x"));
        assert!(s.contains("Bare-metal #![no_std] Rust HTTPS + SSH\n"));
        assert!(!s.contains("https://"));
        assert!(s.ends_with("Authorized public key required (ssh-ed25519, ssh-mldsa44-ed25519). Bao1x tech demo — not for production use.\n"));

        // 2. Truncated mid-line + CRLF + invalid UTF-8 line + duplicate prefix.
        let truncated = b"CPU     : RV32IMAC\r\nCPU     : DUPLICATE\nTLS 1.3 : bad\xffutf8\nHEALTH  : die 40.0 C";
        let n = render_ssh_userauth_banner("trunc.example.test", truncated, &mut out)
            .expect("truncated status fits");
        let s = core::str::from_utf8(&out[..n]).expect("valid utf8");
        assert!(s.contains("CPU     : RV32IMAC\n"));
        assert!(!s.contains("DUPLICATE"));
        assert!(!s.contains("TLS 1.3 :"));
        assert!(s.contains("HEALTH  : die 40.0 C\n"));

        // 3. Control characters in host or status lines are sanitized (no terminal escape injection).
        let dirty = b"CPU     : ok\x1b[31mred\n";
        let n = render_ssh_userauth_banner("host\x1b[2J.example.test", dirty, &mut out)
            .expect("sanitized fits");
        let s = core::str::from_utf8(&out[..n]).expect("valid utf8");
        assert!(!s.contains('\x1b'));
        assert!(s.contains("https://host [2J.example.test/\n"));
        assert!(s.contains("CPU     : ok [31mred\n"));

        // 4. Tiny output buffers fail cleanly with Err(BufFull).
        let (status_buf, status_len) = sample_status_txt();
        let full_len = render_ssh_userauth_banner(
            "bao.example.org",
            &status_buf[..status_len],
            &mut out,
        )
        .expect("full fits");
        for cap in [0usize, 1, 16, 64, full_len - 1] {
            let err = render_ssh_userauth_banner(
                "bao.example.org",
                &status_buf[..status_len],
                &mut out[..cap],
            );
            assert_eq!(err, Err(BufFull), "expected BufFull for cap={cap}");
        }
        assert_eq!(
            render_ssh_userauth_banner(
                "bao.example.org",
                &status_buf[..status_len],
                &mut out[..full_len],
            ),
            Ok(full_len)
        );
    }
}
