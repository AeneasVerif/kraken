//! Zero-alloc minimal semantic HTML renderers for `GET /` (`<= 1,410 B`, 1-MSS TLS+HTTP) and
//! `GET /status` (`<= 3.0 KiB` full HTTP/1.1 including build configuration).
//!
//! - `GET /`: plain semantic HTML5 + tiny 1-line `<style>`, zero JS, zero SVG.
//! - `GET /status`: strictly unstyled semantic HTML5 — zero CSS, zero SVG, zero JS
//!   (eliminates background-tab polling amplification under HN front-page load).

use bao_traits::ServerMetrics;

use crate::buf::{BufFull, ScratchBuf};
use crate::{ConnInfo, HwStatusInput};

const HTML_FOOTER_PREFIX_LEN: usize = "<hr><p><a href=\"/\">/</a>".len();
pub(crate) const HTML_FOOTER_MARKER: &str = concat!(
    "<hr><p><a href=\"/\">/</a> · <a href=\"/status.txt\">/status.txt</a> · ",
    crate::demo_notice!(),
    "</p>"
);
const HTML_FOOTER_TAIL: &str = HTML_FOOTER_MARKER.split_at(HTML_FOOTER_PREFIX_LEN).1;

/// Render the plain semantic HTML homepage (`GET /`) with accurate Baochip-1x description
/// and live 1 Hz telemetry interspersed (`<= 1,410 B` complete HTTP/1.1 response so
/// `HTTP 200 OK + 22 B TLS + 24 B close_notify <= 1,456 B <= 1,460 B` single TCP MSS).
#[inline]
pub fn render_home_html(
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    render_home_html_pq(metrics, hw, hw.pq_permille(metrics), out)
}

#[inline(never)]
pub(crate) fn render_home_html_pq(
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    pq_pm: u16,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    let mut w = ScratchBuf::new(out);

    w.push_str_html(
        "<!doctype html><meta charset=\"utf-8\"><title>Baochip-1x</title>\
<style>body{max-width:46em;margin:1em auto;padding:0 1em;font:15px/1.5 monospace}</style>\
<h1>Baochip-1x</h1>\
<p>Bare-metal <code>#![no_std]</code> Rust HTTPS on <b>Baochip-1x</b> (22nm RISC-V SoC: \
350 MHz VexRiscv RV32IMAC+Zkne, 16 KiB I$/D$, 4x 700 MHz BIO PicoRV32, 2 MiB SRAM, 4 MiB RRAM).</p>\
<p>Stack: USB-HS CDC-NCM, ",
        hw.tcp_stack,
    );
    w.push_str(
        ", tls-slim TLS 1.3 (144 B/conn, TLS_AES_128_GCM_SHA256), \
Let's Encrypt ACME v2 (TLS-ALPN-01).</p>\
<p>Crypto: SCE PKE X25519 + ",
    );
    if hw.pq_enabled {
        w.push_str("3x BIO ML-KEM-768/P-256 + C3 GHASH");
    } else if hw.bio_label != "BIO 4-core P-256" {
        w.push_str_html("", hw.bio_mode);
    } else {
        w.push_str("4x BIO open-RTL CT ECDSA P-256");
    }
    w.push_str_uptime_compact(
        " + Vex Zkne AES-128-CTR + CT GHASH + SCE TRNG.</p>\
<p>Live: up ",
        metrics.uptime_ms,
    );
    w.push_str_u16(" · ", metrics.active_conns);
    w.push_str_u16("/", metrics.max_conns);
    w.push_str_u64(" conns · TLS ", metrics.handshakes_full);
    w.push_str_u64(" full/", metrics.handshakes_resumed);
    w.push_str_u64(" res · ", metrics.requests_total);
    w.push_str_bytes_human(" reqs · heap ", u64::from(metrics.heap_used_bytes));
    w.push_str_bytes_human("/", u64::from(metrics.heap_limit_bytes));
    w.push_str_u32(" · PKE X25519 ", hw.pke_x25519_us);
    w.push_str_u32(" us · BIO P-256 ", hw.bio_p256_us);
    w.push_str_u16(" us · ", hw.fclk_mhz);
    w.push_str_u16("/", hw.aclk_mhz);
    w.push_str(" MHz");
    if let Some(t) = hw.die_temp_deci_c {
        w.push_str(" · ");
        w.push_tenths_i16(t);
        w.push_str(" °C");
    }
    if hw.pq_enabled {
        w.push_str_u64(" · PQ X25519MLKEM768 ", hw.handshakes_pq);
        w.push_str_tenths_u16(" (", pq_pm);
        w.push_str("%).</p><p>");
    } else {
        w.push_str_tenths_u16(" · PQ ClientHellos ", pq_pm);
        w.push_str("%.</p><p>");
    }
    if hw.has_src_browser {
        w.push_str("<a href=\"/src/\">/src/</a> · ");
    }
    w.push_str("<a href=\"/status\">/status</a>");
    w.push_str(HTML_FOOTER_TAIL);
    w.finish()
}

/// Render the minimal semantic HTML `/status` page into `out` with **zero heap allocations**.
#[inline]
pub fn render_status_html(
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    render_status_html_with_conn(metrics, hw, None, out)
}

/// Render the minimal semantic HTML `/status` page with an optional per-request
/// **"Your Connection"** footer line (zero server storage).
#[inline]
pub fn render_status_html_with_conn(
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    conn: Option<&ConnInfo<'_>>,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    render_status_html_pq(metrics, hw, conn, hw.pq_permille(metrics), out)
}

#[inline(never)]
pub(crate) fn render_status_html_pq(
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    conn: Option<&ConnInfo<'_>>,
    pq_pm: u16,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    let mut w = ScratchBuf::new(out);

    w.push_str_html(
        "<!doctype html><meta charset=\"utf-8\"><title>Baochip-1x Status</title><h1>Baochip-1x Status</h1><p>22nm RISC-V SoC · RRAM · ",
        hw.stepping,
    );
    if let Some(ver) = hw.build_version {
        w.push_str_html(" · ", ver);
    }
    w.push_str_uptime_compact(" · Up ", metrics.uptime_ms);

    // CPU & Clocks
    w.push_str("</p><h2>CPU &amp; Clocks</h2><table><tr><th>ISA / Cache</th><td>RV32IMAC + Zkne · ");
    w.push_cache_summary(hw.dcache_kib);
    w.push_str_u16("</td></tr><tr><th>Clocks</th><td>", hw.fclk_mhz);
    w.push_str_u16("/", hw.aclk_mhz);
    w.push_str(" MHz (BIO/Vex)</td></tr><tr><th>IPC / Busy</th><td>");
    w.push_millis_u16(hw.milli_ipc);
    w.push_str_tenths_u16(" · ", hw.cpu_busy_permille);

    // Crypto Engine (SCE PKE Ephemeral X25519 + BIO P-256 / ML-KEM-768)
    w.push_str_u32("%</td></tr></table><h2>Crypto</h2><table><tr><th>PKE X25519</th><td>", hw.pke_x25519_us);
    w.push_str_u16(" us · pool ", hw.ephemeral_pool_avail);
    w.push_str_u16("/", hw.ephemeral_pool_cap);
    w.push_str_html("</td></tr><tr><th>", hw.bio_label);
    w.push_str_html("</th><td>", hw.bio_mode);
    w.push_str_u32(" · ", hw.bio_p256_us);
    w.push_str_u32(" us (", hw.bio_last_cycles);
    w.push_str(" cyc) · ");
    w.push_bio_cores(hw.bio_cores_active_mask);
    w.push_str_u16("</td></tr><tr><th>Queue / Inflight</th><td>", metrics.bio_queue_depth);
    w.push_str_u16(" / ", metrics.inflight_handshakes);

    // Network (bao0 CDC-NCM)
    w.push_str_html("</td></tr></table><h2>Network</h2><table><tr><th>Transport</th><td>", hw.transport_name);
    w.push_str_u16(" (", hw.usb_speed_mbps);
    w.push_str_tenths_u16(" Mbps)</td></tr><tr><th>CDC-NCM</th><td>", hw.ncm_frames_per_ntb_deci);
    w.push_str_u64(" frm/NTB · NTBs ", hw.ncm_rx_ntbs);
    w.push_str_u64("/", hw.ncm_tx_ntbs);
    w.push_str_u32("</td></tr><tr><th>Traffic</th><td>tx ", hw.tx_kbps_1s);
    w.push_str_u32(" / rx ", hw.rx_kbps_1s);
    w.push_str_u64(" kbps · pkts ", hw.rx_packets);
    w.push_str_u64("/", hw.tx_packets);
    w.push_str_bytes_human(" · ", metrics.bytes_tx_total);

    // TLS 1.3, PQ & Server
    w.push_str_html("</td></tr></table><h2>TLS &amp; Server</h2><table><tr><th>Cert / Cipher</th><td>", hw.cert_source);
    w.push_str_opt_u16_or_na(" (", hw.cert_days_remaining, "d");
    w.push_str_html(") · ", hw.tls_cipher);
    w.push_str_u64("</td></tr><tr><th>Handshakes</th><td>full ", metrics.handshakes_full);
    w.push_str_u64(" · res ", metrics.handshakes_resumed);
    w.push_str_u64(" · shed ", metrics.handshakes_shed);
    w.push_str_u64(" · to ", metrics.handshakes_timed_out);
    if hw.pq_enabled {
        w.push_str_tenths_u16("</td></tr><tr><th>PQ Hybrid</th><td>X25519MLKEM768 + X25519 · ", pq_pm);
        w.push_str_u64("% (", hw.handshakes_pq);
    } else {
        w.push_str_tenths_u16("</td></tr><tr><th>PQ ClientHellos</th><td>X25519MLKEM768 · ", pq_pm);
        w.push_str_u64("% (", hw.pq_client_hellos);
    }
    w.push_str_u16(")</td></tr><tr><th>Conns / Reqs</th><td>", metrics.active_conns);
    w.push_str_u16("/", metrics.max_conns);
    w.push_str_u64(" (lru ", metrics.conns_evicted_lru);
    w.push_str_u64(") · ", metrics.requests_total);
    w.push_str_bytes_human("</td></tr><tr><th>SRAM Heap</th><td>", u64::from(metrics.heap_used_bytes));
    w.push_str_bytes_human(" / ", u64::from(metrics.heap_limit_bytes));
    w.push_str_bytes_human(" (pk ", u64::from(metrics.heap_peak_bytes));

    // Power, Thermal & Watchdog
    w.push_str_opt_tenths_i16_or_na(
        ")</td></tr></table><h2>Health</h2><table><tr><th>Die / PMU</th><td>",
        hw.die_temp_deci_c,
        " °C",
    );
    w.push_str_opt_u16_or_na(" · VDD85 ", hw.vdd85_target_mv, " mV");
    w.push_str(if hw.pmu_brownout_ok {
        " · BOD OK"
    } else {
        " · BOD FAULT"
    });
    w.push_str_u32("</td></tr><tr><th>Watchdog</th><td>", hw.wdt_remaining_ms);
    w.push_str_html(" ms · reset ", hw.reset_reason);
    w.push_str("</td></tr></table>");

    if let Some(cfg) = hw.build_config {
        w.push_str_html("<h2>Build</h2><table><tr><th>Version</th><td>", cfg.version);
        w.push_str_html(" · ", cfg.rustc);
        w.push_str_html("</td></tr><tr><th>Target</th><td>", cfg.target);
        w.push_str_html(" · ", cfg.profile);
        w.push_str_html("</td></tr><tr><th>Features</th><td>", cfg.features);
        w.push_str_html("</td></tr><tr><th>ISA / Flags</th><td>", cfg.target_features);
        if !cfg.codegen_flags.is_empty() {
            w.push_str_html(" · ", cfg.codegen_flags);
        }
        if !cfg.crate_opts.is_empty() {
            w.push_str_html("</td></tr><tr><th>Crate Opts</th><td>", cfg.crate_opts);
        }
        w.push_str("</td></tr></table>");
    }

    if let Some(c) = conn {
        push_conn_info_html(&mut w, c);
    }

    w.push_str(HTML_FOOTER_MARKER);
    w.finish()
}

#[inline(never)]
pub(crate) fn push_conn_info_html(w: &mut ScratchBuf<'_>, c: &ConnInfo<'_>) {
    w.push_str_html("<p>Your connection: ", c.tls_version);
    w.push_str_html(" · ", c.kx_group);
    w.push_str_html(" · ", c.cipher);
    w.push_str_html(if c.resumed { " · resumed · " } else { " · full · " }, c.encoding);
    w.push_str("</p>");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::http::render_home_html_http;
    use crate::json::{render_stats_json_with_pq, render_status_json};

    #[test]
    fn pq_and_fast_tcp_labels_render_and_fit_single_mss() {
        let m = ServerMetrics {
            uptime_ms: 999 * 86_400_000,
            active_conns: 128,
            max_conns: 128,
            handshakes_full: 9_999_999,
            handshakes_resumed: 9_999_999,
            requests_total: 99_999_999,
            heap_used_bytes: 1_258_291,
            heap_limit_bytes: 1_900_000,
            ..ServerMetrics::default()
        };
        let mut hw = HwStatusInput::const_default();
        hw.tcp_stack = "bao-tcp-fast";
        hw.bio_label = "BIO 3+1-core";
        hw.bio_mode = "3x P-256/ML-KEM + C3 GHASH";
        hw.pq_enabled = true;
        hw.handshakes_pq = 12_345_678;
        hw.has_src_browser = true;
        hw.die_temp_deci_c = Some(425);

        let mut buf = [0u8; 3072];
        let http_len = render_home_html_http(&m, &hw, true, false, &mut buf).expect("home fits");
        assert!(
            http_len <= 1410,
            "PQ + bao-tcp-fast GET / ({http_len} B) exceeds 1,410 B single-MSS budget"
        );
        let home = core::str::from_utf8(&buf[..http_len]).unwrap();
        assert!(home.contains("bao-tcp-fast"));
        assert!(!home.contains("smoltcp"));
        assert!(home.contains("ML-KEM-768"));
        assert!(home.contains("PQ X25519MLKEM768 12345678"));

        let st_len = render_status_html(&m, &hw, &mut buf).expect("status fits");
        let st = core::str::from_utf8(&buf[..st_len]).unwrap();
        assert!(st.contains("<th>BIO 3+1-core</th>"));
        assert!(st.contains("3x P-256/ML-KEM + C3 GHASH"));
        assert!(st.contains("X25519MLKEM768 + X25519"));
        assert!(st.contains("(12345678)"));

        let j_len = render_status_json(&m, &hw, &mut buf).expect("json fits");
        let v: serde_json::Value = serde_json::from_slice(&buf[..j_len]).unwrap();
        assert_eq!(v["tls"]["pq_enabled"], true);
        assert_eq!(v["tls"]["handshakes_pq"], 12_345_678);

        let s_len =
            render_stats_json_with_pq(&m, "pke=1050u/300M bp3=2270u s=hw", 12_345_678, true, &mut buf)
                .expect("stats fits");
        let sv: serde_json::Value = serde_json::from_slice(&buf[..s_len]).unwrap();
        assert_eq!(sv["pq_enabled"], true);
        assert_eq!(sv["handshakes_pq"], 12_345_678);
    }

    #[test]
    fn full_build_config_renders_in_status_html_json_text_and_fits_3k_scratch() {
        static CFG: crate::BuildConfig = crate::BuildConfig {
            version: "0.1.0 (ed2024)",
            rustc: "rustc 1.94.0 (4a4ef493e 2026-03-02)",
            target: "riscv32imac-unknown-none-elf",
            profile: "release (opt=z, lto=true, cgu=1, panic=abort, debug=false)",
            features: "acme-prod, bio-3plus1-ghash, embed-source, fast-tcp, pke-x25519, pq-mlkem768, transport-ncm",
            target_features: "a,c,m,zkne",
            codegen_flags: "-C target-feature=+zkne -C link-arg=-Tbao1x.x",
            crate_opts: "O3: bao-traits, bao1x-bio-loader, bao1x-mlkem-bio, bao1x-p256-bio, bao1x-zkne-sym; Os: bao-server, bao-sim-host, bao-tcp-fast, bao1x-usb-ncm, smoltcp, tls-slim",
        };
        let m = ServerMetrics {
            uptime_ms: 999 * 86_400_000,
            active_conns: 128,
            max_conns: 128,
            handshakes_full: 9_999_999,
            handshakes_resumed: 9_999_999,
            requests_total: 99_999_999,
            heap_used_bytes: 1_641_052,
            heap_peak_bytes: 1_700_000,
            heap_limit_bytes: 1_900_000,
            ..ServerMetrics::default()
        };
        let mut hw = HwStatusInput::const_default();
        hw.build_version = Some(CFG.version);
        hw.build_config = Some(&CFG);
        hw.tcp_stack = "bao-tcp-fast";
        hw.bio_label = "BIO 3+1-core";
        hw.bio_mode = "3x P-256/ML-KEM + C3 GHASH";
        hw.pq_enabled = true;
        hw.handshakes_pq = 12_345_678;
        hw.has_src_browser = true;
        hw.die_temp_deci_c = Some(425);

        let mut cache = crate::CachedStatusSnapshots::new();
        cache.force_refresh(1_000, &m, &hw);

        // GET / still strictly fits single-MSS (<= 1,410 B)
        assert!(cache.home_http().len() <= 1410, "home={}", cache.home_http().len());

        // /status HTML, /status.json, /status.txt all fit in HTTP_SCRATCH_LEN (3072 B)
        assert!(
            !cache.html_http().is_empty() && cache.html_http().len() <= 3072,
            "html={}",
            cache.html_http().len()
        );
        assert!(
            !cache.json_http().is_empty() && cache.json_http().len() <= 2560,
            "json={}",
            cache.json_http().len()
        );
        assert!(
            !cache.text_http().is_empty() && cache.text_http().len() <= 2048,
            "text={}",
            cache.text_http().len()
        );

        let html = core::str::from_utf8(cache.html_body()).unwrap();
        assert!(html.contains("<h2>Build</h2>"));
        assert!(html.contains("riscv32imac-unknown-none-elf"));
        assert!(html.contains("acme-prod, bio-3plus1-ghash"));
        assert!(html.contains("O3: bao-traits"));

        let v: serde_json::Value = serde_json::from_slice(cache.json_body()).unwrap();
        assert_eq!(v["build"]["target"], "riscv32imac-unknown-none-elf");
        assert_eq!(v["build"]["features"], CFG.features);
        assert_eq!(v["build"]["crate_opts"], CFG.crate_opts);

        let txt = core::str::from_utf8(cache.text_body()).unwrap();
        assert!(txt.contains("BUILD   : 0.1.0 (ed2024) | rustc 1.94.0"));
        assert!(txt.contains("FEATURES: acme-prod"));
        assert!(txt.contains("CRATE_O : O3: bao-traits"));
    }
}
