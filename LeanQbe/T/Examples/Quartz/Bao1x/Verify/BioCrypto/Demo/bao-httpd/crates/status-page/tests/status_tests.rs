use bao_traits::{HttpMethod, HttpRequestView, ResponseBody, ServerMetrics};
use bao1x_telemetry::{
    BioStatusSnapshot, ChipTelemetrySnapshot, ClockSnapshot, CpuIdSnapshot, PerfDelta,
    PowerThermalSnapshot, SiliconStepping, UsbStatusSnapshot, WatchdogResetSnapshot,
};
use serde_json::Value;
use status_page::{
    BufFull, CachedStatusSnapshots, ConnInfo, HwStatusInput, handle_status_request,
    handle_status_request_with_conn, pq_permille, render_home_html, render_home_html_http,
    render_status_html, render_status_html_http, render_status_html_http_with_conn,
    render_status_html_with_conn, render_status_json, render_status_json_http, render_status_text,
    render_status_text_http, render_status_text_with_conn,
};

const DEMO_NOTICE: &str = "Bao1x tech demo — not for production use";

fn sample_metrics() -> ServerMetrics {
    ServerMetrics {
        uptime_ms: 12_345_678,
        active_conns: 18,
        max_conns: 64,
        inflight_handshakes: 4,
        bio_queue_depth: 2,
        handshakes_full: 4_200,
        handshakes_resumed: 5_800,
        handshakes_shed: 2,
        handshakes_timed_out: 1,
        conns_evicted_lru: 7,
        requests_total: 125_432,
        bytes_tx_total: 987_654_321,
        heap_used_bytes: 49_152,
        heap_peak_bytes: 81_920,
        heap_limit_bytes: 262_144,
        cert_expires_unix: 1_800_000_000,
    }
}

fn sample_hw() -> HwStatusInput {
    HwStatusInput {
        fclk_mhz: 700,
        aclk_mhz: 350,
        milli_ipc: 740,
        cpu_busy_permille: 385,
        dcache_kib: 16,
        stepping: "A1",
        build_version: Some("0.2.0"),
        die_temp_deci_c: Some(425),
        vdd85_target_mv: Some(813),
        pmu_brownout_ok: true,
        wdt_remaining_ms: 12_500,
        reset_reason: "POR",
        pke_x25519_us: 1_850,
        ephemeral_pool_avail: 14,
        ephemeral_pool_cap: 16,
        bio_mode: "BIO P-256 Sign",
        bio_p256_us: 4_120,
        bio_last_cycles: 2_884_000,
        bio_cores_active_mask: 0b0101,
        transport_name: "bao0 CDC-NCM",
        usb_speed_mbps: 480,
        ncm_frames_per_ntb_deci: 50,
        ncm_rx_ntbs: 182_469,
        ncm_tx_ntbs: 180_246,
        rx_packets: 912_345,
        tx_packets: 901_234,
        tx_kbps_1s: 355_000,
        rx_kbps_1s: 42_100,
        tls_cipher: "TLS_AES_128_GCM_SHA256",
        cert_source: "Let's Encrypt",
        cert_days_remaining: Some(74),
        pq_client_hellos: 6_420,
        has_src_browser: false,
        ..HwStatusInput::const_default()
    }
}

fn sample_conn() -> ConnInfo<'static> {
    ConnInfo {
        tls_version: "TLS 1.3",
        kx_group: "X25519",
        cipher: "TLS_AES_128_GCM_SHA256",
        resumed: false,
        encoding: "identity",
    }
}

fn max_metrics() -> ServerMetrics {
    ServerMetrics {
        uptime_ms: u64::MAX,
        active_conns: u16::MAX,
        max_conns: u16::MAX,
        inflight_handshakes: u16::MAX,
        bio_queue_depth: u16::MAX,
        handshakes_full: u64::MAX,
        handshakes_resumed: u64::MAX,
        handshakes_shed: u64::MAX,
        handshakes_timed_out: u64::MAX,
        conns_evicted_lru: u64::MAX,
        requests_total: u64::MAX,
        bytes_tx_total: u64::MAX,
        heap_used_bytes: u32::MAX,
        heap_peak_bytes: u32::MAX,
        heap_limit_bytes: u32::MAX,
        cert_expires_unix: u64::MAX,
    }
}

fn max_hw() -> HwStatusInput {
    HwStatusInput {
        fclk_mhz: u16::MAX,
        aclk_mhz: u16::MAX,
        milli_ipc: u16::MAX,
        cpu_busy_permille: u16::MAX,
        dcache_kib: u16::MAX,
        stepping: "A1-MAX",
        build_version: Some("9.9.9-abcdef01"),
        die_temp_deci_c: Some(i16::MIN),
        vdd85_target_mv: Some(u16::MAX),
        pmu_brownout_ok: false,
        wdt_remaining_ms: u32::MAX,
        reset_reason: "WDT",
        pke_x25519_us: u32::MAX,
        ephemeral_pool_avail: u16::MAX,
        ephemeral_pool_cap: u16::MAX,
        bio_mode: "BIO P-256 Sign",
        bio_p256_us: u32::MAX,
        bio_last_cycles: u32::MAX,
        bio_cores_active_mask: 0x0f,
        transport_name: "bao0 CDC-NCM",
        usb_speed_mbps: u16::MAX,
        ncm_frames_per_ntb_deci: u16::MAX,
        ncm_rx_ntbs: u64::MAX,
        ncm_tx_ntbs: u64::MAX,
        rx_packets: u64::MAX,
        tx_packets: u64::MAX,
        tx_kbps_1s: u32::MAX,
        rx_kbps_1s: u32::MAX,
        tls_cipher: "TLS_AES_128_GCM_SHA256",
        cert_source: "Let's Encrypt",
        cert_days_remaining: Some(u16::MAX),
        pq_client_hellos: u64::MAX,
        has_src_browser: true,
        ..HwStatusInput::const_default()
    }
}

#[test]
fn home_html_accurate_minimal_and_fits_single_tcp_packet() {
    let m = sample_metrics();
    let hw = sample_hw();
    let mut buf = [0u8; 2048];

    let body_len = render_home_html(&m, &hw, &mut buf).expect("render home html");
    let html = std::str::from_utf8(&buf[..body_len]).expect("UTF-8 home HTML");

    assert!(!html.contains("<svg"), "must contain zero SVG");
    assert!(!html.contains("<script"), "must contain zero JS");
    assert!(!html.contains("FD-SOI"), "must not claim FD-SOI");

    // Balanced tags
    for tag in ["style", "h1", "p", "code", "b", "a"] {
        let open = html.matches(&format!("<{tag}>")).count()
            + html.matches(&format!("<{tag} ")).count();
        let close = html.matches(&format!("</{tag}>")).count();
        assert_eq!(open, close, "unbalanced <{tag}>: open={open}, close={close}");
    }

    // Accurate Baochip-1x architecture & crypto split
    assert!(html.contains("#![no_std]"));
    assert!(html.contains("22nm RISC-V SoC"));
    assert!(!html.contains("TSMC"));
    assert!(!html.contains("CrossBar"));
    assert!(html.contains("350 MHz VexRiscv RV32IMAC+Zkne"));
    assert!(html.contains("16 KiB I$/D$"));
    assert!(html.contains("4x 700 MHz BIO PicoRV32"));
    assert!(html.contains("2 MiB SRAM, 4 MiB RRAM"));
    assert!(html.contains("USB-HS CDC-NCM"));
    assert!(html.contains("smoltcp"));
    assert!(html.contains("tls-slim TLS 1.3 (144 B/conn, TLS_AES_128_GCM_SHA256)"));
    assert!(html.contains("Let's Encrypt ACME v2 (TLS-ALPN-01)"));
    assert!(html.contains("SCE PKE X25519"));
    assert!(html.contains("4x BIO open-RTL CT ECDSA P-256"));
    assert!(html.contains("Vex Zkne AES-128-CTR + CT GHASH + SCE TRNG"));

    // Live interspersed telemetry
    assert!(html.contains("18/64 conns"));
    assert!(html.contains("4200 full/5800 res"));
    assert!(html.contains("125432 reqs"));
    assert!(html.contains("48.0 KiB/256.0 KiB"));
    assert!(html.contains("PKE X25519 1850 us"));
    assert!(html.contains("BIO P-256 4120 us"));
    assert!(html.contains("700/350 MHz"));
    assert!(html.contains("42.5 °C"));
    assert!(html.contains("PQ ClientHellos 64.2%"));
    assert!(html.contains("href=\"/status\""));
    assert!(!html.contains("href=\"/status.json\""));
    assert!(html.contains("href=\"/status.txt\""));
    assert!(html.contains(DEMO_NOTICE));

    // Complete HTTP/1.1 response <= 1,410 B so HTTP + 22 B TLS + 24 B close_notify <= 1,456 B <= 1,460 B (1 TCP MSS!)
    let http_len = render_home_html_http(&m, &hw, true, false, &mut buf).expect("render home http");
    assert!(
        http_len <= 1410,
        "GET / complete HTTP/1.1 response ({http_len} B) exceeds 1,410 B single-MSS TLS budget"
    );
    assert!(http_len + 22 + 24 <= 1460);
    verify_http_200(&buf[..http_len], "text/html; charset=utf-8", true);
    let hdr_str = std::str::from_utf8(&buf[..http_len]).unwrap();
    assert!(hdr_str.contains("X-Content-Type-Options: nosniff\r\n"));
    assert!(hdr_str.contains("X-Frame-Options: DENY\r\n"));
    assert!(hdr_str.contains("Referrer-Policy: no-referrer\r\n"));
    assert!(hdr_str.contains("Strict-Transport-Security: max-age=31536000\r\n"));
    assert!(hdr_str.contains("Content-Security-Policy: "));

    // Works cleanly when die_temp_deci_c is None
    let mut hw_notemp = hw;
    hw_notemp.die_temp_deci_c = None;
    let n2 = render_home_html(&m, &hw_notemp, &mut buf).unwrap();
    assert!(!std::str::from_utf8(&buf[..n2]).unwrap().contains("°C"));

    // With `has_src_browser = true`, complete HTTP/1.1 response MUST STILL be <= 1,410 B (1 TCP MSS!)
    let mut hw_src = hw;
    hw_src.has_src_browser = true;
    let n_src = render_home_html_http(&m, &hw_src, true, false, &mut buf).unwrap();
    assert!(
        n_src <= 1410,
        "GET / with /src/ ({n_src} B) exceeds 1,410 B single-MSS TLS budget"
    );
    assert!(n_src + 22 + 24 <= 1460);
    assert!(std::str::from_utf8(&buf[..n_src]).unwrap().contains("href=\"/src/\""));

    // High-counter production telemetry with `has_src_browser = true` also stays <= 1,410 B (1 TCP MSS!)
    let high_m = ServerMetrics {
        uptime_ms: 999 * 86_400_000 + 23 * 3_600_000,
        active_conns: 128,
        max_conns: 128,
        handshakes_full: 9_999_999,
        handshakes_resumed: 9_999_999,
        requests_total: 99_999_999,
        heap_used_bytes: 1_258_291,
        heap_limit_bytes: 1_887_436,
        ..m
    };
    let n_high = render_home_html_http(&high_m, &hw_src, true, false, &mut buf).unwrap();
    assert!(
        n_high <= 1410,
        "GET / high-counter + /src/ ({n_high} B) exceeds 1,410 B single-MSS TLS budget"
    );
    assert!(n_high + 22 + 24 <= 1460);
}

#[test]
fn status_json_valid_and_within_1_6kib() {
    let m = sample_metrics();
    let hw = sample_hw();
    let mut buf = [0u8; 2048];

    let n = render_status_json(&m, &hw, &mut buf).expect("render sample json");
    let n_http = render_status_json_http(&m, &hw, true, false, &mut buf).expect("render json http");
    assert!(n <= 1638, "JSON body size {n} exceeds 1.6 KiB");
    assert!(n_http <= 1638, "JSON HTTP size {n_http} exceeds 1.6 KiB");
    verify_http_200(&buf[..n_http], "application/json", true);

    let n = render_status_json(&m, &hw, &mut buf).unwrap();
    let v: Value = serde_json::from_slice(&buf[..n]).expect("valid JSON");
    assert_eq!(v["uptime_ms"], 12_345_678);
    assert_eq!(v["server"]["active_conns"], 18);
    assert_eq!(v["server"]["max_conns"], 64);
    assert_eq!(v["server"]["requests_total"], 125_432);
    assert_eq!(v["cpu"]["isa"], "RV32IMAC + Zkne");
    assert_eq!(v["cpu"]["icache_kib"], 16);
    assert_eq!(v["cpu"]["dcache_kib"], 16);
    assert_eq!(v["cpu"]["fclk_mhz"], 700);
    assert_eq!(v["cpu"]["aclk_mhz"], 350);
    assert_eq!(v["cpu"]["milli_ipc"], 740);
    assert_eq!(v["cpu"]["cpu_busy_permille"], 385);
    assert_eq!(v["cpu"]["stepping"], "A1");
    assert_eq!(v["cpu"]["build_version"], "0.2.0");
    assert_eq!(v["env"]["process"], "22nm");
    assert_eq!(v["env"]["nvm"], "RRAM");
    assert_eq!(v["env"]["die_temp_deci_c"], 425);
    assert_eq!(v["env"]["vdd85_target_mv"], 813);
    assert_eq!(v["env"]["pmu_brownout_ok"], true);
    assert_eq!(v["env"]["wdt_remaining_ms"], 12_500);
    assert_eq!(v["env"]["reset_reason"], "POR");
    assert_eq!(v["crypto"]["pke_x25519_us"], 1_850);
    assert_eq!(v["crypto"]["ephemeral_pool_avail"], 14);
    assert_eq!(v["crypto"]["ephemeral_pool_cap"], 16);
    assert_eq!(v["crypto"]["bio_mode"], "BIO P-256 Sign");
    assert_eq!(v["crypto"]["bio_p256_us"], 4_120);
    assert_eq!(v["crypto"]["bio_last_cycles"], 2_884_000);
    assert_eq!(v["crypto"]["bio_cores_active_mask"], 5);
    assert_eq!(v["net"]["transport"], "bao0 CDC-NCM");
    assert_eq!(v["net"]["usb_speed_mbps"], 480);
    assert_eq!(v["net"]["ncm_frames_per_ntb_deci"], 50);
    assert_eq!(v["net"]["ncm_rx_ntbs"], 182_469);
    assert_eq!(v["net"]["ncm_tx_ntbs"], 180_246);
    assert_eq!(v["tls"]["cipher"], "TLS_AES_128_GCM_SHA256");
    assert_eq!(v["tls"]["cert_source"], "Let's Encrypt");
    assert_eq!(v["tls"]["cert_days_remaining"], 74);
    assert_eq!(v["tls"]["pq_client_hellos"], 6_420);
    assert_eq!(v["tls"]["pq_client_hello_permille"], 642);

    // Worst-case max values still fit in <= 2 KiB and parse cleanly
    let n_max = render_status_json(&max_metrics(), &max_hw(), &mut buf).expect("render max json");
    assert!(n_max <= 2048, "Worst-case JSON size {n_max} exceeds 2 KiB");
    let v_max: Value = serde_json::from_slice(&buf[..n_max]).expect("valid max JSON");
    assert_eq!(v_max["env"]["die_temp_deci_c"], i16::MIN);
    assert_eq!(v_max["env"]["pmu_brownout_ok"], false);
    assert_eq!(v_max["tls"]["pq_client_hello_permille"], 1000);
}

#[test]
fn status_json_none_options_and_hostile_strings() {
    let m = ServerMetrics::default();
    let hw = HwStatusInput {
        stepping: "A0\"\\<\n\t\x01",
        build_version: None,
        die_temp_deci_c: None,
        vdd85_target_mv: None,
        cert_days_remaining: None,
        bio_mode: "BIO \"quoted\" \r\n\x08\x0c",
        ..HwStatusInput::default()
    };

    let mut buf = [0u8; 2048];
    let n = render_status_json(&m, &hw, &mut buf).expect("render escaped json");
    let v: Value = serde_json::from_slice(&buf[..n]).expect("hostile strings produce valid JSON");
    assert!(v["cpu"]["build_version"].is_null());
    assert!(v["env"]["die_temp_deci_c"].is_null());
    assert!(v["env"]["vdd85_target_mv"].is_null());
    assert!(v["tls"]["cert_days_remaining"].is_null());
    assert_eq!(v["cpu"]["stepping"], "A0\"\\<\n\t\x01");
    assert_eq!(v["crypto"]["bio_mode"], "BIO \"quoted\" \r\n\x08\x0c");
}

#[test]
fn status_html_strictly_minimal_semantic_and_under_2kib() {
    let m = sample_metrics();
    let hw = sample_hw();
    let conn = sample_conn();
    let mut buf = [0u8; 3072];

    let n = render_status_html(&m, &hw, &mut buf).expect("render html");
    let html = std::str::from_utf8(&buf[..n]).expect("UTF-8 HTML");

    // Strictly plain semantic HTML: ZERO CSS, ZERO SVG, ZERO JS!
    assert!(!html.contains("<style"), "must contain zero CSS");
    assert!(!html.contains("<svg"), "must contain zero SVG");
    assert!(!html.contains("<script"), "must contain zero JS");
    assert!(!html.contains("FD-SOI"), "must not claim FD-SOI");

    // Balanced semantic tags
    assert!(html.starts_with("<!doctype html><meta charset=\"utf-8\"><title>Baochip-1x Status</title>"));
    for tag in ["h1", "h2", "table", "tr", "th", "td", "p", "a"] {
        let open = html.matches(&format!("<{tag}>")).count()
            + html.matches(&format!("<{tag} ")).count();
        let close = html.matches(&format!("</{tag}>")).count();
        assert_eq!(open, close, "unbalanced <{tag}>: open={open}, close={close}");
    }

    // Verified hardware accuracy strings
    assert!(html.contains("22nm RISC-V SoC"));
    assert!(html.contains("RRAM"));
    assert!(!html.contains("TSMC"));
    assert!(!html.contains("CrossBar"));
    assert!(html.contains("RV32IMAC + Zkne · 16 KiB I$/D$"));
    assert!(html.contains("700/350 MHz (BIO/Vex)"));
    assert!(html.contains("0.740 · 38.5%"));
    assert!(html.contains("PKE X25519"));
    assert!(html.contains("1850 us · pool 14/16"));
    assert!(html.contains("BIO 4-core P-256"));
    assert!(html.contains("BIO P-256 Sign · 4120 us (2884000 cyc) · C0 C2"));
    assert!(html.contains("bao0 CDC-NCM (480 Mbps)"));
    assert!(html.contains("5.0 frm/NTB"));
    assert!(html.contains("X25519MLKEM768 · 64.2% (6420)"));
    assert!(html.contains("42.5 °C · VDD85 813 mV · BOD OK"));
    assert!(html.contains(DEMO_NOTICE));
    assert!(!html.contains("Your connection:"));

    // Complete HTTP/1.1 response <= 2.0 KiB (2048 B), BOTH with and without ConnInfo!
    let nh_http = render_status_html_http(&m, &hw, true, false, &mut buf).unwrap();
    assert!(nh_http <= 2048, "GET /status HTTP ({nh_http} B) exceeds 2.0 KiB");
    verify_http_200(&buf[..nh_http], "text/html; charset=utf-8", true);

    let nc_http = render_status_html_http_with_conn(&m, &hw, Some(&conn), true, false, &mut buf).unwrap();
    assert!(nc_http <= 2048, "GET /status + ConnInfo HTTP ({nc_http} B) exceeds 2.0 KiB");
    let html_c = std::str::from_utf8(&buf[..nc_http]).unwrap();
    assert!(html_c.contains("<p>Your connection: TLS 1.3 · X25519 · TLS_AES_128_GCM_SHA256 · full · identity</p>"));

    // XSS escaping check (both HwStatusInput and ConnInfo)
    let mut hostile = sample_hw();
    hostile.stepping = "<script>alert(1)</script>";
    let hostile_conn = ConnInfo {
        kx_group: "<img src=x onerror=alert(1)>",
        ..conn
    };
    let nh = render_status_html_with_conn(&m, &hostile, Some(&hostile_conn), &mut buf).unwrap();
    let hhtml = std::str::from_utf8(&buf[..nh]).unwrap();
    assert!(!hhtml.contains("<script>"));
    assert!(!hhtml.contains("<img "));
    assert!(hhtml.contains("&lt;script&gt;alert(1)&lt;/script&gt;"));
    assert!(hhtml.contains("&lt;img src=x onerror=alert(1)&gt;"));
}

#[test]
fn status_text_clean_and_within_1_2kib() {
    let m = sample_metrics();
    let hw = sample_hw();
    let conn = sample_conn();
    let mut buf = [0u8; 2048];

    let n = render_status_text(&m, &hw, &mut buf).expect("render text");
    assert!(n <= 1228, "Text body {n} exceeds 1.2 KiB");
    let txt = std::str::from_utf8(&buf[..n]).expect("valid UTF-8 text");
    assert!(txt.contains("22nm RISC-V SoC · RRAM"));
    assert!(!txt.contains("TSMC"));
    assert!(!txt.contains("CrossBar"));
    assert!(txt.contains("RV32IMAC + Zkne · 16 KiB I$/D$"));
    assert!(txt.contains("700/350 MHz"));
    assert!(txt.contains("PKE X25519 1850 us (pool 14/16)"));
    assert!(txt.contains("| BIO P-256 Sign 4120 us (2884000 cyc, C0 C2)"));
    assert!(!txt.contains("BIO BIO"), "must not duplicate BIO prefix");
    assert!(txt.contains("5.0 frm/NTB"));
    assert!(txt.contains("PQ X25519MLKEM768 64.2% (6420)"));
    assert!(txt.contains("VDD85 813 mV | BOD OK"));
    assert!(txt.contains(DEMO_NOTICE));

    let n_http = render_status_text_http(&m, &hw, true, false, &mut buf).unwrap();
    assert!(n_http <= 1228, "Text HTTP response {n_http} exceeds 1.2 KiB");
    verify_http_200(&buf[..n_http], "text/plain; charset=utf-8", true);

    let nc = render_status_text_with_conn(&m, &hw, Some(&conn), &mut buf).unwrap();
    let txt_c = std::str::from_utf8(&buf[..nc]).unwrap();
    assert!(txt_c.contains("CONN    : TLS 1.3 | X25519 | TLS_AES_128_GCM_SHA256 | full | identity\n"));
}

#[test]
fn update_from_telemetry_maps_bao1x_snapshot_cleanly() {
    let snap = ChipTelemetrySnapshot {
        uptime_ms: 99_000,
        mcycle: 350_000_000,
        minstret: 259_000_000,
        cpu: CpuIdSnapshot {
            dcache_info: 0x0200_1000, // 4096 B/way * 4 = 16 KiB
        },
        clocks: ClockSnapshot {
            fclk_mhz: 700,
            aclk_khz: 350_000,
            ..ClockSnapshot::default()
        },
        power: PowerThermalSnapshot {
            pmu_ready_mask: 0x1F,
            pmu_fault_mask: 0x00,
            vdd85d_target_mv: 813,
        },
        wdt: WatchdogResetSnapshot {
            wdt_remaining_ms: 18_400,
            reset_reason_bits: 1 << 8, // POR
            ..WatchdogResetSnapshot::default()
        },
        bio: BioStatusSnapshot {
            clock_enabled: true,
            cores_enabled_mask: 0b1010,
            ..BioStatusSnapshot::default()
        },
        usb: UsbStatusSnapshot {
            clock_enabled: true,
            portsc: (3 << 10) | (1 << 3) | (1 << 0), // HS 480 Mbps
            ..UsbStatusSnapshot::default()
        },
        stepping: SiliconStepping::A1,
    };

    let perf = PerfDelta {
        milli_ipc: 740,
        active_duty_permille: 215,
        ..PerfDelta::default()
    };

    let mut hw = HwStatusInput {
        pke_x25519_us: 1_900,
        pq_client_hellos: 777,
        ..HwStatusInput::default()
    };
    hw.update_from_telemetry(&snap, &perf);

    assert_eq!(hw.fclk_mhz, 700);
    assert_eq!(hw.aclk_mhz, 350);
    assert_eq!(hw.milli_ipc, 740);
    assert_eq!(hw.cpu_busy_permille, 215);
    assert_eq!(hw.dcache_kib, 16);
    assert_eq!(hw.stepping, "A1");
    assert_eq!(hw.die_temp_deci_c, None);
    assert_eq!(hw.vdd85_target_mv, Some(813));
    assert!(hw.pmu_brownout_ok);
    assert_eq!(hw.wdt_remaining_ms, 18_400);
    assert_eq!(hw.reset_reason, "POR");
    assert_eq!(hw.bio_cores_active_mask, 0b1010);
    assert_eq!(hw.usb_speed_mbps, 480);
    // Preserves software/driver fields
    assert_eq!(hw.pke_x25519_us, 1_900);
    assert_eq!(hw.pq_client_hellos, 777);

    // Verify brownout fault detection
    let mut fault_snap = snap;
    fault_snap.power.pmu_fault_mask = 0x02;
    fault_snap.wdt.reset_reason_bits = 1 << 1; // WDT
    hw.update_from_telemetry(&fault_snap, &perf);
    assert!(!hw.pmu_brownout_ok);
    assert_eq!(hw.reset_reason, "WDT");
}

#[test]
fn cached_status_snapshots_1hz_rate_limit_and_zero_copy_serve() {
    let mut cache = CachedStatusSnapshots::new();
    let m = sample_metrics();
    let hw = sample_hw();
    let conn = sample_conn();

    let mut sample_calls = 0usize;
    // Simulate 1,000 req/s over 2.5 seconds (2,500 calls at 1 ms spacing)
    for ms in 0..2_500u64 {
        cache.refresh_if_due(ms, || {
            sample_calls += 1;
            let mut m2 = m;
            m2.uptime_ms = ms;
            (m2, hw)
        });
    }
    assert_eq!(sample_calls, 3, "1 Hz cache must sample at t=0, 1000, 2000 only");
    assert_eq!(cache.refresh_count(), 3);
    assert_eq!(cache.last_refresh_ms(), 2_000);

    // Verify zero-copy Prebaked serving from 1 Hz cache for ALL 4 routes
    let mut scratch = [0u8; 3072];
    let req_home = HttpRequestView {
        method: HttpMethod::Get,
        path: "/",
        accept_brotli: false,
        accept_gzip: false,
        if_none_match: None,
        keep_alive: true,
        body: &[],
    };
    match cache.serve_cached(&req_home, None, &mut scratch).unwrap() {
        ResponseBody::Prebaked(raw) => {
            assert_eq!(raw, cache.home_http());
            verify_http_200(raw, "text/html; charset=utf-8", true);
            assert!(std::str::from_utf8(raw).unwrap().contains(DEMO_NOTICE));
        }
        _ => {
            panic!("expected zero-copy Prebaked for cached /")
        }
    }

    let req_json = HttpRequestView {
        path: "/status.json",
        ..req_home
    };
    match cache.serve_cached(&req_json, None, &mut scratch).unwrap() {
        ResponseBody::Prebaked(raw) => {
            assert_eq!(raw, cache.json_http());
            verify_http_200(raw, "application/json", true);
        }
        _ => {
            panic!("expected zero-copy Prebaked for cached /status.json")
        }
    }

    let req_html = HttpRequestView {
        path: "/status",
        ..req_home
    };
    match cache.serve_cached(&req_html, None, &mut scratch).unwrap() {
        ResponseBody::Prebaked(raw) => {
            assert_eq!(raw, cache.html_http());
            verify_http_200(raw, "text/html; charset=utf-8", true);
        }
        _ => {
            panic!("expected zero-copy Prebaked for cached /status")
        }
    }

    // With per-request ConnInfo, splices "Your connection" without re-sampling hardware
    match cache.serve_cached(&req_html, Some(&conn), &mut scratch).unwrap() {
        ResponseBody::Dynamic(n) => {
            verify_http_200(&scratch[..n], "text/html; charset=utf-8", true);
            let s = std::str::from_utf8(&scratch[..n]).unwrap();
            assert!(s.contains("<p>Your connection: TLS 1.3 · X25519 · TLS_AES_128_GCM_SHA256 · full · identity</p><hr>"));
        }
        _ => {
            panic!("expected Dynamic splice for ConnInfo")
        }
    }

    // HEAD returns zero-copy headers only
    let req_head = HttpRequestView {
        method: HttpMethod::Head,
        ..req_home
    };
    match cache.serve_cached(&req_head, None, &mut scratch).unwrap() {
        ResponseBody::Prebaked(hdr) => {
            let s = std::str::from_utf8(hdr).unwrap();
            assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
            assert!(s.ends_with("\r\n\r\n"));
        }
        _ => panic!("expected Prebaked HEAD headers"),
    }

    // Connection: close rewrites header dynamically
    let req_close = HttpRequestView {
        keep_alive: false,
        ..req_json
    };
    match cache.serve_cached(&req_close, None, &mut scratch).unwrap() {
        ResponseBody::Dynamic(n) => {
            verify_http_200(&scratch[..n], "application/json", false);
        }
        _ => panic!("expected Dynamic close response"),
    }

    // POST -> 405, unknown -> None
    let req_post = HttpRequestView {
        method: HttpMethod::Post,
        ..req_home
    };
    match cache.serve_cached(&req_post, None, &mut scratch).unwrap() {
        ResponseBody::Dynamic(n) => {
            assert!(std::str::from_utf8(&scratch[..n]).unwrap().starts_with("HTTP/1.1 405"));
        }
        _ => panic!("expected 405"),
    }
    let req_other = HttpRequestView {
        path: "/other",
        ..req_home
    };
    assert!(cache.serve_cached(&req_other, None, &mut scratch).is_none());

    // Byte-for-byte parity between zero-memmove CachedSlot framing and direct render_*_http
    // across both sample (3-digit + 4-digit Content-Length) and worst-case max telemetry.
    assert_eq!(core::mem::size_of::<CachedStatusSnapshots>(), 9264);
    for (tm, thw) in [(m, hw), (max_metrics(), max_hw()), (ServerMetrics::default(), HwStatusInput::default())] {
        cache.force_refresh(5_000, &tm, &thw);
        let n = render_home_html_http(&tm, &thw, true, false, &mut scratch).unwrap();
        assert_eq!(cache.home_http(), &scratch[..n]);
        let n = render_home_html(&tm, &thw, &mut scratch).unwrap();
        assert_eq!(cache.home_body(), &scratch[..n]);

        let n = render_status_json_http(&tm, &thw, true, false, &mut scratch).unwrap();
        assert_eq!(cache.json_http(), &scratch[..n]);
        let n = render_status_json(&tm, &thw, &mut scratch).unwrap();
        assert_eq!(cache.json_body(), &scratch[..n]);

        let n = render_status_text_http(&tm, &thw, true, false, &mut scratch).unwrap();
        assert_eq!(cache.text_http(), &scratch[..n]);
        let n = render_status_text(&tm, &thw, &mut scratch).unwrap();
        assert_eq!(cache.text_body(), &scratch[..n]);

        let n = render_status_html_http(&tm, &thw, true, false, &mut scratch).unwrap();
        assert_eq!(cache.html_http(), &scratch[..n]);
        let n = render_status_html(&tm, &thw, &mut scratch).unwrap();
        assert_eq!(cache.html_body(), &scratch[..n]);
    }
}

#[test]
fn direct_http_routing_and_pq_permille_edge_cases() {
    let m = sample_metrics();
    let hw = sample_hw();
    let conn = sample_conn();
    let mut scratch = [0u8; 3072];

    let req_home = HttpRequestView {
        method: HttpMethod::Get,
        path: "/?hn=1",
        accept_brotli: false,
        accept_gzip: false,
        if_none_match: None,
        keep_alive: true,
        body: &[],
    };
    match handle_status_request(&req_home, &m, &hw, &mut scratch).unwrap() {
        ResponseBody::Dynamic(n) => {
            verify_http_200(&scratch[..n], "text/html; charset=utf-8", true);
            assert!(std::str::from_utf8(&scratch[..n]).unwrap().contains("Baochip-1x"));
        }
        _ => panic!("expected Dynamic"),
    }

    let req = HttpRequestView {
        path: "/status?v=1",
        ..req_home
    };
    match handle_status_request(&req, &m, &hw, &mut scratch).unwrap() {
        ResponseBody::Dynamic(n) => verify_http_200(&scratch[..n], "text/html; charset=utf-8", true),
        _ => panic!("expected Dynamic"),
    }
    match handle_status_request_with_conn(&req, &m, &hw, Some(&conn), &mut scratch).unwrap() {
        ResponseBody::Dynamic(n) => {
            verify_http_200(&scratch[..n], "text/html; charset=utf-8", true);
            assert!(std::str::from_utf8(&scratch[..n]).unwrap().contains("Your connection:"));
        }
        _ => panic!("expected Dynamic"),
    }

    // pq_permille overflow-safe edge cases
    assert_eq!(pq_permille(&ServerMetrics::default(), 0), 0);
    assert_eq!(pq_permille(&ServerMetrics::default(), 100), 0);
    assert_eq!(pq_permille(&m, 5_000), 500);
    assert_eq!(pq_permille(&m, 999_999), 1000);
    let huge = ServerMetrics {
        handshakes_full: u64::MAX / 2,
        handshakes_resumed: u64::MAX / 2,
        ..ServerMetrics::default()
    };
    assert_eq!(pq_permille(&huge, u64::MAX / 2), 500);
}

#[test]
fn tiny_buffer_exhaustive_fuzz_zero_panics() {
    let m = sample_metrics();
    let hw = sample_hw();
    let conn = sample_conn();
    let mut full = [0u8; 3072];

    let home_len = render_home_html(&m, &hw, &mut full).unwrap();
    let home_http_len = render_home_html_http(&m, &hw, true, false, &mut full).unwrap();
    let json_len = render_status_json(&m, &hw, &mut full).unwrap();
    let json_http_len = render_status_json_http(&m, &hw, true, false, &mut full).unwrap();
    let text_len = render_status_text(&m, &hw, &mut full).unwrap();
    let text_http_len = render_status_text_http(&m, &hw, true, false, &mut full).unwrap();
    let html_len = render_status_html(&m, &hw, &mut full).unwrap();
    let html_http_len = render_status_html_http(&m, &hw, true, false, &mut full).unwrap();
    let html_conn_len = render_status_html_http_with_conn(&m, &hw, Some(&conn), true, false, &mut full).unwrap();

    println!("=== Measured Rendered Sizes (Sample Telemetry) ===");
    println!("  /            HTML body  : {home_len} B (HTTP: {home_http_len} B)");
    println!("  /status      HTML body  : {html_len} B (HTTP: {html_http_len} B)");
    println!("  /status + ConnInfo HTTP : {html_conn_len} B");
    println!("  /status.json body       : {json_len} B (HTTP: {json_http_len} B)");
    println!("  /status.txt  body       : {text_len} B (HTTP: {text_http_len} B)");
    println!(
        "  CachedStatusSnapshots   : {} B RAM (zero heap)",
        core::mem::size_of::<CachedStatusSnapshots>()
    );

    for len in 0..home_len {
        assert_eq!(render_home_html(&m, &hw, &mut full[..len]), Err(BufFull));
    }
    assert_eq!(render_home_html(&m, &hw, &mut full[..home_len]), Ok(home_len));

    for len in 0..home_http_len {
        assert_eq!(render_home_html_http(&m, &hw, true, false, &mut full[..len]), Err(BufFull));
    }
    assert_eq!(render_home_html_http(&m, &hw, true, false, &mut full[..home_http_len]), Ok(home_http_len));

    for len in 0..json_len {
        assert_eq!(render_status_json(&m, &hw, &mut full[..len]), Err(BufFull));
    }
    assert_eq!(render_status_json(&m, &hw, &mut full[..json_len]), Ok(json_len));

    for len in 0..json_http_len {
        assert_eq!(render_status_json_http(&m, &hw, true, false, &mut full[..len]), Err(BufFull));
    }
    assert_eq!(render_status_json_http(&m, &hw, true, false, &mut full[..json_http_len]), Ok(json_http_len));

    for len in 0..text_len {
        assert_eq!(render_status_text(&m, &hw, &mut full[..len]), Err(BufFull));
    }
    assert_eq!(render_status_text(&m, &hw, &mut full[..text_len]), Ok(text_len));

    for len in 0..text_http_len {
        assert_eq!(render_status_text_http(&m, &hw, true, false, &mut full[..len]), Err(BufFull));
    }
    assert_eq!(render_status_text_http(&m, &hw, true, false, &mut full[..text_http_len]), Ok(text_http_len));

    for len in 0..html_len {
        assert_eq!(render_status_html(&m, &hw, &mut full[..len]), Err(BufFull));
    }
    assert_eq!(render_status_html(&m, &hw, &mut full[..html_len]), Ok(html_len));

    for len in 0..html_http_len {
        assert_eq!(render_status_html_http(&m, &hw, true, false, &mut full[..len]), Err(BufFull));
    }
    assert_eq!(render_status_html_http(&m, &hw, true, false, &mut full[..html_http_len]), Ok(html_http_len));

    for len in 0..html_conn_len {
        assert_eq!(
            render_status_html_http_with_conn(&m, &hw, Some(&conn), true, false, &mut full[..len]),
            Err(BufFull)
        );
    }
    assert_eq!(
        render_status_html_http_with_conn(&m, &hw, Some(&conn), true, false, &mut full[..html_conn_len]),
        Ok(html_conn_len)
    );
}

fn verify_http_200(raw: &[u8], expected_ct: &str, expect_keep_alive: bool) {
    let hdr_end = raw.windows(4).position(|w| w == b"\r\n\r\n").expect("header end");
    let hdr = std::str::from_utf8(&raw[..hdr_end]).expect("UTF-8 headers");
    let body = &raw[hdr_end + 4..];

    assert!(hdr.starts_with("HTTP/1.1 200 OK\r\n"));
    assert!(hdr.contains(&format!("Content-Type: {expected_ct}\r\n")));
    assert!(hdr.contains(&format!("Content-Length: {}\r\n", body.len())));
    assert!(hdr.contains("Cache-Control: no-store\r\n"));
    if expect_keep_alive {
        assert!(hdr.contains("Connection: keep-alive"));
    } else {
        assert!(hdr.contains("Connection: close"));
    }
}
