//! Zero-alloc `GET /status.json` serializer (unified replacing `/stats`, `<= 1.6 KiB`).

use bao_traits::ServerMetrics;

use crate::buf::{BufFull, ScratchBuf};
use crate::HwStatusInput;

/// Render complete `ServerMetrics` + `HwStatusInput` as compact RFC 8259 JSON into `out`.
///
/// Performs **zero heap allocations** and returns `Err(BufFull)` without panicking
/// if `out` is too small.
#[inline]
pub fn render_status_json(
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    render_status_json_pq(metrics, hw, hw.pq_permille(metrics), out)
}

#[inline(never)]
fn push_server_metrics_json(
    w: &mut ScratchBuf<'_>,
    m: &ServerMetrics,
    leading_comma: bool,
    bio_hs_per_sec: Option<u64>,
) {
    w.push_str_u16(
        if leading_comma {
            ",\"active_conns\":"
        } else {
            "\"active_conns\":"
        },
        m.active_conns,
    );
    w.push_str_u16(",\"max_conns\":", m.max_conns);
    w.push_str_u16(",\"inflight_handshakes\":", m.inflight_handshakes);
    w.push_str_u16(",\"bio_queue_depth\":", m.bio_queue_depth);
    w.push_str_u64(",\"handshakes_full\":", m.handshakes_full);
    w.push_str_u64(",\"handshakes_resumed\":", m.handshakes_resumed);
    w.push_str_u64(",\"handshakes_shed\":", m.handshakes_shed);
    w.push_str_u64(",\"handshakes_timed_out\":", m.handshakes_timed_out);
    if let Some(rate) = bio_hs_per_sec {
        w.push_str_u64(",\"bio_handshakes_per_sec\":", rate);
    }
    w.push_str_u64(",\"conns_evicted_lru\":", m.conns_evicted_lru);
    w.push_str_u64(",\"requests_total\":", m.requests_total);
    w.push_str_u64(",\"bytes_tx_total\":", m.bytes_tx_total);
    w.push_str_u32(",\"heap_used_bytes\":", m.heap_used_bytes);
    w.push_str_u32(",\"heap_peak_bytes\":", m.heap_peak_bytes);
    w.push_str_u32(",\"heap_limit_bytes\":", m.heap_limit_bytes);
    w.push_str_u64(",\"cert_expires_unix\":", m.cert_expires_unix);
}

#[inline(never)]
pub(crate) fn render_status_json_pq(
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    pq_pm: u16,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    let mut w = ScratchBuf::new(out);

    w.push_str_u64("{\"uptime_ms\":", metrics.uptime_ms);

    // Server & HN defense metrics (unified superset of /stats)
    w.push_str(",\"server\":{");
    push_server_metrics_json(&mut w, metrics, false, None);

    // CPU & Clocks (22nm RISC-V SoC · RV32IMAC + Zkne · 16 KiB I$/D$)
    w.push_str_u16("},\"cpu\":{\"isa\":\"RV32IMAC + Zkne\",\"icache_kib\":16,\"dcache_kib\":", hw.dcache_kib);
    w.push_str_u16(",\"fclk_mhz\":", hw.fclk_mhz);
    w.push_str_u16(",\"aclk_mhz\":", hw.aclk_mhz);
    w.push_str_u16(",\"milli_ipc\":", hw.milli_ipc);
    w.push_str_u16(",\"cpu_busy_permille\":", hw.cpu_busy_permille);
    w.push_str_json(",\"stepping\":", hw.stepping);
    push_opt(&mut w, ",\"build_version\":", hw.build_version, |w, v| w.push_str_json("", v));

    // Power, Thermal & Watchdog
    push_opt(
        &mut w,
        "},\"env\":{\"process\":\"22nm\",\"nvm\":\"RRAM\",\"die_temp_deci_c\":",
        hw.die_temp_deci_c,
        |w, v| w.push_i16(v),
    );
    push_opt(&mut w, ",\"vdd85_target_mv\":", hw.vdd85_target_mv, |w, v| w.push_u16(v));
    w.push_str(if hw.pmu_brownout_ok {
        ",\"pmu_brownout_ok\":true"
    } else {
        ",\"pmu_brownout_ok\":false"
    });
    w.push_str_u32(",\"wdt_remaining_ms\":", hw.wdt_remaining_ms);
    w.push_str_json(",\"reset_reason\":", hw.reset_reason);

    // Crypto Engine (Locked Split: SCE PKE X25519 + BIO 4-core P-256 Sign)
    w.push_str_u32("},\"crypto\":{\"pke_x25519_us\":", hw.pke_x25519_us);
    w.push_str_u16(",\"ephemeral_pool_avail\":", hw.ephemeral_pool_avail);
    w.push_str_u16(",\"ephemeral_pool_cap\":", hw.ephemeral_pool_cap);
    w.push_str_json(",\"bio_mode\":", hw.bio_mode);
    w.push_str_u32(",\"bio_p256_us\":", hw.bio_p256_us);
    w.push_str_u32(",\"bio_last_cycles\":", hw.bio_last_cycles);
    w.push_str_u16(",\"bio_cores_active_mask\":", u16::from(hw.bio_cores_active_mask));

    // USB-HS / bao0 CDC-NCM Network
    w.push_str_json("},\"net\":{\"transport\":", hw.transport_name);
    w.push_str_u16(",\"usb_speed_mbps\":", hw.usb_speed_mbps);
    w.push_str_u16(",\"ncm_frames_per_ntb_deci\":", hw.ncm_frames_per_ntb_deci);
    w.push_str_u64(",\"ncm_rx_ntbs\":", hw.ncm_rx_ntbs);
    w.push_str_u64(",\"ncm_tx_ntbs\":", hw.ncm_tx_ntbs);
    w.push_str_u64(",\"rx_packets\":", hw.rx_packets);
    w.push_str_u64(",\"tx_packets\":", hw.tx_packets);
    w.push_str_u32(",\"tx_kbps_1s\":", hw.tx_kbps_1s);
    w.push_str_u32(",\"rx_kbps_1s\":", hw.rx_kbps_1s);

    // TLS 1.3 / ACME / PQ X25519MLKEM768 telemetry
    w.push_str_json("},\"tls\":{\"cipher\":", hw.tls_cipher);
    w.push_str_json(",\"cert_source\":", hw.cert_source);
    push_opt(&mut w, ",\"cert_days_remaining\":", hw.cert_days_remaining, |w, v| w.push_u16(v));
    w.push_str_u64(",\"pq_client_hellos\":", hw.pq_client_hellos);
    w.push_str_u16(",\"pq_client_hello_permille\":", pq_pm);
    if hw.pq_enabled {
        w.push_str(",\"pq_enabled\":true");
        w.push_str_u64(",\"handshakes_pq\":", hw.handshakes_pq);
    }
    w.push_byte(b'}');
    if let Some(cfg) = hw.build_config {
        w.push_str_json(",\"build\":{\"version\":", cfg.version);
        w.push_str_json(",\"rustc\":", cfg.rustc);
        w.push_str_json(",\"target\":", cfg.target);
        w.push_str_json(",\"profile\":", cfg.profile);
        w.push_str_json(",\"features\":", cfg.features);
        w.push_str_json(",\"target_features\":", cfg.target_features);
        w.push_str_json(",\"codegen_flags\":", cfg.codegen_flags);
        w.push_str_json(",\"crate_opts\":", cfg.crate_opts);
        w.push_byte(b'}');
    }
    w.push_byte(b'}');

    w.finish()
}

/// Render compact `/stats` JSON (matching `BaoHttpApp` `/stats` schema) into `out`.
///
/// Performs **zero heap allocations**, uses fast base-100 32-bit decimal formatting,
/// and returns `Err(BufFull)` without panicking if `out` is too small.
#[inline]
pub fn render_stats_json(
    metrics: &ServerMetrics,
    boot_diag: &str,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    render_stats_json_inner(metrics, boot_diag, None, out)
}

/// Render compact `/stats` JSON including live `X25519MLKEM768` (`0x11EC`) PQ handshake count.
#[inline]
pub fn render_stats_json_with_pq(
    metrics: &ServerMetrics,
    boot_diag: &str,
    handshakes_pq: u64,
    pq_enabled: bool,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    render_stats_json_inner(metrics, boot_diag, Some((handshakes_pq, pq_enabled)), out)
}

#[inline(never)]
fn render_stats_json_inner(
    metrics: &ServerMetrics,
    boot_diag: &str,
    pq: Option<(u64, bool)>,
    out: &mut [u8],
) -> Result<usize, BufFull> {
    let bio_hs_per_sec = compute_bio_hs_per_sec(metrics.handshakes_full, metrics.uptime_ms);

    let mut w = ScratchBuf::new(out);
    w.push_str_u64("{\"uptime_ms\":", metrics.uptime_ms);
    push_server_metrics_json(&mut w, metrics, true, Some(bio_hs_per_sec));
    if let Some((handshakes_pq, pq_enabled)) = pq {
        w.push_str_u64(",\"handshakes_pq\":", handshakes_pq);
        w.push_str(if pq_enabled {
            ",\"pq_enabled\":true"
        } else {
            ",\"pq_enabled\":false"
        });
    }
    w.push_str_json(",\"boot_diag\":", boot_diag);
    w.push_byte(b'}');
    w.finish()
}

#[inline]
fn compute_bio_hs_per_sec(handshakes_full: u64, uptime_ms: u64) -> u64 {
    if uptime_ms == 0 || handshakes_full == 0 {
        return 0;
    }
    let scaled = handshakes_full.saturating_mul(1000);
    if scaled <= u64::from(u32::MAX) && uptime_ms <= u64::from(u32::MAX) {
        u64::from((scaled as u32) / (uptime_ms as u32))
    } else {
        scaled / uptime_ms
    }
}

#[inline]
fn push_opt<'a, T>(w: &mut ScratchBuf<'a>, prefix: &str, val: Option<T>, f: fn(&mut ScratchBuf<'a>, T)) {
    w.push_str(prefix);
    match val {
        Some(v) => f(w, v),
        None => w.push_str("null"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn render_stats_json_valid_and_escapes_boot_diag() {
        let m = ServerMetrics {
            uptime_ms: 12_500,
            active_conns: 18,
            max_conns: 64,
            inflight_handshakes: 3,
            bio_queue_depth: 1,
            handshakes_full: 500,
            handshakes_resumed: 1_500,
            handshakes_shed: 2,
            handshakes_timed_out: 1,
            conns_evicted_lru: 4,
            requests_total: 42_000,
            bytes_tx_total: 12_345_678_901,
            heap_used_bytes: 49_152,
            heap_peak_bytes: 81_920,
            heap_limit_bytes: 262_144,
            cert_expires_unix: 1_800_000_000,
        };
        let mut buf = [0u8; 768];
        let n = render_stats_json(&m, "boot \"ok\"\n", &mut buf).expect("stats json fits");
        let v: serde_json::Value = serde_json::from_slice(&buf[..n]).expect("valid JSON");
        assert_eq!(v["uptime_ms"], 12_500);
        assert_eq!(v["active_conns"], 18);
        assert_eq!(v["bio_handshakes_per_sec"], 40);
        assert_eq!(v["bytes_tx_total"], 12_345_678_901u64);
        assert_eq!(v["boot_diag"], "boot \"ok\"\n");

        // Exact-fit and BufFull boundary check
        assert_eq!(render_stats_json(&m, "boot \"ok\"\n", &mut buf[..n - 1]), Err(BufFull));
    }

    #[test]
    fn render_stats_json_max_values_fit_within_768_bytes() {
        let m = ServerMetrics {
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
        };
        let mut buf = [0u8; 768];
        let n = render_stats_json(&m, "0123456789abcdef0123456789abcdef", &mut buf)
            .expect("worst-case /stats JSON fits in 768 B");
        assert!(n <= 640, "worst-case /stats JSON unexpectedly large: {n} B");
        let v: serde_json::Value = serde_json::from_slice(&buf[..n]).expect("valid max JSON");
        assert_eq!(v["uptime_ms"], u64::MAX);
        assert_eq!(v["bio_handshakes_per_sec"], 1);
    }
}
