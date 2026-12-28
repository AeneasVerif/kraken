use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use bao_traits::{HttpMethod, HttpRequestView, ServerMetrics};
use bao1x_telemetry::{ChipTelemetrySnapshot, PerfDelta};
use status_page::{
    CachedStatusSnapshots, ConnInfo, HwStatusInput, handle_status_request_with_conn,
    render_home_html, render_home_html_http, render_status_html, render_status_html_http_with_conn,
    render_status_json, render_status_json_http, render_status_text, render_status_text_http,
};

struct CountingAlloc;

static COUNTING: AtomicBool = AtomicBool::new(false);
static ALLOC_CALLS: AtomicUsize = AtomicUsize::new(0);
static ALLOC_BYTES: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOC_CALLS.fetch_add(1, Ordering::Relaxed);
            ALLOC_BYTES.fetch_add(layout.size(), Ordering::Relaxed);
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;

#[test]
fn all_renderers_and_1hz_cache_perform_zero_heap_allocations() {
    let m = ServerMetrics {
        uptime_ms: 9_876_543,
        active_conns: 24,
        max_conns: 64,
        inflight_handshakes: 2,
        bio_queue_depth: 1,
        handshakes_full: 1_234,
        handshakes_resumed: 5_678,
        handshakes_shed: 0,
        handshakes_timed_out: 0,
        conns_evicted_lru: 3,
        requests_total: 42_000,
        bytes_tx_total: 123_456_789,
        heap_used_bytes: 32_768,
        heap_peak_bytes: 65_536,
        heap_limit_bytes: 262_144,
        cert_expires_unix: 1_800_000_000,
    };

    let mut hw = HwStatusInput {
        pke_x25519_us: 1_850,
        ephemeral_pool_avail: 14,
        ephemeral_pool_cap: 16,
        bio_p256_us: 4_120,
        bio_last_cycles: 2_884_000,
        ncm_frames_per_ntb_deci: 50,
        ncm_rx_ntbs: 50_000,
        ncm_tx_ntbs: 49_000,
        rx_packets: 250_000,
        tx_packets: 245_000,
        tx_kbps_1s: 355_000,
        rx_kbps_1s: 12_000,
        cert_days_remaining: Some(80),
        pq_client_hellos: 4_500,
        ..HwStatusInput::default()
    };

    let snap = ChipTelemetrySnapshot::default();
    let perf = PerfDelta {
        milli_ipc: 740,
        active_duty_permille: 250,
        ..PerfDelta::default()
    };
    let conn = ConnInfo {
        tls_version: "TLS 1.3",
        kx_group: "X25519",
        cipher: "TLS_AES_128_GCM_SHA256",
        resumed: true,
        encoding: "identity",
    };

    let mut cache = CachedStatusSnapshots::new();
    let mut scratch = [0u8; 3072];

    ALLOC_CALLS.store(0, Ordering::SeqCst);
    ALLOC_BYTES.store(0, Ordering::SeqCst);
    COUNTING.store(true, Ordering::SeqCst);

    hw.update_from_telemetry(&snap, &perf);
    let r0 = render_home_html(&m, &hw, &mut scratch);
    let r0h = render_home_html_http(&m, &hw, true, false, &mut scratch);
    let r1 = render_status_json(&m, &hw, &mut scratch);
    let r2 = render_status_json_http(&m, &hw, true, false, &mut scratch);
    let r3 = render_status_text(&m, &hw, &mut scratch);
    let r4 = render_status_text_http(&m, &hw, true, false, &mut scratch);
    let r5 = render_status_html(&m, &hw, &mut scratch);
    let r6 = render_status_html_http_with_conn(&m, &hw, Some(&conn), true, false, &mut scratch);

    let req_home = HttpRequestView {
        method: HttpMethod::Get,
        path: "/",
        accept_brotli: false,
        accept_gzip: false,
        if_none_match: None,
        keep_alive: true,
        body: &[],
    };
    let req_status = HttpRequestView {
        path: "/status",
        ..req_home
    };
    let r7a = handle_status_request_with_conn(&req_home, &m, &hw, None, &mut scratch);
    let r7b = handle_status_request_with_conn(&req_status, &m, &hw, Some(&conn), &mut scratch);
    let refreshed = cache.refresh_if_due(1_000, || (m, hw));
    let r8 = cache.serve_cached(&req_home, None, &mut scratch).is_some();
    let r9 = cache.serve_cached(&req_status, None, &mut scratch).is_some();
    let r10 = cache.serve_cached(&req_status, Some(&conn), &mut scratch).is_some();

    COUNTING.store(false, Ordering::SeqCst);

    let calls = ALLOC_CALLS.load(Ordering::SeqCst);
    let bytes = ALLOC_BYTES.load(Ordering::SeqCst);

    assert!(r0.is_ok());
    assert!(r0h.is_ok());
    assert!(r1.is_ok());
    assert!(r2.is_ok());
    assert!(r3.is_ok());
    assert!(r4.is_ok());
    assert!(r5.is_ok());
    assert!(r6.is_ok());
    assert!(r7a.is_some());
    assert!(r7b.is_some());
    assert!(refreshed);
    assert!(r8);
    assert!(r9);
    assert!(r10);
    assert_eq!(calls, 0, "Expected 0 heap allocations, got {calls} calls ({bytes} bytes)");
    assert_eq!(bytes, 0, "Expected 0 heap bytes allocated, got {bytes}");
}
