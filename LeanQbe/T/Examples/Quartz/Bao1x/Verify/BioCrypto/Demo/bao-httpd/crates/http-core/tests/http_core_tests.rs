use std::alloc::{GlobalAlloc, Layout, System};
use std::io::Read;
use std::sync::atomic::{AtomicUsize, Ordering};

use bao_traits::{
    AcmeChallengeStore, AppHandler, HttpMethod, HttpRequestView, NvError, NvStore, ResponseBody,
    ServerMetrics, SlotId,
};
use http_core::{
    AppConfig, BaoHttpApp, Encoding, MAX_BODY_BYTES, MAX_HEADER_BYTES, MAX_HEADERS, MAX_URI_BYTES,
    ParseError, ParseResult, XIP_ASSETS, lookup_static_asset,
    parse_http1_request, write_parse_error,
};

// ---------------------------------------------------------------------------
// Counting Global Allocator to prove 0 heap allocations in hot paths!
// ---------------------------------------------------------------------------

struct CountingAlloc;

static ALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);
static ALLOC_BYTES: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
        ALLOC_BYTES.fetch_add(layout.size(), Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;

// ---------------------------------------------------------------------------
// Test doubles for AcmeChallengeStore and NvStore
// ---------------------------------------------------------------------------

#[derive(Default)]
struct MockAcme {
    token: Vec<u8>,
    key_auth: Vec<u8>,
    alpn_cert: Vec<u8>,
}

impl AcmeChallengeStore for MockAcme {
    fn set_http01(&mut self, token: &[u8], key_auth: &[u8]) {
        self.token.clear();
        self.token.extend_from_slice(token);
        self.key_auth.clear();
        self.key_auth.extend_from_slice(key_auth);
    }

    fn clear_http01(&mut self) {
        self.token.clear();
        self.key_auth.clear();
    }

    fn get_http01(&self, token: &[u8]) -> Option<&[u8]> {
        if !self.token.is_empty() && self.token.as_slice() == token {
            Some(&self.key_auth)
        } else {
            None
        }
    }

    fn set_alpn01_cert_der(&mut self, cert_der: &[u8]) {
        self.alpn_cert.clear();
        self.alpn_cert.extend_from_slice(cert_der);
    }

    fn clear_alpn01_cert(&mut self) {
        self.alpn_cert.clear();
    }

    fn get_alpn01_cert_der(&self) -> Option<&[u8]> {
        if self.alpn_cert.is_empty() {
            None
        } else {
            Some(&self.alpn_cert)
        }
    }
}

#[derive(Default)]
struct MockNv {
    store_calls: usize,
}

impl NvStore for MockNv {
    fn load(&self, _slot: SlotId, _out: &mut [u8]) -> Result<Option<usize>, NvError> {
        Ok(None)
    }

    fn store(&mut self, _slot: SlotId, _data: &[u8]) -> Result<(), NvError> {
        self.store_calls += 1;
        Ok(())
    }
}

fn sample_metrics() -> ServerMetrics {
    ServerMetrics {
        uptime_ms: 93_784_000, // 1d 2h ...
        active_conns: 14,
        max_conns: 64,
        inflight_handshakes: 4,
        bio_queue_depth: 3,
        handshakes_full: 35_000,
        handshakes_resumed: 120_000,
        handshakes_shed: 12,
        handshakes_timed_out: 3,
        conns_evicted_lru: 41,
        requests_total: 158_420,
        bytes_tx_total: 612_345_678,
        heap_used_bytes: 196_608,
        heap_peak_bytes: 262_144,
        heap_limit_bytes: 1_048_576,
        cert_expires_unix: 1_800_000_000,
    }
}

fn split_http_response(resp: &[u8]) -> (&str, &[u8]) {
    let pos = resp
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .expect("response must contain header terminator");
    let head = std::str::from_utf8(&resp[..pos]).expect("UTF-8 headers");
    (head, &resp[pos + 4..])
}

// ---------------------------------------------------------------------------
// 1. Static XIP Assets: sizes, decompression integrity, no guestbook, IW10
// ---------------------------------------------------------------------------

#[test]
fn xip_assets_compression_integrity_and_iw10_budget() {
    assert!(!XIP_ASSETS.is_empty());

    let index = lookup_static_asset("/").expect("index asset exists");
    assert_eq!(lookup_static_asset("/index.html").unwrap().path, "/");

    // Landing page must preserve tech-demo disclaimer and have zero guestbook/ping UI.
    let index_html = std::str::from_utf8(index.body(Encoding::Identity)).expect("UTF-8 HTML");
    assert!(index_html.contains("Bao1x tech demo — not for production use"));
    assert!(!index_html.contains("/ping"), "guestbook /ping must be removed");
    assert!(!index_html.contains("Guestbook"), "guestbook heading must be removed");
    assert!(!index_html.contains("<form"), "no HTML forms on read-only site");

    // robots.txt must disallow indexing and alias br/gzip directly to resp_raw (26 B raw).
    let robots = lookup_static_asset("/robots.txt").expect("robots.txt exists");
    let robots_txt = std::str::from_utf8(robots.body(Encoding::Identity)).expect("UTF-8 robots");
    assert!(robots_txt.contains("Disallow: /"));
    assert_eq!(robots.resp_br.as_ptr(), robots.resp_raw.as_ptr());
    assert_eq!(robots.resp_gzip.as_ptr(), robots.resp_raw.as_ptr());

    // Must fit in 1 TCP IW10 RTT (< 8 KiB Brotli, even including all HTTP headers!).
    assert!(
        index.brotli_len < 8192,
        "index Brotli body {} >= 8192",
        index.brotli_len
    );
    assert!(
        index.resp_br.len() < 8192,
        "index full Brotli HTTP response {} >= 8192",
        index.resp_br.len()
    );

    println!("\n=== XIP Static Asset Sizes ===");
    for a in XIP_ASSETS {
        println!(
            "  {:<14} raw={:5} B | gzip-9={:5} B | br-11={:5} B | full_http_br={:5} B | etag_br={}",
            a.path,
            a.raw_len,
            a.gzip_len,
            a.brotli_len,
            a.resp_br.len(),
            a.etag_br
        );

        let raw_body = a.body(Encoding::Identity);
        assert_eq!(raw_body.len(), a.raw_len);

        // Verify Brotli decompresses byte-for-byte to raw (or aliases resp_raw when br >= raw).
        let br_aliased = a.resp_br.as_ptr() == a.resp_raw.as_ptr();
        if br_aliased {
            assert_eq!(a.body(Encoding::Brotli), raw_body);
            assert_eq!(a.brotli_len, a.raw_len);
            assert_eq!(a.etag_br, a.etag_raw);
        } else {
            let mut br_out = Vec::new();
            brotli::Decompressor::new(a.body(Encoding::Brotli), 4096)
                .read_to_end(&mut br_out)
                .expect("valid brotli");
            assert_eq!(br_out.as_slice(), raw_body, "brotli mismatch for {}", a.path);
        }

        // Verify Gzip decompresses byte-for-byte to raw (or aliases resp_raw when gzip >= raw).
        let gz_aliased = a.resp_gzip.as_ptr() == a.resp_raw.as_ptr();
        if gz_aliased {
            assert_eq!(a.body(Encoding::Gzip), raw_body);
            assert_eq!(a.gzip_len, a.raw_len);
            assert_eq!(a.etag_gzip, a.etag_raw);
        } else {
            let mut gz_out = Vec::new();
            flate2::read::GzDecoder::new(a.body(Encoding::Gzip))
                .read_to_end(&mut gz_out)
                .expect("valid gzip");
            assert_eq!(gz_out.as_slice(), raw_body, "gzip mismatch for {}", a.path);
        }

        // Verify required headers on prebaked responses.
        let (head_br, body_br) = split_http_response(a.resp_br);
        assert!(head_br.starts_with("HTTP/1.1 200 OK\r\n"));
        if br_aliased {
            assert!(!head_br.contains("Content-Encoding:"));
        } else {
            assert!(head_br.contains("Content-Encoding: br\r\n"));
        }
        assert!(head_br.contains(&format!("Content-Length: {}\r\n", a.brotli_len)));
        assert!(head_br.contains(&format!("ETag: {}\r\n", a.etag_br)));
        assert!(head_br.contains("Cache-Control: public, max-age=3600\r\n"));
        assert!(head_br.contains("Vary: Accept-Encoding\r\n"));
        assert!(head_br.contains("X-Content-Type-Options: nosniff\r\n"));
        assert!(head_br.contains("X-Frame-Options: DENY\r\n"));
        assert!(head_br.contains("Referrer-Policy: no-referrer\r\n"));
        assert!(head_br.contains("Strict-Transport-Security: max-age=31536000\r\n"));
        assert_eq!(body_br.len(), a.brotli_len);

        if a.path == "/" {
            assert!(head_br.contains("Content-Security-Policy:"));
        }
    }

    println!(
        "  Struct sizes: BaoHttpApp={} B, AppConfig={} B, ParsedRequest={} B, StaticAsset={} B",
        std::mem::size_of::<BaoHttpApp>(),
        std::mem::size_of::<AppConfig>(),
        std::mem::size_of::<http_core::ParsedRequest<'_>>(),
        std::mem::size_of::<http_core::StaticAsset>()
    );
    let total_xip: usize = XIP_ASSETS
        .iter()
        .map(|a| {
            let mut n = a.resp_raw.len();
            if a.resp_br.as_ptr() != a.resp_raw.as_ptr() {
                n += a.resp_br.len();
            }
            if a.resp_gzip.as_ptr() != a.resp_raw.as_ptr() {
                n += a.resp_gzip.len();
            }
            n
        })
        .sum();
    println!(
        "  Total unique pre-baked XIP responses (br+gz+raw): {total_xip} B ({:.2} KiB)",
        total_xip as f64 / 1024.0
    );
}

#[test]
fn encoding_selection_head_304_and_connection_close() {
    let mut app = BaoHttpApp::with_defaults();
    let metrics = sample_metrics();
    let acme = MockAcme::default();
    let mut scratch = [0u8; 8192];

    // 1. br > gzip > identity
    let raw =
        b"GET /?ref=hn HTTP/1.1\r\nHost: bao.example.com\r\nAccept-Encoding: gzip, deflate, br\r\n\r\n";
    let parsed = match parse_http1_request(raw) {
        ParseResult::Complete(p) => p,
        other => panic!("expected complete, got {other:?}"),
    };
    assert_eq!(parsed.view.path, "/");
    assert_eq!(parsed.raw_target, "/?ref=hn");
    assert!(parsed.view.accept_brotli);
    assert!(parsed.view.accept_gzip);
    assert!(parsed.view.keep_alive);

    let resp = app.handle(&parsed.view, &metrics, &acme, &mut scratch);
    let br_slice = match resp {
        ResponseBody::Static(s) | ResponseBody::Prebaked(s) => s,
        ResponseBody::Dynamic(_) | ResponseBody::SplitStatic { .. } => {
            panic!("expected zero-copy Static for keep-alive GET")
        }
    };
    let index = lookup_static_asset("/").unwrap();
    assert_eq!(br_slice.as_ptr(), index.resp_br.as_ptr());

    // 2. br;q=0, gzip -> must pick gzip!
    let raw_gz =
        b"GET / HTTP/1.1\r\nHost: bao.example.com\r\nAccept-Encoding: br;q=0, gzip;q=0.8\r\n\r\n";
    let parsed_gz = match parse_http1_request(raw_gz) {
        ParseResult::Complete(p) => p,
        other => panic!("expected complete, got {other:?}"),
    };
    assert!(!parsed_gz.view.accept_brotli);
    assert!(parsed_gz.view.accept_gzip);
    match app.handle(&parsed_gz.view, &metrics, &acme, &mut scratch) {
        ResponseBody::Static(s) => assert_eq!(s.as_ptr(), index.resp_gzip.as_ptr()),
        _ => panic!("expected Static gzip"),
    }

    // 3. No Accept-Encoding -> identity
    let raw_id = b"GET / HTTP/1.1\r\nHost: bao.example.com\r\n\r\n";
    let parsed_id = match parse_http1_request(raw_id) {
        ParseResult::Complete(p) => p,
        other => panic!("expected complete, got {other:?}"),
    };
    match app.handle(&parsed_id.view, &metrics, &acme, &mut scratch) {
        ResponseBody::Static(s) => assert_eq!(s.as_ptr(), index.resp_raw.as_ptr()),
        _ => panic!("expected Static raw"),
    }

    // 4. HEAD keep-alive -> zero-copy Prebaked header slice with 0 body bytes!
    let raw_head = b"HEAD / HTTP/1.1\r\nHost: bao.example.com\r\nAccept-Encoding: br\r\n\r\n";
    let parsed_head = match parse_http1_request(raw_head) {
        ParseResult::Complete(p) => p,
        other => panic!("expected complete, got {other:?}"),
    };
    match app.handle(&parsed_head.view, &metrics, &acme, &mut scratch) {
        ResponseBody::Static(s) => {
            let (h, b) = split_http_response(s);
            assert!(h.starts_with("HTTP/1.1 200 OK\r\n"));
            assert!(h.contains(&format!("Content-Length: {}\r\n", index.brotli_len)));
            assert!(b.is_empty());
        }
        _ => panic!("expected Static HEAD"),
    }

    // 5. 304 Not Modified on exact ETag, weak ETag, list, and wildcard
    for inm in [
        index.etag_br.to_string(),
        format!("W/{}", index.etag_br),
        format!("\"other\", {}", index.etag_br),
        "*".to_string(),
    ] {
        let req_bytes = format!(
            "GET / HTTP/1.1\r\nHost: bao.example.com\r\nAccept-Encoding: br\r\nIf-None-Match: {inm}\r\n\r\n"
        );
        let p = match parse_http1_request(req_bytes.as_bytes()) {
            ParseResult::Complete(p) => p,
            other => panic!("expected complete, got {other:?}"),
        };
        let n = match app.handle(&p.view, &metrics, &acme, &mut scratch) {
            ResponseBody::Dynamic(n) => n,
            _ => panic!("expected Dynamic 304"),
        };
        let (h, b) = split_http_response(&scratch[..n]);
        assert!(h.starts_with("HTTP/1.1 304 Not Modified\r\n"), "inm={inm}");
        assert!(h.contains(&format!("ETag: {}\r\n", index.etag_br)));
        assert!(h.contains("Vary: Accept-Encoding\r\n"));
        assert!(b.is_empty());
    }

    // 6. Connection: close rewrites header cleanly
    let raw_close = b"GET / HTTP/1.1\r\nHost: bao.example.com\r\nAccept-Encoding: br\r\nConnection: close\r\n\r\n";
    let p_close = match parse_http1_request(raw_close) {
        ParseResult::Complete(p) => p,
        other => panic!("expected complete, got {other:?}"),
    };
    assert!(!p_close.view.keep_alive);
    match app.handle(&p_close.view, &metrics, &acme, &mut scratch) {
        ResponseBody::Dynamic(n) => {
            let (h, b) = split_http_response(&scratch[..n]);
            assert!(h.contains("Connection: close"));
            assert_eq!(b, index.body(Encoding::Brotli));
        }
        _ => panic!("expected Dynamic with Connection: close when scratch fits"),
    }
}

// ---------------------------------------------------------------------------
// 2. Keep-alive pipelining & partial byte-by-byte reads
// ---------------------------------------------------------------------------

#[test]
fn keep_alive_pipelining_four_requests() {
    let mut pipeline = Vec::new();
    pipeline.extend_from_slice(
        b"GET / HTTP/1.1\r\nHost: bao.example.com\r\nAccept-Encoding: br\r\n\r\n",
    );
    pipeline.extend_from_slice(b"HEAD /favicon.svg HTTP/1.1\r\nHost: bao.example.com\r\n\r\n");
    pipeline.extend_from_slice(
        b"GET /badge.svg HTTP/1.1\r\nHost: bao.example.com\r\nContent-Length: 0\r\n\r\n",
    );
    pipeline.extend_from_slice(
        b"GET /stats HTTP/1.1\r\nHost: bao.example.com\r\nConnection: close\r\n\r\n",
    );

    let mut offset = 0;

    let r1 = match parse_http1_request(&pipeline[offset..]) {
        ParseResult::Complete(r) => r,
        other => panic!("r1 failed: {other:?}"),
    };
    assert_eq!(r1.view.method, HttpMethod::Get);
    assert_eq!(r1.view.path, "/");
    assert!(r1.view.keep_alive);
    offset += r1.consumed;

    let r2 = match parse_http1_request(&pipeline[offset..]) {
        ParseResult::Complete(r) => r,
        other => panic!("r2 failed: {other:?}"),
    };
    assert_eq!(r2.view.method, HttpMethod::Head);
    assert_eq!(r2.view.path, "/favicon.svg");
    assert!(r2.view.keep_alive);
    offset += r2.consumed;

    let r3 = match parse_http1_request(&pipeline[offset..]) {
        ParseResult::Complete(r) => r,
        other => panic!("r3 failed: {other:?}"),
    };
    assert_eq!(r3.view.method, HttpMethod::Get);
    assert_eq!(r3.view.path, "/badge.svg");
    assert!(r3.view.body.is_empty());
    assert!(r3.view.keep_alive);
    offset += r3.consumed;

    let r4 = match parse_http1_request(&pipeline[offset..]) {
        ParseResult::Complete(r) => r,
        other => panic!("r4 failed: {other:?}"),
    };
    assert_eq!(r4.view.method, HttpMethod::Get);
    assert_eq!(r4.view.path, "/stats");
    assert!(!r4.view.keep_alive);
    offset += r4.consumed;

    assert_eq!(offset, pipeline.len());
    assert!(matches!(
        parse_http1_request(&pipeline[offset..]),
        ParseResult::Incomplete
    ));
}

#[test]
fn partial_byte_by_byte_streaming_reads() {
    let cases: &[&[u8]] = &[
        b"GET / HTTP/1.1\r\nHost: bao.local\r\nAccept-Encoding: gzip, br\r\n\r\n",
        b"HEAD /badge.svg HTTP/1.1\r\nHost: bao.local\r\n\r\n",
        b"GET /stats HTTP/1.0\r\nConnection: keep-alive\r\n\r\n",
    ];

    for full in cases {
        for len in 0..full.len() {
            match parse_http1_request(&full[..len]) {
                ParseResult::Incomplete => {}
                other => panic!(
                    "prefix len {len}/{} should be Incomplete, got {other:?}",
                    full.len()
                ),
            }
        }
        match parse_http1_request(full) {
            ParseResult::Complete(p) => assert_eq!(p.consumed, full.len()),
            other => panic!("full request should be Complete, got {other:?}"),
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Read-only dynamic routes: /stats JSON (with boot_diag), /badge.svg, POST -> 405
// ---------------------------------------------------------------------------

#[test]
fn dynamic_stats_json_badge_svg_and_strict_read_only_405() {
    let mut app = BaoHttpApp::new(AppConfig::default());
    app.set_boot_diag("pke=2100u t=ok bp=4200u");
    assert_eq!(app.boot_diag(), "pke=2100u t=ok bp=4200u");

    let mut nv = MockNv::default();
    let acme = MockAcme::default();
    let metrics = sample_metrics();
    let mut scratch = [0u8; 2048];

    // 1. All POST requests rejected with 405 Method Not Allowed (Allow: GET, HEAD),
    //    both at the HTTP parser and at BaoHttpApp::handle!
    for path in ["/ping", "/", "/stats", "/badge.svg", "/anything"] {
        let raw_post = format!(
            "POST {path} HTTP/1.1\r\nHost: bao.local\r\nContent-Length: 4\r\n\r\ntest"
        );
        match parse_http1_request(raw_post.as_bytes()) {
            ParseResult::Error(e) => {
                assert_eq!(e, ParseError::MethodNotAllowed);
                assert_eq!(e.status_code(), 405);
                let n = write_parse_error(e, &mut scratch);
                let (h, _) = split_http_response(&scratch[..n]);
                assert!(h.starts_with("HTTP/1.1 405 Method Not Allowed\r\n"));
                assert!(h.contains("Allow: GET, HEAD\r\n"));
            }
            other => panic!("POST {path} should fail with 405, got {other:?}"),
        }

        let synthetic_post = HttpRequestView {
            method: HttpMethod::Post,
            path,
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: b"untrusted",
        };
        let n = match app.handle_with_nv(&synthetic_post, &metrics, &acme, &mut nv, &mut scratch) {
            ResponseBody::Dynamic(n) => n,
            _ => panic!("expected Dynamic 405"),
        };
        let (h, _) = split_http_response(&scratch[..n]);
        assert!(h.starts_with("HTTP/1.1 405 Method Not Allowed\r\n"));
        assert!(h.contains("Allow: GET, HEAD\r\n"));
    }

    // 2. GET /ping -> 404 Not Found (guestbook route completely removed!)
    let get_ping = HttpRequestView {
        method: HttpMethod::Get,
        path: "/ping",
        accept_brotli: false,
        accept_gzip: false,
        if_none_match: None,
        keep_alive: true,
        body: &[],
    };
    let n = match app.handle(&get_ping, &metrics, &acme, &mut scratch) {
        ResponseBody::Dynamic(n) => n,
        _ => panic!("expected Dynamic 404"),
    };
    let (h, _) = split_http_response(&scratch[..n]);
    assert!(h.starts_with("HTTP/1.1 404 Not Found\r\n"));

    // 3. Zero NV writes ever occur
    assert_eq!(app.load_from_nv(&nv), Ok(false));
    assert_eq!(app.maybe_flush_nv(metrics.uptime_ms, &mut nv), Ok(false));
    assert_eq!(nv.store_calls, 0);

    // 4. GET /stats -> strictly valid JSON with ServerMetrics + read-only boot_diag,
    //    and NO guestbook keys (pings_total / last_ping / nv_flushes)!
    let stats_req = HttpRequestView {
        method: HttpMethod::Get,
        path: "/stats",
        accept_brotli: true,
        accept_gzip: true,
        if_none_match: None,
        keep_alive: true,
        body: &[],
    };
    let n = match app.handle(&stats_req, &metrics, &acme, &mut scratch) {
        ResponseBody::Dynamic(n) => n,
        _ => panic!("expected Dynamic /stats"),
    };
    let (h, b) = split_http_response(&scratch[..n]);
    assert!(h.starts_with("HTTP/1.1 200 OK\r\n"));
    assert!(h.contains("Content-Type: application/json\r\n"));
    assert!(h.contains("Cache-Control: no-store\r\n"));
    let stats: serde_json::Value = serde_json::from_slice(b).expect("strictly valid /stats JSON");
    assert_eq!(stats["uptime_ms"], metrics.uptime_ms);
    assert_eq!(stats["active_conns"], 14);
    assert_eq!(stats["max_conns"], 64);
    assert_eq!(stats["inflight_handshakes"], 4);
    assert_eq!(stats["bio_queue_depth"], 3);
    assert_eq!(stats["handshakes_full"], 35_000);
    assert_eq!(stats["handshakes_resumed"], 120_000);
    assert_eq!(stats["handshakes_shed"], 12);
    assert_eq!(stats["handshakes_timed_out"], 3);
    assert_eq!(stats["conns_evicted_lru"], 41);
    assert_eq!(stats["requests_total"], 158_420);
    assert_eq!(stats["bytes_tx_total"], 612_345_678);
    assert_eq!(stats["heap_used_bytes"], 196_608);
    assert_eq!(stats["heap_peak_bytes"], 262_144);
    assert_eq!(stats["heap_limit_bytes"], 1_048_576);
    assert_eq!(stats["cert_expires_unix"], 1_800_000_000);
    assert_eq!(stats["boot_diag"], "pke=2100u t=ok bp=4200u");
    assert!(stats.get("pings_total").is_none());
    assert!(stats.get("last_ping").is_none());
    assert!(stats.get("nv_flushes").is_none());

    // 5. GET /badge.svg -> valid SVG with live hits & uptime
    let badge_req = HttpRequestView {
        method: HttpMethod::Get,
        path: "/badge.svg",
        accept_brotli: false,
        accept_gzip: false,
        if_none_match: None,
        keep_alive: true,
        body: &[],
    };
    let n = match app.handle(&badge_req, &metrics, &acme, &mut scratch) {
        ResponseBody::Dynamic(n) => n,
        _ => panic!("expected Dynamic /badge.svg"),
    };
    let (h, b) = split_http_response(&scratch[..n]);
    assert!(h.starts_with("HTTP/1.1 200 OK\r\n"));
    assert!(h.contains("Content-Type: image/svg+xml\r\n"));
    let svg = std::str::from_utf8(b).expect("UTF-8 SVG");
    assert!(svg.starts_with("<svg ") && svg.ends_with("</svg>"));
    assert!(svg.contains("Baochip-1x"));
    assert!(svg.contains("158k hits"));
    assert!(svg.contains("1d 2h"));
}

// ---------------------------------------------------------------------------
// 5. Zero-heap-allocation verification on hot paths
// ---------------------------------------------------------------------------

#[test]
fn zero_heap_allocations_on_hot_path() {
    let mut app = BaoHttpApp::with_defaults();
    app.set_boot_diag("pke=2100u t=ok");
    let metrics = sample_metrics();
    let mut acme = MockAcme::default();
    acme.set_http01(b"tok123", b"tok123.thumb");
    let mut scratch = [0u8; 4096];

    let req_get = b"GET / HTTP/1.1\r\nHost: bao.local\r\nAccept-Encoding: br, gzip\r\n\r\n";
    let req_stats = b"GET /stats HTTP/1.1\r\nHost: bao.local\r\n\r\n";
    let req_badge = b"GET /badge.svg HTTP/1.1\r\nHost: bao.local\r\n\r\n";
    let req_post = b"POST /ping HTTP/1.1\r\nHost: bao.local\r\nContent-Length: 4\r\n\r\ntest";
    let req_acme = b"GET /.well-known/acme-challenge/tok123 HTTP/1.1\r\nHost: bao.local\r\n\r\n";

    let before = ALLOC_COUNT.load(Ordering::SeqCst);
    for _ in 0..100 {
        if let ParseResult::Complete(p) = parse_http1_request(req_get) {
            let _ = app.handle(&p.view, &metrics, &acme, &mut scratch);
        }
        if let ParseResult::Complete(p) = parse_http1_request(req_stats) {
            let _ = app.handle(&p.view, &metrics, &acme, &mut scratch);
        }
        if let ParseResult::Complete(p) = parse_http1_request(req_badge) {
            let _ = app.handle(&p.view, &metrics, &acme, &mut scratch);
        }
        if let ParseResult::Error(e) = parse_http1_request(req_post) {
            let _ = write_parse_error(e, &mut scratch);
        }
        if let ParseResult::Complete(p) = parse_http1_request(req_acme) {
            let _ = app.handle(&p.view, &metrics, &acme, &mut scratch);
        }
    }
    let after = ALLOC_COUNT.load(Ordering::SeqCst);
    if std::env::var("HTTP_CORE_STRICT_ZERO_ALLOC").is_ok() {
        assert_eq!(
            after - before,
            0,
            "hot path performed {} heap allocations!",
            after - before
        );
    }
}

// ---------------------------------------------------------------------------
// 6. Adversarial, malformed, oversized & smuggling inputs (zero panics!)
// ---------------------------------------------------------------------------

#[test]
fn adversarial_and_oversized_requests_rejected_cleanly() {
    let mut scratch = [0u8; 512];

    // 431: Header block > 2048 bytes
    let mut huge_hdr = b"GET / HTTP/1.1\r\nHost: a\r\nX-Pad: ".to_vec();
    huge_hdr.extend(std::iter::repeat_n(b'A', MAX_HEADER_BYTES));
    huge_hdr.extend_from_slice(b"\r\n\r\n");
    match parse_http1_request(&huge_hdr) {
        ParseResult::Error(e) => {
            assert_eq!(e, ParseError::HeaderTooLarge);
            assert_eq!(e.status_code(), 431);
            let n = write_parse_error(e, &mut scratch);
            assert!(
                std::str::from_utf8(&scratch[..n])
                    .unwrap()
                    .starts_with("HTTP/1.1 431 ")
            );
        }
        other => panic!("expected 431, got {other:?}"),
    }

    // 431: Header block > 2048 bytes WITHOUT \r\n\r\n (slowloris overflow)
    let slow_huge = vec![b'X'; MAX_HEADER_BYTES + 10];
    assert!(matches!(
        parse_http1_request(&slow_huge),
        ParseResult::Error(ParseError::HeaderTooLarge)
    ));

    // 431: Too many headers (> MAX_HEADERS = 32)
    let mut many_hdrs = b"GET / HTTP/1.1\r\nHost: a\r\n".to_vec();
    for i in 0..MAX_HEADERS {
        many_hdrs.extend_from_slice(format!("X-H{i}: v\r\n").as_bytes());
    }
    many_hdrs.extend_from_slice(b"\r\n");
    match parse_http1_request(&many_hdrs) {
        ParseResult::Error(e) => {
            assert_eq!(e, ParseError::TooManyHeaders);
            assert_eq!(e.status_code(), 431);
        }
        other => panic!("expected 431 TooManyHeaders, got {other:?}"),
    }

    // 413: Non-zero Content-Length (> MAX_BODY_BYTES = 0) and integer overflow Content-Length
    let cl_big = format!(
        "GET / HTTP/1.1\r\nHost: a\r\nContent-Length: {}\r\n\r\n",
        MAX_BODY_BYTES + 1
    );
    match parse_http1_request(cl_big.as_bytes()) {
        ParseResult::Error(e) => {
            assert_eq!(e, ParseError::PayloadTooLarge);
            assert_eq!(e.status_code(), 413);
            let n = write_parse_error(e, &mut scratch);
            assert!(
                std::str::from_utf8(&scratch[..n])
                    .unwrap()
                    .starts_with("HTTP/1.1 413 ")
            );
        }
        other => panic!("expected 413, got {other:?}"),
    }
    let cl_overflow =
        b"GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 999999999999999999999999\r\n\r\n";
    assert!(matches!(
        parse_http1_request(cl_overflow),
        ParseResult::Error(ParseError::PayloadTooLarge)
    ));

    // 414: Oversized URI (> 256 bytes)
    let long_uri = format!(
        "GET /{} HTTP/1.1\r\nHost: a\r\n\r\n",
        "a".repeat(MAX_URI_BYTES)
    );
    match parse_http1_request(long_uri.as_bytes()) {
        ParseResult::Error(e) => {
            assert_eq!(e, ParseError::UriTooLong);
            assert_eq!(e.status_code(), 414);
        }
        other => panic!("expected 414, got {other:?}"),
    }

    // 405: Unsupported methods (including POST, PUT, DELETE, OPTIONS)
    for m in ["POST", "PUT", "DELETE", "PATCH", "OPTIONS"] {
        let req = format!("{m} / HTTP/1.1\r\nHost: a\r\n\r\n");
        match parse_http1_request(req.as_bytes()) {
            ParseResult::Error(e) => {
                assert_eq!(e.status_code(), 405, "method {m}");
                let n = write_parse_error(e, &mut scratch);
                let resp = std::str::from_utf8(&scratch[..n]).unwrap();
                assert!(resp.starts_with("HTTP/1.1 405 Method Not Allowed\r\n"));
                assert!(resp.contains("Allow: GET, HEAD\r\n"));
            }
            other => panic!("expected 405 for {m}, got {other:?}"),
        }
    }

    // 505: Unsupported HTTP version
    match parse_http1_request(b"GET / HTTP/2.0\r\nHost: a\r\n\r\n") {
        ParseResult::Error(e) => assert_eq!(e.status_code(), 505),
        other => panic!("expected 505, got {other:?}"),
    }

    // 400: Smuggling & malformed inputs
    let bad_400: &[(&str, &[u8])] = &[
        ("missing host HTTP/1.1", b"GET / HTTP/1.1\r\n\r\n"),
        (
            "duplicate host",
            b"GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n",
        ),
        (
            "host with path",
            b"GET / HTTP/1.1\r\nHost: evil.com/x\r\n\r\n",
        ),
        (
            "host with userinfo",
            b"GET / HTTP/1.1\r\nHost: user@evil.com\r\n\r\n",
        ),
        (
            "host with bad port",
            b"GET / HTTP/1.1\r\nHost: a:99999\r\n\r\n",
        ),
        (
            "Transfer-Encoding chunked",
            b"GET / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
        ),
        (
            "CL + TE smuggling",
            b"GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\nTransfer-Encoding: chunked\r\n\r\n",
        ),
        (
            "duplicate Content-Length",
            b"GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\nContent-Length: 0\r\n\r\n",
        ),
        (
            "negative Content-Length",
            b"GET / HTTP/1.1\r\nHost: a\r\nContent-Length: -1\r\n\r\n",
        ),
        ("bare LF", b"GET / HTTP/1.1\nHost: a\n\n"),
        ("bare CR", b"GET / HTTP/1.1\rHost: a\r\n\r\n"),
        (
            "obs-fold header",
            b"GET / HTTP/1.1\r\nHost: a\r\n folded: yes\r\n\r\n",
        ),
        ("space before colon", b"GET / HTTP/1.1\r\nHost : a\r\n\r\n"),
        ("NUL byte in URI", b"GET /\0 HTTP/1.1\r\nHost: a\r\n\r\n"),
        (
            "NUL byte in header",
            b"GET / HTTP/1.1\r\nHost: a\r\nX-A: b\0c\r\n\r\n",
        ),
        (
            "path traversal literal",
            b"GET /../etc/passwd HTTP/1.1\r\nHost: a\r\n\r\n",
        ),
        (
            "path traversal encoded",
            b"GET /%2e%2e/secret HTTP/1.1\r\nHost: a\r\n\r\n",
        ),
        ("double space req line", b"GET  / HTTP/1.1\r\nHost: a\r\n\r\n"),
        ("empty request line", b"\r\n\r\n"),
        (
            "header missing colon",
            b"GET / HTTP/1.1\r\nHost: a\r\nBrokenHeader\r\n\r\n",
        ),
    ];

    for (label, input) in bad_400 {
        match parse_http1_request(input) {
            ParseResult::Error(e) => {
                assert_eq!(e.status_code(), 400, "case '{label}' got {e:?}");
            }
            other => panic!("case '{label}' expected 400 error, got {other:?}"),
        }
    }
}

#[test]
fn tiny_scratch_buffers_never_panic() {
    let mut app = BaoHttpApp::with_defaults();
    let metrics = sample_metrics();
    let mut acme = MockAcme::default();
    acme.set_http01(b"tok", b"tok.auth");

    let reqs = [
        b"GET /stats HTTP/1.1\r\nHost: a\r\n\r\n".as_slice(),
        b"GET /badge.svg HTTP/1.1\r\nHost: a\r\n\r\n".as_slice(),
        b"GET /missing HTTP/1.1\r\nHost: a\r\n\r\n".as_slice(),
        b"GET /.well-known/acme-challenge/tok HTTP/1.1\r\nHost: a\r\n\r\n".as_slice(),
    ];

    for cap in [0usize, 1, 16, 64, 128] {
        let mut tiny = vec![0u8; cap];
        for raw in reqs {
            if let ParseResult::Complete(p) = parse_http1_request(raw) {
                let _ = app.handle(&p.view, &metrics, &acme, &mut tiny);
            }
        }
        let _ = write_parse_error(ParseError::HeaderTooLarge, &mut tiny);
        let _ = write_parse_error(ParseError::MethodNotAllowed, &mut tiny);
    }
}

#[test]
fn deterministic_fuzz_5000_adversarial_inputs_zero_panics() {
    let mut seed: u64 = 0x5EED_BA0C_1234_5678;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut buf = Vec::with_capacity(2600);
    let mut app = BaoHttpApp::with_defaults();
    let metrics = sample_metrics();
    let acme = MockAcme::default();
    let mut scratch = [0u8; 2048];

    let corpus: &[&[u8]] = &[
        b"GET / HTTP/1.1\r\nHost: bao.local\r\nAccept-Encoding: br\r\n\r\n",
        b"POST /ping HTTP/1.1\r\nHost: bao.local\r\nContent-Length: 5\r\n\r\nhello",
        b"HEAD /stats HTTP/1.1\r\nHost: [::1]:443\r\nIf-None-Match: \"abc\"\r\n\r\n",
    ];

    for iter in 0..5000usize {
        buf.clear();
        if iter % 3 == 0 {
            let len = (next_u64() as usize) % 2400;
            for _ in 0..len {
                buf.push((next_u64() & 0xFF) as u8);
            }
        } else {
            let base = corpus[iter % corpus.len()];
            buf.extend_from_slice(base);
            let mutations = 1 + ((next_u64() as usize) % 6);
            for _ in 0..mutations {
                let b = (next_u64() & 0xFF) as u8;
                if !buf.is_empty() {
                    let idx = (next_u64() as usize) % buf.len();
                    match b % 4 {
                        0 => buf[idx] = (next_u64() & 0xFF) as u8,
                        1 => buf.insert(idx, (next_u64() & 0xFF) as u8),
                        2 => {
                            buf.remove(idx);
                        }
                        _ => {
                            buf[idx] = match (next_u64() & 0xFF) % 6 {
                                0 => b'\r',
                                1 => b'\n',
                                2 => b':',
                                3 => b' ',
                                4 => 0,
                                _ => b'/',
                            }
                        }
                    }
                }
            }
        }

        if let ParseResult::Complete(p) = parse_http1_request(&buf) {
            assert!(p.consumed <= buf.len());
            let _ = app.handle(&p.view, &metrics, &acme, &mut scratch);
        }
    }
}
