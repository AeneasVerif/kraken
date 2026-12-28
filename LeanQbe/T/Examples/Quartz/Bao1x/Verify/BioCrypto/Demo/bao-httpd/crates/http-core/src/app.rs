//! Compiled-in O(1) strictly read-only application router (`GET` / `HEAD` only)
//! and dynamic telemetry routes.
//!
//! 100% zero heap allocations on every route:
//! - Static assets stream straight from XIP RRAM (`ResponseBody::Static`)
//! - Dynamic routes (`/stats`, `/badge.svg`, ACME `HTTP-01`, `304`, errors) format
//!   directly into the caller's scratch slice (`ResponseBody::Dynamic`).
//! - All `POST` and non-`GET`/`HEAD` requests are rejected with
//!   `405 Method Not Allowed` (`Allow: GET, HEAD`); zero untrusted user input is
//!   ever stored or echoed.

use bao_traits::http_util::{
    BufFull, CONN_CLOSE_TAIL, CONN_KEEP_ALIVE_TAIL, HTTPS_SECURITY_HEADERS, ScratchBuf,
    write_304_into, write_https_405_into,
};
use bao_traits::{
    AcmeChallengeStore, AppHandler, HttpMethod, HttpRequestView, NvError, NvStore, ResponseBody,
    ServerMetrics,
};

use crate::assets::{Encoding, StaticAsset, lookup_static_asset};
use crate::parser::{ParseError, etag_matches};

pub use bao_traits::http_util::{
    HTTPS_FALLBACK_500, HTTPS_FALLBACK_500_HEAD, HTTPS_FALLBACK_500_HEAD as FALLBACK_500_HEAD,
};

const BOOT_DIAG_CAP: usize = 48;

/// Configuration for [`BaoHttpApp`] (read-only static + telemetry application).
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct AppConfig;

impl AppConfig {
    pub const fn default_config() -> Self {
        Self
    }
}

/// Zero-allocation, strictly read-only HTTPS application handler for Baochip-1x.
#[derive(Debug, Clone)]
pub struct BaoHttpApp {
    boot_diag: [u8; BOOT_DIAG_CAP],
    boot_diag_len: u8,
}

impl BaoHttpApp {
    pub const fn new(_config: AppConfig) -> Self {
        Self {
            boot_diag: [0u8; BOOT_DIAG_CAP],
            boot_diag_len: 0,
        }
    }

    pub const fn with_defaults() -> Self {
        Self::new(AppConfig::default_config())
    }

    /// Record a firmware-provided read-only boot diagnostic string (up to 32
    /// printable ASCII bytes) exposed as `"boot_diag"` in `GET /stats`.
    ///
    /// This is strictly a trusted firmware-only setter; untrusted HTTP clients
    /// can never mutate it.
    pub fn set_boot_diag(&mut self, note: &str) {
        let mut out = [0u8; BOOT_DIAG_CAP];
        let mut len = 0usize;
        for &b in note.as_bytes() {
            if len >= BOOT_DIAG_CAP {
                break;
            }
            if (0x20..=0x7E).contains(&b) {
                if len == 0 && b == b' ' {
                    continue;
                }
                out[len] = b;
                len += 1;
            }
        }
        while len > 0 && out[len - 1] == b' ' {
            len -= 1;
        }
        self.boot_diag = out;
        self.boot_diag_len = len as u8;
    }

    /// Read-only firmware boot diagnostic note (empty if unset).
    #[inline]
    pub fn boot_diag(&self) -> &str {
        let len = (self.boot_diag_len as usize).min(BOOT_DIAG_CAP);
        core::str::from_utf8(&self.boot_diag[..len]).unwrap_or("")
    }

    /// No-op NV loader kept for `bao-server` compatibility (app is strictly read-only).
    #[inline]
    pub fn load_from_nv(&mut self, _nv: &dyn NvStore) -> Result<bool, NvError> {
        Ok(false)
    }

    /// No-op NV flush kept for `bao-server` compatibility (zero RRAM writes).
    #[inline]
    pub fn maybe_flush_nv(&mut self, _now_ms: u64, _nv: &mut dyn NvStore) -> Result<bool, NvError> {
        Ok(false)
    }

    /// Convenience dispatcher compatible with `bao-server` (delegates directly to
    /// [`Self::handle_inner`] with zero NV writes and a `'static` response lifetime).
    #[inline]
    pub fn handle_with_nv(
        &mut self,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        acme: &dyn AcmeChallengeStore,
        _nv: &mut dyn NvStore,
        scratch: &mut [u8],
    ) -> ResponseBody<'static> {
        self.handle_inner(req, metrics, acme, scratch)
    }

    fn handle_inner(
        &self,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        acme: &dyn AcmeChallengeStore,
        scratch: &mut [u8],
    ) -> ResponseBody<'static> {
        // Strictly read-only server: reject POST and all other non-GET/HEAD methods.
        if req.method != HttpMethod::Get && req.method != HttpMethod::Head {
            return handle_method_not_allowed(req.keep_alive, scratch);
        }

        #[cfg(feature = "http01")]
        if req.path.as_bytes().starts_with(b"/.well-known/")
            && let Some(res) = handle_acme_http01(req, acme, scratch)
        {
            return dynamic_or_500(res, req.method == HttpMethod::Head);
        }
        #[cfg(not(feature = "http01"))]
        let _ = acme;

        #[cfg(feature = "builtin-dynamic")]
        match req.path {
            "/stats" => return self.handle_stats(req, metrics, scratch),
            "/badge.svg" => return self.handle_badge(req, metrics, scratch),
            _ => {}
        }
        #[cfg(not(feature = "builtin-dynamic"))]
        let _ = metrics;

        if let Some(asset) = lookup_static_asset(req.path) {
            self.handle_static(req, asset, scratch)
        } else {
            handle_not_found(req.keep_alive, req.method == HttpMethod::Head, scratch)
        }
    }

    #[cfg(feature = "builtin-dynamic")]
    #[inline(never)]
    fn handle_stats(
        &self,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        scratch: &mut [u8],
    ) -> ResponseBody<'static> {
        let head_only = req.method == HttpMethod::Head;
        let mut body_arr = [0u8; 704];
        let body_len = match self.format_stats_json(metrics, &mut body_arr) {
            Ok(n) => n,
            Err(_) => return ResponseBody::Static(fallback_500(head_only)),
        };

        dynamic_or_500(
            write_http_response(
                200,
                "OK",
                "application/json",
                HTTPS_SECURITY_HEADERS,
                &["Cache-Control: no-store\r\n"],
                &body_arr[..body_len],
                req.keep_alive,
                head_only,
                scratch,
            ),
            head_only,
        )
    }

    #[cfg(feature = "builtin-dynamic")]
    fn format_stats_json(&self, m: &ServerMetrics, out: &mut [u8]) -> Result<usize, BufFull> {
        let bio_hs_per_sec = if m.uptime_ms == 0 {
            0
        } else {
            m.handshakes_full.saturating_mul(1000) / m.uptime_ms
        };

        let mut w = ScratchBuf::new(out);
        w.push_str_u64("{\"uptime_ms\":", m.uptime_ms);
        w.push_str_u16(",\"active_conns\":", m.active_conns);
        w.push_str_u16(",\"max_conns\":", m.max_conns);
        w.push_str_u16(",\"inflight_handshakes\":", m.inflight_handshakes);
        w.push_str_u16(",\"bio_queue_depth\":", m.bio_queue_depth);
        w.push_str_u64(",\"handshakes_full\":", m.handshakes_full);
        w.push_str_u64(",\"handshakes_resumed\":", m.handshakes_resumed);
        w.push_str_u64(",\"handshakes_shed\":", m.handshakes_shed);
        w.push_str_u64(",\"handshakes_timed_out\":", m.handshakes_timed_out);
        w.push_str_u64(",\"bio_handshakes_per_sec\":", bio_hs_per_sec);
        w.push_str_u64(",\"conns_evicted_lru\":", m.conns_evicted_lru);
        w.push_str_u64(",\"requests_total\":", m.requests_total);
        w.push_str_u64(",\"bytes_tx_total\":", m.bytes_tx_total);
        w.push_str_u32(",\"heap_used_bytes\":", m.heap_used_bytes);
        w.push_str_u32(",\"heap_peak_bytes\":", m.heap_peak_bytes);
        w.push_str_u32(",\"heap_limit_bytes\":", m.heap_limit_bytes);
        w.push_str_u64(",\"cert_expires_unix\":", m.cert_expires_unix);
        w.push_str_json(",\"boot_diag\":", self.boot_diag());
        w.push_byte(b'}');
        w.finish()
    }

    #[cfg(feature = "builtin-dynamic")]
    #[inline(never)]
    fn handle_badge(
        &self,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        scratch: &mut [u8],
    ) -> ResponseBody<'static> {
        let head_only = req.method == HttpMethod::Head;
        let mut svg_arr = [0u8; 768];
        let svg_len = match format_badge_svg(metrics, &mut svg_arr) {
            Ok(n) => n,
            Err(_) => return ResponseBody::Static(fallback_500(head_only)),
        };

        dynamic_or_500(
            write_http_response(
                200,
                "OK",
                "image/svg+xml",
                HTTPS_SECURITY_HEADERS,
                &["Cache-Control: no-cache, max-age=5\r\n"],
                &svg_arr[..svg_len],
                req.keep_alive,
                head_only,
                scratch,
            ),
            head_only,
        )
    }

    fn handle_static(
        &self,
        req: &HttpRequestView<'_>,
        asset: &'static StaticAsset,
        scratch: &mut [u8],
    ) -> ResponseBody<'static> {
        let enc = Encoding::select(req.accept_brotli, req.accept_gzip);
        let etag = asset.etag(enc);
        let head_only = req.method == HttpMethod::Head;

        if req.if_none_match.is_some_and(|inm| etag_matches(inm, etag)) {
            return dynamic_or_500(
                write_304_into(scratch, req.keep_alive, etag, "public, max-age=3600", true),
                head_only,
            );
        }

        let head = asset.response_head(enc);
        let (static_resp, body) = if head_only {
            (head, &[][..])
        } else {
            (asset.response_get(enc), asset.body(enc))
        };
        if req.keep_alive {
            // Fast path: 100% zero-copy straight from XIP RRAM!
            return ResponseBody::Static(static_resp);
        }
        // If scratch is smaller than the full static response, still serve
        // zero-copy from XIP; the transport closes the connection since
        // `req.keep_alive == false`.
        rewrite_connection_close(head, body, scratch)
            .map_or(ResponseBody::Static(static_resp), ResponseBody::Dynamic)
    }
}

impl Default for BaoHttpApp {
    fn default() -> Self {
        Self::with_defaults()
    }
}

impl AppHandler for BaoHttpApp {
    fn handle<'a>(
        &'a mut self,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        acme: &dyn AcmeChallengeStore,
        scratch: &mut [u8],
    ) -> ResponseBody<'a> {
        self.handle_inner(req, metrics, acme, scratch)
    }
}

#[inline]
const fn fallback_500(head_only: bool) -> &'static [u8] {
    if head_only {
        HTTPS_FALLBACK_500_HEAD
    } else {
        HTTPS_FALLBACK_500
    }
}

#[inline]
fn dynamic_or_500(res: Result<usize, BufFull>, head_only: bool) -> ResponseBody<'static> {
    res.map_or(ResponseBody::Static(fallback_500(head_only)), ResponseBody::Dynamic)
}

#[cold]
#[inline(never)]
fn handle_method_not_allowed(keep_alive: bool, scratch: &mut [u8]) -> ResponseBody<'static> {
    dynamic_or_500(write_https_405_into(scratch, keep_alive), false)
}

#[cold]
#[inline(never)]
fn handle_not_found(keep_alive: bool, head_only: bool, scratch: &mut [u8]) -> ResponseBody<'static> {
    dynamic_or_500(
        write_404(keep_alive, head_only, HTTPS_SECURITY_HEADERS, scratch),
        head_only,
    )
}

#[cfg(feature = "http01")]
#[cold]
#[inline(never)]
fn handle_acme_http01(
    req: &HttpRequestView<'_>,
    acme: &dyn AcmeChallengeStore,
    scratch: &mut [u8],
) -> Option<Result<usize, BufFull>> {
    const ACME_HTTP01_PREFIX: &str = "/.well-known/acme-challenge/";
    const MAX_ACME_TOKEN_LEN: usize = 128;

    let token = req.path.strip_prefix(ACME_HTTP01_PREFIX)?;
    let head_only = req.method == HttpMethod::Head;
    let valid = !token.is_empty()
        && token.len() <= MAX_ACME_TOKEN_LEN
        && token
            .as_bytes()
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_');
    let res = match valid
        .then(|| acme.get_http01(token.as_bytes()))
        .flatten()
    {
        Some(key_auth) => write_http_response(
            200,
            "OK",
            "text/plain",
            HTTPS_SECURITY_HEADERS,
            &["Cache-Control: no-store\r\n"],
            key_auth,
            req.keep_alive,
            head_only,
            scratch,
        ),
        None => write_404(req.keep_alive, head_only, HTTPS_SECURITY_HEADERS, scratch),
    };
    Some(res)
}

#[allow(clippy::too_many_arguments)]
fn write_http_response(
    status: u16,
    reason: &str,
    content_type: &str,
    sec_headers: &str,
    extra_headers: &[&str],
    body: &[u8],
    keep_alive: bool,
    head_only: bool,
    scratch: &mut [u8],
) -> Result<usize, BufFull> {
    let mut w = ScratchBuf::new(scratch);
    w.push_str("HTTP/1.1 ");
    w.push_u16(status);
    w.push_byte(b' ');
    w.push_str(reason);
    w.push_str("\r\nContent-Type: ");
    w.push_str(content_type);
    w.push_str("\r\nContent-Length: ");
    w.push_usize(body.len());
    w.push_str("\r\n");
    for h in extra_headers {
        w.push_str(h);
    }
    w.push_str(sec_headers);
    w.push_conn_tail(keep_alive);
    if !head_only {
        w.push_bytes(body);
    }
    w.finish()
}

fn write_404(
    keep_alive: bool,
    head_only: bool,
    sec_headers: &str,
    scratch: &mut [u8],
) -> Result<usize, BufFull> {
    write_http_response(
        404,
        "Not Found",
        "text/plain",
        sec_headers,
        &["Cache-Control: no-store\r\n"],
        b"not found",
        keep_alive,
        head_only,
        scratch,
    )
}

fn copy_fallback(src: &[u8], scratch: &mut [u8]) -> usize {
    let n = scratch.len().min(src.len());
    scratch[..n].copy_from_slice(&src[..n]);
    n
}

fn write_https_plain_or_500(
    status: u16,
    reason: &str,
    extra_headers: &str,
    body: &[u8],
    keep_alive: bool,
    scratch: &mut [u8],
) -> usize {
    write_http_response(
        status,
        reason,
        "text/plain",
        HTTPS_SECURITY_HEADERS,
        &[extra_headers],
        body,
        keep_alive,
        false,
        scratch,
    )
    .unwrap_or_else(|_| copy_fallback(HTTPS_FALLBACK_500, scratch))
}

/// Format an HTTP/1.1 error response for a `ParseError` (always `Connection: close`).
///
/// Includes `Allow: GET, HEAD` on `405 Method Not Allowed` per RFC 9110 §15.5.6.
pub fn write_parse_error(err: ParseError, scratch: &mut [u8]) -> usize {
    let extra = if err == ParseError::MethodNotAllowed {
        "Allow: GET, HEAD\r\nCache-Control: no-store\r\n"
    } else {
        "Cache-Control: no-store\r\n"
    };
    write_https_plain_or_500(
        err.status_code(),
        err.reason_phrase(),
        extra,
        err.reason_phrase().as_bytes(),
        false,
        scratch,
    )
}

/// Format a minimal HTTP/1.1 plain-text error response into `scratch`.
pub fn write_error_response(
    status: u16,
    reason: &str,
    keep_alive: bool,
    scratch: &mut [u8],
) -> usize {
    write_https_plain_or_500(
        status,
        reason,
        "Cache-Control: no-store\r\n",
        reason.as_bytes(),
        keep_alive,
        scratch,
    )
}

#[cold]
#[inline(never)]
fn rewrite_connection_close(
    prebaked_head: &[u8],
    body: &[u8],
    scratch: &mut [u8],
) -> Result<usize, BufFull> {
    let prefix = prebaked_head.strip_suffix(CONN_KEEP_ALIVE_TAIL).ok_or(BufFull)?;
    let mut w = ScratchBuf::new(scratch);
    w.push_bytes(prefix);
    w.push_bytes(CONN_CLOSE_TAIL);
    w.push_bytes(body);
    w.finish()
}

#[cfg(feature = "builtin-dynamic")]
fn push_uptime_compact(w: &mut ScratchBuf<'_>, uptime_ms: u64) {
    let total_secs = uptime_ms / 1000;
    let (days, hours, mins, secs) = (
        total_secs / 86_400,
        (total_secs % 86_400) / 3_600,
        (total_secs % 3_600) / 60,
        total_secs % 60,
    );
    if days > 0 {
        w.push_u64(days);
        w.push_str_u64("d ", hours);
        w.push_byte(b'h');
    } else if hours > 0 {
        w.push_u64(hours);
        w.push_str_u64("h ", mins);
        w.push_byte(b'm');
    } else if mins > 0 {
        w.push_u64(mins);
        w.push_str_u64("m ", secs);
        w.push_byte(b's');
    } else {
        w.push_u64(secs);
        w.push_byte(b's');
    }
}

#[cfg(feature = "builtin-dynamic")]
fn push_count_compact(w: &mut ScratchBuf<'_>, n: u64) {
    let (div, unit) = if n < 1_000 {
        w.push_u64(n);
        return;
    } else if n < 1_000_000 {
        (1_000, b'k')
    } else {
        (1_000_000, b'M')
    };
    let whole = n / div;
    let tenth = (n % div) / (div / 10);
    w.push_u64(whole);
    if tenth > 0 && whole < 100 {
        w.push_byte(b'.');
        w.push_u64(tenth);
    }
    w.push_byte(unit);
}

#[cfg(feature = "builtin-dynamic")]
fn format_badge_svg(metrics: &ServerMetrics, out: &mut [u8]) -> Result<usize, BufFull> {
    // Format right-hand label first to compute exact badge width.
    let mut rhs_buf = [0u8; 48];
    let rhs_len = {
        let mut rw = ScratchBuf::new(&mut rhs_buf);
        push_count_compact(&mut rw, metrics.requests_total);
        rw.push_str(" hits | up ");
        push_uptime_compact(&mut rw, metrics.uptime_ms);
        rw.finish()?
    };

    let left_w: u16 = 78;
    let right_w: u16 = ((rhs_len as u16).saturating_mul(65) / 10).saturating_add(16);
    let total_w: u16 = left_w.saturating_add(right_w);
    let right_cx: u16 = left_w.saturating_add(right_w / 2);

    let mut w = ScratchBuf::new(out);
    w.push_str_u16("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"", total_w);
    w.push_str("\" height=\"20\" role=\"img\" aria-label=\"Baochip-1x: ");
    w.push_bytes(&rhs_buf[..rhs_len]);
    w.push_str_u16("\"><rect width=\"", left_w);
    w.push_str_u16("\" height=\"20\" rx=\"3\" fill=\"#24292f\"/><rect x=\"", left_w);
    w.push_str_u16("\" width=\"", right_w);
    w.push_str_u16("\" height=\"20\" rx=\"3\" fill=\"#2da44e\"/><rect x=\"", left_w);
    w.push_str_u16(
        "\" width=\"4\" height=\"20\" fill=\"#2da44e\"/><g fill=\"#fff\" text-anchor=\"middle\" font-family=\"ui-monospace,monospace\" font-size=\"11\"><text x=\"39\" y=\"14\">Baochip-1x</text><text x=\"",
        right_cx,
    );
    w.push_str("\" y=\"14\">");
    w.push_bytes(&rhs_buf[..rhs_len]);
    w.push_str("</text></g></svg>");
    w.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(feature = "builtin-dynamic")]
    #[test]
    fn stats_json_worst_case_max_values_and_32_escaped_quotes_fits() {
        let mut app = BaoHttpApp::with_defaults();
        app.set_boot_diag("\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"");
        assert_eq!(app.boot_diag().len(), 32);

        let metrics = ServerMetrics {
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
        let req = HttpRequestView {
            method: HttpMethod::Get,
            path: "/stats",
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };
        let mut scratch = [0u8; 1024];
        match app.handle_stats(&req, &metrics, &mut scratch) {
            ResponseBody::Dynamic(n) => {
                let s = core::str::from_utf8(&scratch[..n]).expect("utf8");
                assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                let (_, body) = s.split_once("\r\n\r\n").expect("split");
                assert!(body.ends_with("\"}"));
                assert!(body.len() <= 704);
            }
            _ => panic!("worst-case /stats response must not truncate to 500"),
        }
    }

    #[cfg(feature = "builtin-dynamic")]
    #[test]
    fn med03_head_fallback_500_has_no_body() {
        let app = BaoHttpApp::with_defaults();
        let metrics = ServerMetrics::default();
        let req = HttpRequestView {
            method: HttpMethod::Head,
            path: "/stats",
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };
        let mut tiny_scratch = [0u8; 8];
        match app.handle_stats(&req, &metrics, &mut tiny_scratch) {
            ResponseBody::Static(resp) => {
                assert_eq!(resp, HTTPS_FALLBACK_500_HEAD);
                let s = core::str::from_utf8(resp).expect("utf8");
                assert!(s.starts_with("HTTP/1.1 500 Internal Server Error\r\n"));
                let (_, body) = s.split_once("\r\n\r\n").expect("split");
                assert!(body.is_empty(), "HEAD 500 fallback MUST NOT emit a response body");
            }
            _ => panic!("expected static HTTPS_FALLBACK_500_HEAD on tiny scratch"),
        }
    }

    #[test]
    fn med01_acme_head_fallback_500_head_has_no_body() {
        struct DummyAcme;
        impl AcmeChallengeStore for DummyAcme {
            fn set_http01(&mut self, _token: &[u8], _key_auth: &[u8]) {}
            fn clear_http01(&mut self) {}
            fn get_http01(&self, token: &[u8]) -> Option<&[u8]> {
                (token == b"tok123").then_some(b"tok123.thumbprint".as_slice())
            }
            fn set_alpn01_cert_der(&mut self, _cert_der: &[u8]) {}
            fn clear_alpn01_cert(&mut self) {}
            fn get_alpn01_cert_der(&self) -> Option<&[u8]> {
                None
            }
        }

        let mut app = BaoHttpApp::with_defaults();
        let metrics = ServerMetrics::default();
        let acme = DummyAcme;
        let req = HttpRequestView {
            method: HttpMethod::Head,
            path: "/.well-known/acme-challenge/tok123",
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };
        let mut tiny = [0u8; 8];
        match app.handle(&req, &metrics, &acme, &mut tiny) {
            ResponseBody::Static(resp) => assert_eq!(resp, HTTPS_FALLBACK_500_HEAD),
            _ => panic!("expected ResponseBody::Static(HTTPS_FALLBACK_500_HEAD) on tiny scratch"),
        }
    }

    #[test]
    fn audit66_low02_fallback_500_security_headers_https() {
        // 0. `app::FALLBACK_500_HEAD` MUST alias `HTTPS_FALLBACK_500_HEAD` (with HSTS!).
        assert_eq!(FALLBACK_500_HEAD, HTTPS_FALLBACK_500_HEAD);

        // 1. HTTPS `HTTPS_FALLBACK_500` & `HTTPS_FALLBACK_500_HEAD` carry ALL 5 security headers.
        for (label, raw, expect_body) in [
            ("HTTPS_FALLBACK_500", HTTPS_FALLBACK_500, "Internal Server Error\n"),
            ("HTTPS_FALLBACK_500_HEAD", HTTPS_FALLBACK_500_HEAD, ""),
        ] {
            let s = core::str::from_utf8(raw).expect("utf8");
            let (hdrs, body) = s.split_once("\r\n\r\n").expect("header split");
            assert_eq!(body, expect_body, "{label} body");
            assert!(hdrs.starts_with("HTTP/1.1 500 Internal Server Error\r\n"));
            assert!(hdrs.contains("\r\nContent-Type: text/plain; charset=utf-8\r\n"), "{label}");
            assert!(hdrs.contains("\r\nContent-Length: 22\r\n"), "{label}");
            assert!(hdrs.contains("\r\nCache-Control: no-store\r\n"), "{label}");
            assert!(hdrs.contains("\r\nX-Content-Type-Options: nosniff\r\n"), "{label}");
            assert!(hdrs.contains("\r\nX-Frame-Options: DENY\r\n"), "{label}");
            assert!(hdrs.contains("\r\nReferrer-Policy: no-referrer\r\n"), "{label}");
            assert!(
                hdrs.contains("\r\nStrict-Transport-Security: max-age=31536000\r\n"),
                "{label}"
            );
            assert!(hdrs.ends_with("\r\nConnection: close"), "{label}");
        }

        // Verify `BaoHttpApp` GET overflow returns `HTTPS_FALLBACK_500` with all 5 headers.
        #[cfg(feature = "builtin-dynamic")]
        {
            let app = BaoHttpApp::with_defaults();
            let metrics = ServerMetrics::default();
            let req_get = HttpRequestView {
                method: HttpMethod::Get,
                path: "/stats",
                accept_brotli: false,
                accept_gzip: false,
                if_none_match: None,
                keep_alive: true,
                body: &[],
            };
            let mut tiny = [0u8; 8];
            match app.handle_stats(&req_get, &metrics, &mut tiny) {
                ResponseBody::Static(resp) => assert_eq!(resp, HTTPS_FALLBACK_500),
                _ => panic!("expected static HTTPS_FALLBACK_500 on tiny scratch"),
            }
        }

        // 2. HTTPS dynamic responses (`304`, `404`, `405`, `write_parse_error`, `write_error_response`)
        //    all carry full `HTTPS_SECURITY_HEADERS`.
        let mut scratch = [0u8; 512];
        let n304 = write_304_into(&mut scratch, true, "\"etag1\"", "public, max-age=3600", true)
            .expect("304 fits");
        let s304 = core::str::from_utf8(&scratch[..n304]).expect("utf8");
        assert!(s304.contains(HTTPS_SECURITY_HEADERS), "304 missing HTTPS headers: {s304}");

        let ResponseBody::Dynamic(n404) = handle_not_found(true, false, &mut scratch) else {
            panic!("expected Dynamic 404");
        };
        assert!(
            core::str::from_utf8(&scratch[..n404])
                .unwrap()
                .contains(HTTPS_SECURITY_HEADERS)
        );

        let ResponseBody::Dynamic(n405) = handle_method_not_allowed(true, &mut scratch) else {
            panic!("expected Dynamic 405");
        };
        assert!(
            core::str::from_utf8(&scratch[..n405])
                .unwrap()
                .contains(HTTPS_SECURITY_HEADERS)
        );

        let npe = write_parse_error(ParseError::MethodNotAllowed, &mut scratch);
        assert!(
            core::str::from_utf8(&scratch[..npe])
                .unwrap()
                .contains(HTTPS_SECURITY_HEADERS)
        );

        let ner = write_error_response(503, "Service Unavailable", false, &mut scratch);
        assert!(
            core::str::from_utf8(&scratch[..ner])
                .unwrap()
                .contains(HTTPS_SECURITY_HEADERS)
        );
    }
}
