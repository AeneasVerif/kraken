//! Zero-alloc 1 Hz pre-rendered snapshot cache (`CachedStatusSnapshots`).
//!
//! Ensures that even under 1,000+ req/s Hacker News front-page bursts to `/`,
//! `/status`, `/status.json`, or `/status.txt`, hardware telemetry is sampled and
//! formatted **at most once per second**, and responses serve O(1) zero-copy from
//! fixed static buffers.

use bao_traits::{HttpMethod, HttpRequestView, ResponseBody, ServerMetrics};

use crate::buf::{BufFull, ScratchBuf};
use crate::html::{
    HTML_FOOTER_MARKER, push_conn_info_html, render_home_html_pq, render_status_html_pq,
};
use crate::http::{
    StatusRoute, dynamic_or_500, fallback_500, frame_in_place, frame_slice, match_status_request,
    write_200_headers_into, write_405,
};
use crate::json::{render_stats_json, render_stats_json_with_pq, render_status_json_pq};
use crate::text::{push_conn_info_text, render_status_text_pq};
use crate::{ConnInfo, HwStatusInput};

pub const DEFAULT_REFRESH_INTERVAL_MS: u64 = 1_000;
pub const DEFAULT_STATS_TTL_MS: u64 = 10;
pub const HOME_HTTP_CAP: usize = 1536;
pub const JSON_HTTP_CAP: usize = 2560;
pub const TEXT_HTTP_CAP: usize = 2048;
pub const HTML_HTTP_CAP: usize = 3072;
pub const STATS_HTTP_CAP: usize = 1024;

type SlotRenderFn = fn(&ServerMetrics, &HwStatusInput, u16, &mut [u8]) -> Result<usize, BufFull>;

struct CachedSlot<const CAP: usize> {
    buf: [u8; CAP],
    start: u16,
    end: u16,
}

impl<const CAP: usize> CachedSlot<CAP> {
    const fn new() -> Self {
        Self {
            buf: [0u8; CAP],
            start: 0,
            end: 0,
        }
    }

    #[inline]
    fn http(&self) -> &[u8] {
        self.buf
            .get(usize::from(self.start)..usize::from(self.end))
            .unwrap_or(&[])
    }

    #[inline]
    fn body(&self, route: StatusRoute) -> &[u8] {
        self.buf
            .get(route.ka_hdr_reserve()..usize::from(self.end))
            .unwrap_or(&[])
    }

    #[inline]
    fn refresh(&mut self, route: StatusRoute, metrics: &ServerMetrics, hw: &HwStatusInput, pq_pm: u16, render: SlotRenderFn) {
        (self.start, self.end) = refresh_slot(&mut self.buf, route, metrics, hw, pq_pm, render);
    }
}

/// Zero-allocation 1 Hz pre-rendered HTTP/1.1 snapshot cache for `/`,
/// `/status.json`, `/status.txt`, and `/status` HTML.
pub struct CachedStatusSnapshots {
    home: CachedSlot<HOME_HTTP_CAP>,
    json: CachedSlot<JSON_HTTP_CAP>,
    text: CachedSlot<TEXT_HTTP_CAP>,
    html: CachedSlot<HTML_HTTP_CAP>,

    refresh_interval_ms: u64,
    last_refresh_ms: u64,
    refresh_count: u64,
    valid: bool,
}

impl Default for CachedStatusSnapshots {
    fn default() -> Self {
        Self::new()
    }
}

macro_rules! slot_accessors {
    ($(($field:ident, $http_fn:ident, $body_fn:ident, $route:ident)),+ $(,)?) => {
        $(
            #[inline]
            pub fn $http_fn(&self) -> &[u8] { self.$field.http() }
            #[inline]
            pub fn $body_fn(&self) -> &[u8] { self.$field.body(StatusRoute::$route) }
        )+
    };
}

impl CachedStatusSnapshots {
    /// Create a new 1 Hz (`1000 ms`) snapshot cache with zero heap allocation.
    pub const fn new() -> Self {
        Self::with_interval_ms(DEFAULT_REFRESH_INTERVAL_MS)
    }

    /// Create a snapshot cache with a custom minimum refresh interval in milliseconds.
    pub const fn with_interval_ms(refresh_interval_ms: u64) -> Self {
        Self {
            home: CachedSlot::new(),
            json: CachedSlot::new(),
            text: CachedSlot::new(),
            html: CachedSlot::new(),
            refresh_interval_ms,
            last_refresh_ms: 0,
            refresh_count: 0,
            valid: false,
        }
    }

    /// Returns `true` if `path` (ignoring any `?query` suffix) matches one of the
    /// 1 Hz cached status routes (`/`, `/status`, `/status.json`, `/status.txt`).
    #[inline]
    pub fn is_cached_route(path: &str) -> bool {
        let base = path.split_once('?').map_or(path, |(p, _)| p);
        matches!(base, "/" | "/status" | "/status.json" | "/status.txt")
    }

    /// Returns `true` if no snapshot has been rendered yet, the clock moved backward
    /// (`Helium #48 9C-L1`), or at least `refresh_interval_ms` have elapsed since the last refresh.
    #[inline]
    pub const fn is_refresh_due(&self, now_ms: u64) -> bool {
        !self.valid
            || now_ms < self.last_refresh_ms
            || now_ms - self.last_refresh_ms >= self.refresh_interval_ms
    }

    #[inline]
    pub const fn is_valid(&self) -> bool {
        self.valid
    }

    #[inline]
    pub const fn last_refresh_ms(&self) -> u64 {
        self.last_refresh_ms
    }

    #[inline]
    pub const fn refresh_count(&self) -> u64 {
        self.refresh_count
    }

    /// Lazily invoke `sampler` and re-render all 4 HTTP responses at most once per
    /// `refresh_interval_ms` (default 1 Hz). Returns `true` if a refresh occurred.
    pub fn refresh_if_due<F>(&mut self, now_ms: u64, sampler: F) -> bool
    where
        F: FnOnce() -> (ServerMetrics, HwStatusInput),
    {
        if !self.is_refresh_due(now_ms) {
            return false;
        }
        let (metrics, hw) = sampler();
        self.force_refresh(now_ms, &metrics, &hw);
        true
    }

    /// Convenience variant of [`refresh_if_due`](Self::refresh_if_due) when the caller
    /// already holds `&ServerMetrics` and `&HwStatusInput`.
    pub fn refresh_if_due_ref(
        &mut self,
        now_ms: u64,
        metrics: &ServerMetrics,
        hw: &HwStatusInput,
    ) -> bool {
        if !self.is_refresh_due(now_ms) {
            return false;
        }
        self.force_refresh(now_ms, metrics, hw);
        true
    }

    /// Unconditionally re-render `/`, `/status.json`, `/status.txt`, and `/status` HTML into the cache.
    pub fn force_refresh(&mut self, now_ms: u64, metrics: &ServerMetrics, hw: &HwStatusInput) {
        let pq_pm = hw.pq_permille(metrics);
        self.home.refresh(StatusRoute::Home, metrics, hw, pq_pm, render_home_html_pq);
        self.json.refresh(StatusRoute::Json, metrics, hw, pq_pm, render_status_json_pq);
        self.text.refresh(StatusRoute::Text, metrics, hw, pq_pm, |m, h, pq, b| {
            render_status_text_pq(m, h, None, pq, b)
        });
        self.html.refresh(StatusRoute::Html, metrics, hw, pq_pm, |m, h, pq, b| {
            render_status_html_pq(m, h, None, pq, b)
        });

        self.last_refresh_ms = now_ms;
        self.refresh_count = self.refresh_count.saturating_add(1);
        self.valid = true;
    }

    slot_accessors!(
        (home, home_http, home_body, Home),
        (json, json_http, json_body, Json),
        (text, text_http, text_body, Text),
        (html, html_http, html_body, Html),
    );

    /// Serve `/`, `/status`, `/status.json`, or `/status.txt` from the 1 Hz cache.
    ///
    /// - Returns `None` for non-status paths.
    /// - For `GET`/`HEAD` with `keep_alive` and no per-request `conn` suffix, returns
    ///   zero-copy `ResponseBody::Prebaked` directly out of the cached fixed buffer.
    /// - When `conn` is `Some` on `/status` or `/status.txt`, splices only the tiny
    ///   per-request connection line into `scratch` without re-sampling hardware.
    pub fn serve_cached<'a>(
        &'a self,
        req: &HttpRequestView<'_>,
        conn: Option<&ConnInfo<'_>>,
        scratch: &mut [u8],
    ) -> Option<ResponseBody<'a>> {
        let (route, head_only) = match match_status_request(req, scratch)? {
            Ok(r) => r,
            Err(resp) => return Some(resp),
        };
        if !self.valid {
            return Some(fallback_500(head_only));
        }

        let (full, start) = match route {
            StatusRoute::Home => (self.home.http(), self.home.start),
            StatusRoute::Json => (self.json.http(), self.json.start),
            StatusRoute::Text => (self.text.http(), self.text.start),
            StatusRoute::Html => (self.html.http(), self.html.start),
        };
        let hdr_len = route.ka_hdr_reserve().saturating_sub(usize::from(start));
        let Some(body) = full.get(hdr_len..).filter(|b| !b.is_empty()) else {
            return Some(fallback_500(head_only));
        };

        if let Some(c) = conn {
            let splice: Option<(usize, fn(&mut ScratchBuf<'_>, &ConnInfo<'_>))> = match route {
                StatusRoute::Text => Some((body.len(), push_conn_info_text)),
                StatusRoute::Html => Some((
                    body.strip_suffix(HTML_FOOTER_MARKER.as_bytes())
                        .map_or(body.len(), <[u8]>::len),
                    push_conn_info_html,
                )),
                StatusRoute::Home | StatusRoute::Json => None,
            };
            if let Some((split, push_conn)) = splice {
                return Some(serve_spliced_with_conn(
                    body, split, route, c, push_conn, req.keep_alive, head_only, scratch,
                ));
            }
        }

        Some(serve_plain_cached(full, hdr_len, route, req.keep_alive, head_only, scratch))
    }
}

/// Zero-allocation, fixed-buffer pre-rendered `/stats` JSON + HTTP/1.1 cache.
///
/// Keeps `/stats` fresh at 100 Hz (default `10 ms` TTL) **and** immediately invalidates
/// whenever `active_conns`, `inflight_handshakes`, `cert_expires_unix`, or `boot_diag`
/// changes, while serving repeated keep-alive bursts zero-copy from a static buffer.
pub struct CachedStatsJson {
    slot: CachedSlot<STATS_HTTP_CAP>,
    ttl_ms: u64,
    cached_at_ms: u64,
    cached_cert_expires_unix: u64,
    cached_handshakes_pq: u64,
    refresh_count: u64,
    hit_count: u64,
    cached_boot_diag_hash: u32,
    cached_active_conns: u16,
    cached_inflight_handshakes: u16,
    cached_boot_diag_len: u16,
    cached_pq_mode: u8, // 0 = omitted, 1 = disabled, 2 = enabled
    valid: bool,
}

impl Default for CachedStatsJson {
    fn default() -> Self {
        Self::new()
    }
}

impl CachedStatsJson {
    /// Create a new `/stats` cache with the default `10 ms` (100 Hz) TTL and zero heap allocation.
    pub const fn new() -> Self {
        Self::with_ttl_ms(DEFAULT_STATS_TTL_MS)
    }

    /// Create a `/stats` cache with a custom TTL in milliseconds (`0` disables time caching).
    pub const fn with_ttl_ms(ttl_ms: u64) -> Self {
        Self {
            slot: CachedSlot::new(),
            ttl_ms,
            cached_at_ms: 0,
            cached_cert_expires_unix: 0,
            cached_handshakes_pq: 0,
            refresh_count: 0,
            hit_count: 0,
            cached_boot_diag_hash: 0,
            cached_active_conns: 0,
            cached_inflight_handshakes: 0,
            cached_boot_diag_len: 0,
            cached_pq_mode: 0,
            valid: false,
        }
    }

    #[inline]
    pub const fn ttl_ms(&self) -> u64 {
        self.ttl_ms
    }

    #[inline]
    pub const fn is_valid(&self) -> bool {
        self.valid
    }

    #[inline]
    pub const fn cached_at_ms(&self) -> u64 {
        self.cached_at_ms
    }

    #[inline]
    pub const fn refresh_count(&self) -> u64 {
        self.refresh_count
    }

    #[inline]
    pub const fn hit_count(&self) -> u64 {
        self.hit_count
    }

    /// Force the next request to re-render `/stats`.
    #[inline]
    pub fn invalidate(&mut self) {
        self.valid = false;
    }

    /// Returns `true` if the cached `/stats` snapshot is missing, expired, or any
    /// immediate-invalidation field (`active_conns`, `inflight_handshakes`,
    /// `cert_expires_unix`, or `boot_diag`) changed.
    #[inline]
    pub fn is_refresh_due(&self, now_ms: u64, metrics: &ServerMetrics, boot_diag: &str) -> bool {
        if !self.valid
            || now_ms < self.cached_at_ms
            || now_ms - self.cached_at_ms >= self.ttl_ms
            || metrics.active_conns != self.cached_active_conns
            || metrics.inflight_handshakes != self.cached_inflight_handshakes
            || metrics.cert_expires_unix != self.cached_cert_expires_unix
        {
            return true;
        }
        if boot_diag.len() != usize::from(self.cached_boot_diag_len) {
            return true;
        }
        !boot_diag.is_empty() && fnv1a_32(boot_diag.as_bytes()) != self.cached_boot_diag_hash
    }

    /// Unconditionally render `/stats` JSON + HTTP/1.1 keep-alive headers into the cache.
    #[inline(never)]
    pub fn force_refresh(&mut self, now_ms: u64, metrics: &ServerMetrics, boot_diag: &str) {
        self.update_slot(now_ms, metrics, boot_diag, None);
    }

    #[inline(never)]
    fn update_slot(
        &mut self,
        now_ms: u64,
        metrics: &ServerMetrics,
        boot_diag: &str,
        pq: Option<(u64, bool)>,
    ) {
        let (start, end) = refresh_stats_slot_pq(&mut self.slot.buf, metrics, boot_diag, pq);
        let (pq_mode, pq_count) = pq_cache_key(pq);
        self.slot.start = start;
        self.slot.end = end;
        self.cached_at_ms = now_ms;
        self.cached_active_conns = metrics.active_conns;
        self.cached_inflight_handshakes = metrics.inflight_handshakes;
        self.cached_cert_expires_unix = metrics.cert_expires_unix;
        self.cached_handshakes_pq = pq_count;
        self.cached_pq_mode = pq_mode;
        self.cached_boot_diag_len = boot_diag.len().min(usize::from(u16::MAX)) as u16;
        self.cached_boot_diag_hash = fnv1a_32(boot_diag.as_bytes());
        self.refresh_count = self.refresh_count.saturating_add(1);
        self.valid = end > start;
    }

    /// Re-render `/stats` only if [`is_refresh_due`](Self::is_refresh_due) is `true`.
    /// Returns `true` if a refresh occurred, `false` on a cache hit.
    #[inline]
    pub fn refresh_if_due(
        &mut self,
        now_ms: u64,
        metrics: &ServerMetrics,
        boot_diag: &str,
    ) -> bool {
        if self.is_refresh_due(now_ms, metrics, boot_diag) {
            self.force_refresh(now_ms, metrics, boot_diag);
            true
        } else {
            self.hit_count = self.hit_count.saturating_add(1);
            false
        }
    }

    /// Complete pre-framed HTTP/1.1 `200 OK` (`Connection: keep-alive`) response bytes.
    #[inline]
    pub fn http_response(&self) -> &[u8] {
        if !self.valid {
            return &[];
        }
        self.slot.http()
    }

    /// Pre-framed HTTP/1.1 `200 OK` (`Connection: keep-alive`) headers only (for `HEAD`).
    #[inline]
    pub fn http_headers(&self) -> &[u8] {
        if !self.valid {
            return &[];
        }
        self.slot
            .buf
            .get(usize::from(self.slot.start)..StatusRoute::Json.ka_hdr_reserve())
            .unwrap_or(&[])
    }

    /// Raw `/stats` JSON body bytes.
    #[inline]
    pub fn json_body(&self) -> &[u8] {
        if !self.valid {
            return &[];
        }
        self.slot.body(StatusRoute::Json)
    }

    /// Refresh if due and return a zero-copy borrowed slice of the `/stats` JSON body.
    #[inline]
    pub fn get_json(&mut self, now_ms: u64, metrics: &ServerMetrics, boot_diag: &str) -> &[u8] {
        self.refresh_if_due(now_ms, metrics, boot_diag);
        self.json_body()
    }

    /// Refresh if due and return a zero-copy borrowed slice of the full HTTP/1.1 keep-alive response.
    #[inline]
    pub fn get_http(&mut self, now_ms: u64, metrics: &ServerMetrics, boot_diag: &str) -> &[u8] {
        self.refresh_if_due(now_ms, metrics, boot_diag);
        self.http_response()
    }

    /// Refresh if due and copy the framed HTTP/1.1 `200 OK` `/stats` response into `scratch`.
    ///
    /// For `keep_alive == true`, performs a single `memcpy` from the pre-rendered buffer
    /// (zero integer or header formatting on cache hit).
    pub fn copy_http_into(
        &mut self,
        now_ms: u64,
        metrics: &ServerMetrics,
        boot_diag: &str,
        keep_alive: bool,
        head_only: bool,
        scratch: &mut [u8],
    ) -> Result<usize, BufFull> {
        self.refresh_if_due(now_ms, metrics, boot_diag);
        if !self.valid {
            return Err(BufFull);
        }
        if keep_alive {
            let src = if head_only {
                self.http_headers()
            } else {
                self.http_response()
            };
            let dst = scratch.get_mut(..src.len()).ok_or(BufFull)?;
            dst.copy_from_slice(src);
            return Ok(src.len());
        }
        frame_slice(StatusRoute::Json, self.json_body(), false, head_only, scratch)
    }

    /// Serve `GET`/`HEAD /stats` with zero-copy `ResponseBody::Prebaked` on keep-alive.
    pub fn serve_stats<'a>(
        &'a mut self,
        req: &HttpRequestView<'_>,
        now_ms: u64,
        metrics: &ServerMetrics,
        boot_diag: &str,
        scratch: &mut [u8],
    ) -> ResponseBody<'a> {
        self.serve_stats_inner(req, now_ms, metrics, boot_diag, None, scratch)
    }

    /// Serve `GET`/`HEAD /stats` including live `X25519MLKEM768` PQ handshake telemetry.
    #[allow(clippy::too_many_arguments)]
    pub fn serve_stats_with_pq<'a>(
        &'a mut self,
        req: &HttpRequestView<'_>,
        now_ms: u64,
        metrics: &ServerMetrics,
        boot_diag: &str,
        handshakes_pq: u64,
        pq_enabled: bool,
        scratch: &mut [u8],
    ) -> ResponseBody<'a> {
        self.serve_stats_inner(
            req,
            now_ms,
            metrics,
            boot_diag,
            Some((handshakes_pq, pq_enabled)),
            scratch,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn serve_stats_inner<'a>(
        &'a mut self,
        req: &HttpRequestView<'_>,
        now_ms: u64,
        metrics: &ServerMetrics,
        boot_diag: &str,
        pq: Option<(u64, bool)>,
        scratch: &mut [u8],
    ) -> ResponseBody<'a> {
        if req.method != HttpMethod::Get && req.method != HttpMethod::Head {
            return write_405(req.keep_alive, scratch);
        }
        let head_only = req.method == HttpMethod::Head;
        let (pq_mode, pq_count) = pq_cache_key(pq);
        if self.is_refresh_due(now_ms, metrics, boot_diag)
            || self.cached_pq_mode != pq_mode
            || self.cached_handshakes_pq != pq_count
        {
            self.update_slot(now_ms, metrics, boot_diag, pq);
        } else {
            self.hit_count = self.hit_count.saturating_add(1);
        }
        if !self.valid {
            return fallback_500(head_only);
        }
        let hdr_len = StatusRoute::Json
            .ka_hdr_reserve()
            .saturating_sub(usize::from(self.slot.start));
        serve_plain_cached(
            self.slot.http(),
            hdr_len,
            StatusRoute::Json,
            req.keep_alive,
            head_only,
            scratch,
        )
    }
}

#[inline]
const fn pq_cache_key(pq: Option<(u64, bool)>) -> (u8, u64) {
    match pq {
        None => (0, 0),
        Some((c, false)) => (1, c),
        Some((c, true)) => (2, c),
    }
}

#[inline]
fn fnv1a_32(bytes: &[u8]) -> u32 {
    let mut h: u32 = 0x811c_9dc5;
    for &b in bytes {
        h ^= u32::from(b);
        h = h.wrapping_mul(0x0100_0193);
    }
    h
}

#[inline(never)]
fn finalize_cached_slot(
    buf: &mut [u8],
    route: StatusRoute,
    hdr_reserve: usize,
    body_len: usize,
) -> Option<(u16, u16)> {
    let hdr_len = route.hdr_len(body_len, true);
    let s = hdr_reserve.checked_sub(hdr_len)?;
    let total_end = hdr_reserve.checked_add(body_len)?;
    if total_end > buf.len() || total_end > usize::from(u16::MAX) {
        return None;
    }
    let mut w = ScratchBuf::new(buf.get_mut(s..hdr_reserve)?);
    write_200_headers_into(&mut w, route, body_len, true);
    w.finish().ok()?;
    Some((s as u16, total_end as u16))
}

#[inline(never)]
fn refresh_stats_slot_pq(
    buf: &mut [u8],
    metrics: &ServerMetrics,
    boot_diag: &str,
    pq: Option<(u64, bool)>,
) -> (u16, u16) {
    let hdr_reserve = StatusRoute::Json.ka_hdr_reserve();
    let Some(body_len) = buf.get_mut(hdr_reserve..).and_then(|body_buf| match pq {
        Some((handshakes_pq, pq_enabled)) => {
            render_stats_json_with_pq(metrics, boot_diag, handshakes_pq, pq_enabled, body_buf).ok()
        }
        None => render_stats_json(metrics, boot_diag, body_buf).ok(),
    }) else {
        return (0, 0);
    };
    finalize_cached_slot(buf, StatusRoute::Json, hdr_reserve, body_len).unwrap_or((0, 0))
}

#[inline(never)]
fn refresh_slot(
    buf: &mut [u8],
    route: StatusRoute,
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    pq_pm: u16,
    render: SlotRenderFn,
) -> (u16, u16) {
    let hdr_reserve = route.ka_hdr_reserve();
    let Some(body_len) = buf
        .get_mut(hdr_reserve..)
        .and_then(|body_buf| render(metrics, hw, pq_pm, body_buf).ok())
    else {
        return (0, 0);
    };
    finalize_cached_slot(buf, route, hdr_reserve, body_len).unwrap_or((0, 0))
}

#[inline(never)]
fn serve_plain_cached<'a>(
    full: &'a [u8],
    hdr_len: usize,
    route: StatusRoute,
    keep_alive: bool,
    head_only: bool,
    scratch: &mut [u8],
) -> ResponseBody<'a> {
    let Some((hdr, body)) = full.split_at_checked(hdr_len) else {
        return fallback_500(head_only);
    };
    if full.is_empty() {
        return fallback_500(head_only);
    }
    if keep_alive {
        return ResponseBody::Prebaked(if head_only { hdr } else { full });
    }
    dynamic_or_500(frame_slice(route, body, false, head_only, scratch), head_only)
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn serve_spliced_with_conn(
    cached_body: &[u8],
    split: usize,
    route: StatusRoute,
    conn: &ConnInfo<'_>,
    push_conn: fn(&mut ScratchBuf<'_>, &ConnInfo<'_>),
    keep_alive: bool,
    head_only: bool,
    scratch: &mut [u8],
) -> ResponseBody<'static> {
    let (head, tail) = cached_body
        .split_at_checked(split)
        .unwrap_or((cached_body, &[]));
    let mut w = ScratchBuf::new(scratch);
    w.push_bytes(head);
    push_conn(&mut w, conn);
    w.push_bytes(tail);
    let res = w
        .finish()
        .and_then(|body_len| frame_in_place(route, keep_alive, head_only, scratch, body_len));
    dynamic_or_500(res, head_only)
}

#[cfg(test)]
mod tests {
    use bao_traits::HttpMethod;

    use crate::http::{FALLBACK_500, FALLBACK_500_HEAD};

    use super::*;

    #[test]
    fn empty_cached_slot_returns_fallback_500_even_with_conn_info() {
        let mut cache = CachedStatusSnapshots::new();
        cache.force_refresh(1_000, &ServerMetrics::default(), &HwStatusInput::const_default());
        // Simulate a slot whose refresh failed (start=0, end=0) or whose body is empty.
        cache.text.start = 0;
        cache.text.end = 0;
        cache.html.start = 0;
        cache.html.end = StatusRoute::Html.ka_hdr_reserve() as u16;

        let conn = ConnInfo {
            tls_version: "TLS 1.3",
            kx_group: "X25519",
            cipher: "TLS_AES_128_GCM_SHA256",
            resumed: false,
            encoding: "identity",
        };
        let mut scratch = [0u8; 4096];

        for path in ["/status.txt", "/status"] {
            let req = HttpRequestView {
                method: HttpMethod::Get,
                path,
                accept_brotli: false,
                accept_gzip: false,
                if_none_match: None,
                keep_alive: true,
                body: &[],
            };
            let resp = cache
                .serve_cached(&req, Some(&conn), &mut scratch)
                .expect("status route match");
            match resp {
                ResponseBody::Prebaked(b) => assert_eq!(b, FALLBACK_500),
                _ => panic!("expected FALLBACK_500 for empty cached slot on {path}"),
            }
        }
    }

    #[test]
    fn cached_stats_json_ttl_and_immediate_invalidation() {
        let mut cache = CachedStatsJson::new();
        assert_eq!(cache.ttl_ms(), DEFAULT_STATS_TTL_MS);
        assert!(!cache.is_valid());

        let mut m = ServerMetrics {
            uptime_ms: 1_000,
            active_conns: 8,
            max_conns: 64,
            inflight_handshakes: 1,
            bio_queue_depth: 0,
            handshakes_full: 100,
            handshakes_resumed: 200,
            requests_total: 1_000,
            bytes_tx_total: 500_000,
            cert_expires_unix: 1_800_000_000,
            ..ServerMetrics::default()
        };

        let mut scratch = [0u8; 1024];
        let req_get = HttpRequestView {
            method: HttpMethod::Get,
            path: "/stats",
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };

        // Initial fill at t=1000ms
        match cache.serve_stats(&req_get, 1_000, &m, "", &mut scratch) {
            ResponseBody::Prebaked(raw) => {
                assert!(raw.starts_with(b"HTTP/1.1 200 OK\r\n"));
                let v: serde_json::Value =
                    serde_json::from_slice(cache.json_body()).expect("valid JSON");
                assert_eq!(v["requests_total"], 1_000);
                assert_eq!(v["active_conns"], 8);
            }
            _ => panic!("expected zero-copy Prebaked on keep-alive GET /stats"),
        }
        assert_eq!(cache.refresh_count(), 1);
        assert_eq!(cache.hit_count(), 0);

        // Repeated flood within 10ms TTL serves cache hits without re-formatting
        for dt in 1..DEFAULT_STATS_TTL_MS {
            m.requests_total += 1;
            m.uptime_ms = 1_000 + dt;
            match cache.serve_stats(&req_get, 1_000 + dt, &m, "", &mut scratch) {
                ResponseBody::Prebaked(raw) => assert!(!raw.is_empty()),
                _ => panic!("expected Prebaked cache hit"),
            }
        }
        assert_eq!(cache.refresh_count(), 1);
        assert_eq!(cache.hit_count(), DEFAULT_STATS_TTL_MS - 1);

        // At t=1000 + ttl_ms -> refreshes!
        m.requests_total += 1;
        m.uptime_ms = 1_000 + DEFAULT_STATS_TTL_MS;
        let _ = cache.serve_stats(&req_get, m.uptime_ms, &m, "", &mut scratch);
        assert_eq!(cache.refresh_count(), 2);
        let v: serde_json::Value = serde_json::from_slice(cache.json_body()).expect("valid JSON");
        assert_eq!(v["requests_total"], m.requests_total);

        // Immediate invalidation on active_conns change (even at same timestamp)
        m.active_conns = 9;
        let _ = cache.serve_stats(&req_get, m.uptime_ms, &m, "", &mut scratch);
        assert_eq!(cache.refresh_count(), 3);

        // Immediate invalidation on inflight_handshakes change
        m.inflight_handshakes = 2;
        let _ = cache.serve_stats(&req_get, m.uptime_ms, &m, "", &mut scratch);
        assert_eq!(cache.refresh_count(), 4);

        // Immediate invalidation on cert_expires_unix change
        m.cert_expires_unix += 86_400;
        let _ = cache.serve_stats(&req_get, m.uptime_ms, &m, "", &mut scratch);
        assert_eq!(cache.refresh_count(), 5);

        // Immediate invalidation on boot_diag change
        let _ = cache.serve_stats(&req_get, m.uptime_ms, &m, "diag-1", &mut scratch);
        assert_eq!(cache.refresh_count(), 6);
        // Same boot_diag hits cache
        let _ = cache.serve_stats(&req_get, m.uptime_ms, &m, "diag-1", &mut scratch);
        assert_eq!(cache.refresh_count(), 6);

        // HEAD keep-alive returns headers only, zero-copy
        let req_head = HttpRequestView {
            method: HttpMethod::Head,
            ..req_get
        };
        let expected_hdr_len = cache.http_headers().len();
        match cache.serve_stats(&req_head, m.uptime_ms, &m, "diag-1", &mut scratch) {
            ResponseBody::Prebaked(hdr) => {
                assert!(hdr.starts_with(b"HTTP/1.1 200 OK\r\n"));
                assert!(hdr.ends_with(b"\r\n\r\n"));
                assert_eq!(hdr.len(), expected_hdr_len);
            }
            _ => panic!("expected Prebaked HEAD headers"),
        }

        // Connection: close frames into scratch with Connection: close
        let req_close = HttpRequestView {
            keep_alive: false,
            ..req_get
        };
        match cache.serve_stats(&req_close, m.uptime_ms, &m, "diag-1", &mut scratch) {
            ResponseBody::Dynamic(n) => {
                let s = core::str::from_utf8(&scratch[..n]).expect("utf8");
                assert!(s.contains("Connection: close\r\n\r\n"));
                assert!(s.ends_with('}'));
            }
            _ => panic!("expected Dynamic close response"),
        }

        // copy_http_into matches prebaked keep-alive response byte-for-byte
        let n = cache
            .copy_http_into(m.uptime_ms, &m, "diag-1", true, false, &mut scratch)
            .expect("copy_http_into fits");
        assert_eq!(&scratch[..n], cache.http_response());

        // POST -> 405 Method Not Allowed (shared `write_405` per Elegance #1 QW-6)
        let req_post = HttpRequestView {
            method: HttpMethod::Post,
            ..req_get
        };
        match cache.serve_stats(&req_post, m.uptime_ms, &m, "diag-1", &mut scratch) {
            ResponseBody::Dynamic(n) => {
                assert!(scratch[..n].starts_with(b"HTTP/1.1 405 Method Not Allowed\r\n"));
            }
            _ => panic!("expected Dynamic 405"),
        }
    }

    #[test]
    fn cached_stats_json_handles_max_metrics_without_overflow() {
        let mut cache = CachedStatsJson::new();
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
        cache.force_refresh(u64::MAX, &m, "0123456789abcdef0123456789abcdef");
        assert!(cache.is_valid());
        let body = cache.json_body();
        let v: serde_json::Value = serde_json::from_slice(body).expect("valid max stats JSON");
        assert_eq!(v["uptime_ms"], u64::MAX);
        assert_eq!(v["cert_expires_unix"], u64::MAX);
        assert!(cache.http_response().len() <= STATS_HTTP_CAP);
        assert!(
            core::mem::size_of::<CachedStatsJson>() <= 1120,
            "CachedStatsJson RAM unexpectedly large: {} B",
            core::mem::size_of::<CachedStatsJson>()
        );

        // Exhaustive tiny-scratch check for copy_http_into (zero panics)
        let mut scratch = [0u8; 1024];
        let full_len = cache.http_response().len();
        for len in 0..full_len {
            assert_eq!(
                cache.copy_http_into(
                    u64::MAX,
                    &m,
                    "0123456789abcdef0123456789abcdef",
                    true,
                    false,
                    &mut scratch[..len]
                ),
                Err(BufFull)
            );
        }
        assert_eq!(
            cache.copy_http_into(
                u64::MAX,
                &m,
                "0123456789abcdef0123456789abcdef",
                true,
                false,
                &mut scratch[..full_len]
            ),
            Ok(full_len)
        );
    }

    #[test]
    fn helium48_9c_l1_backward_clock_jump_and_helium51_low03_head_500() {
        let mut cache = CachedStatusSnapshots::new();
        // HEAD on uninitialized cache must return FALLBACK_500_HEAD (headers only, zero body).
        let head_req = HttpRequestView {
            method: HttpMethod::Head,
            path: "/status.json",
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };
        let mut scratch = [0u8; 512];
        assert!(matches!(
            cache.serve_cached(&head_req, None, &mut scratch),
            Some(ResponseBody::Prebaked(b)) if b == FALLBACK_500_HEAD
        ));

        cache.force_refresh(10_000, &ServerMetrics::default(), &HwStatusInput::const_default());
        assert!(!cache.is_refresh_due(10_500));
        assert!(cache.is_refresh_due(11_000));
        // Backward clock jump MUST trigger refresh immediately!
        assert!(cache.is_refresh_due(9_999));
        assert!(cache.is_refresh_due(0));
    }

    #[test]
    fn is_cached_route_matches_status_paths_with_optional_query() {
        for p in [
            "/",
            "/?ref=hn",
            "/status",
            "/status?fmt=1",
            "/status.json",
            "/status.json?pretty=0",
            "/status.txt",
            "/status.txt?v=2",
        ] {
            assert!(CachedStatusSnapshots::is_cached_route(p), "expected cached route: {p}");
        }
        for p in [
            "/stats",
            "/stats?x=1",
            "/src",
            "/status/",
            "/status2",
            "/status.json.bak",
            "/robots.txt",
            "",
        ] {
            assert!(!CachedStatusSnapshots::is_cached_route(p), "expected non-cached route: {p}");
        }
    }

    #[test]
    fn audit87_low03_force_refresh_resets_pq_cache_metadata() {
        let mut cache = CachedStatsJson::new();
        let m = ServerMetrics {
            uptime_ms: 1_000,
            ..ServerMetrics::default()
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

        // 1. Populate with PQ telemetry (pq_mode=2, handshakes_pq=7).
        let _ = cache.serve_stats_with_pq(&req, 1_000, &m, "", 7, true, &mut scratch);
        assert_eq!(cache.refresh_count(), 1);
        let body_pq = core::str::from_utf8(cache.json_body()).expect("utf8");
        assert!(body_pq.contains("\"handshakes_pq\":7"));

        // 2. Call non-PQ `force_refresh` at same timestamp -> overwrites buffer with non-PQ JSON
        //    and MUST reset `cached_pq_mode = 0` and `cached_handshakes_pq = 0`.
        cache.force_refresh(1_000, &m, "");
        assert_eq!(cache.refresh_count(), 2);
        let body_plain = core::str::from_utf8(cache.json_body()).expect("utf8");
        assert!(!body_plain.contains("handshakes_pq"));

        // 3. Subsequent `serve_stats_with_pq(..., 7, true)` within TTL MUST NOT serve the stale
        //    non-PQ buffer — it must detect `cached_pq_mode != 2` and refresh!
        let _ = cache.serve_stats_with_pq(&req, 1_001, &m, "", 7, true, &mut scratch);
        assert_eq!(cache.refresh_count(), 3);
        let body_pq2 = core::str::from_utf8(cache.json_body()).expect("utf8");
        assert!(body_pq2.contains("\"handshakes_pq\":7"));
    }
}
