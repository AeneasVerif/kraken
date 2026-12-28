//! Unified zero-alloc demo `AppHandler` routing:
//! - `/.well-known/acme-challenge/*` -> ACME HTTP-01 fallback (never breakable)
//! - `/src*` -> embedded self-hosted `/src/` browser & `/src.tar.gz` (when `embed-source` enabled)
//! - `/stats`, `/status`, `/status.json`, `/status.txt` -> live telemetry (never breakable)
//! - Optional `BaoVfs` lookup (`/` -> `/index.html`, any other path -> RRAM `/` or SRAM `/tmp/`)
//! - Fallback: built-in `/` status page, `/robots.txt`, `/favicon.svg`, 404/405.

#[cfg(feature = "ssh")]
use alloc::vec::Vec;

use bao_traits::{
    AcmeChallengeStore, AppHandler, HttpRequestView, ResponseBody, ServerMetrics,
};
#[cfg(feature = "ssh")]
use bao_traits::HttpMethod;
#[cfg(feature = "ssh")]
use bao_traits::http_util::{
    HTTPS_FALLBACK_500, HTTPS_FALLBACK_500_HEAD, HTTPS_SECURITY_HEADERS, ScratchBuf, etag_matches,
    write_304_into, write_https_405_into,
};
use http_core::BaoHttpApp;
use status_page::{CachedStatsJson, CachedStatusSnapshots, HwStatusInput};

/// Maximum VFS file size buffered in heap for large HTTPS responses (`48 KiB`, capping 2× peak
/// heap with `BaoWebServer::stash_borrowed_tail` to `<= 96 KiB`, `Helium #127 HIGH-1`).
#[cfg(feature = "ssh")]
const MAX_VFS_HTTP_HEAP_FILE: usize = 48 * 1024;

#[cfg(feature = "ssh")]
const FALLBACK_503_BODY: &str = "Service Unavailable\n";

#[cfg(feature = "ssh")]
const HTTPS_FALLBACK_503: &[u8] = concat!(
    "HTTP/1.1 503 Service Unavailable\r\n",
    "Content-Type: text/plain; charset=utf-8\r\n",
    "Content-Length: 20\r\n",
    "Cache-Control: no-store\r\n",
    "X-Content-Type-Options: nosniff\r\n",
    "X-Frame-Options: DENY\r\n",
    "Referrer-Policy: no-referrer\r\n",
    "Strict-Transport-Security: max-age=31536000\r\n",
    "Connection: close\r\n",
    "\r\n",
    "Service Unavailable\n",
)
.as_bytes();

/// RFC 9110 §9.3.2 header-only HTTPS `503 Service Unavailable` fallback for `HEAD` requests,
/// prefix-sliced from [`HTTPS_FALLBACK_503`] with zero duplicate `.rodata` (`Helium #127 LOW-2`).
#[cfg(feature = "ssh")]
const HTTPS_FALLBACK_503_HEAD: &[u8] =
    HTTPS_FALLBACK_503.split_at(HTTPS_FALLBACK_503.len() - FALLBACK_503_BODY.len()).0;

/// Object-safe read-only VFS view for HTTPS file serving.
///
/// Using `&mut dyn HttpVfs` keeps `BaoWebServer::poll_step_with_app*` monomorphized once
/// instead of per `FlashStorage` backend.
#[cfg(feature = "ssh")]
pub trait HttpVfs {
    /// Fast-path emptiness check allowing HTTPS handlers to skip VFS canonicalization & lookup
    /// when both RRAM (`/`) and SRAM (`/tmp/`) contain zero inodes.
    #[inline]
    fn is_empty(&self) -> bool {
        false
    }
    fn http_stat(&self, clean_path: &str) -> Option<bao_sftp::HttpFileMeta>;
    fn http_read_chunk(
        &self,
        clean_path: &str,
        offset: u32,
        out: &mut [u8],
    ) -> Result<usize, bao_sftp::FsError>;
}

#[cfg(feature = "ssh")]
impl<F: acme_min::FlashStorage> HttpVfs for bao_sftp::BaoVfs<F> {
    #[inline]
    fn is_empty(&self) -> bool {
        self.rram().inode_count() == 0 && self.ram().inode_count() == 0
    }

    #[inline]
    fn http_stat(&self, clean_path: &str) -> Option<bao_sftp::HttpFileMeta> {
        bao_sftp::BaoVfs::http_stat(self, clean_path)
    }

    #[inline]
    fn http_read_chunk(
        &self,
        clean_path: &str,
        offset: u32,
        out: &mut [u8],
    ) -> Result<usize, bao_sftp::FsError> {
        bao_sftp::BaoVfs::http_read_chunk(self, clean_path, offset, out)
    }
}

/// Reject non-canonical HTTP paths (`//status`, `/./stats`, `/./.well-known/acme-challenge/x`,
/// trailing `/` or `/.`) before VFS lookup so path normalization can never resolve non-canonical
/// URLs to VFS files (`Helium #127 LOW-1`).
#[cfg(feature = "ssh")]
#[inline]
fn is_canonical_vfs_http_path(path: &str) -> bool {
    path == "/"
        || (path.starts_with('/')
            && !path.contains("//")
            && !path.contains("/./")
            && !path.ends_with("/.")
            && !path.ends_with('/'))
}

#[cfg(feature = "embed-source")]
#[cold]
#[inline(never)]
fn handle_src_cold<'a>(
    req: &HttpRequestView<'_>,
    scratch: &mut [u8],
) -> Option<ResponseBody<'a>> {
    src_browser::handle_src_request(req, scratch)
}

#[cold]
#[inline(never)]
fn handle_fallback_cold<'a>(
    fallback: &'a mut BaoHttpApp,
    req: &HttpRequestView<'_>,
    metrics: &ServerMetrics,
    acme: &dyn AcmeChallengeStore,
    scratch: &mut [u8],
) -> ResponseBody<'a> {
    fallback.handle(req, metrics, acme, scratch)
}

/// Combined application handler serving live 1 Hz hardware status snapshots, 10 ms cached
/// `/stats` JSON (`CachedStatsJson`), optional RRAM/SRAM VFS files, and static metadata.
pub struct DemoAppHandler<'c> {
    cache: &'c mut CachedStatusSnapshots,
    stats_cache: CachedStatsJson,
    fallback: BaoHttpApp,
    handshakes_pq: u64,
    pq_enabled: bool,
    #[cfg(feature = "ssh")]
    vfs: Option<&'c mut dyn HttpVfs>,
    #[cfg(feature = "ssh")]
    vfs_resp_buf: Vec<u8>,
}

impl<'c> DemoAppHandler<'c> {
    pub const fn new(cache: &'c mut CachedStatusSnapshots, fallback: BaoHttpApp) -> Self {
        Self {
            cache,
            stats_cache: CachedStatsJson::new(),
            fallback,
            handshakes_pq: 0,
            pq_enabled: cfg!(feature = "pq-mlkem768"),
            #[cfg(feature = "ssh")]
            vfs: None,
            #[cfg(feature = "ssh")]
            vfs_resp_buf: Vec::new(),
        }
    }

    /// Construct a `DemoAppHandler` wired to an [`HttpVfs`] (`BaoVfs`) for serving RRAM `/`
    /// and SRAM `/tmp/` files over HTTPS while keeping built-in telemetry & ACME routes intact.
    #[cfg(feature = "ssh")]
    pub fn with_vfs(
        cache: &'c mut CachedStatusSnapshots,
        fallback: BaoHttpApp,
        vfs: &'c mut dyn HttpVfs,
    ) -> Self {
        Self {
            cache,
            stats_cache: CachedStatsJson::new(),
            fallback,
            handshakes_pq: 0,
            pq_enabled: cfg!(feature = "pq-mlkem768"),
            vfs: Some(vfs),
            vfs_resp_buf: Vec::new(),
        }
    }

    #[inline]
    pub fn set_handshakes_pq(&mut self, count: u64) {
        self.handshakes_pq = count;
    }

    #[inline]
    pub fn set_pq_enabled(&mut self, enabled: bool) {
        self.pq_enabled = enabled;
        self.stats_cache.invalidate();
    }

    #[inline]
    pub fn set_boot_diag(&mut self, note: &str) {
        self.fallback.set_boot_diag(note);
        self.stats_cache.invalidate();
    }

    #[inline]
    pub fn force_refresh(&mut self, now_ms: u64, metrics: &ServerMetrics, hw: &HwStatusInput) {
        self.cache.force_refresh(now_ms, metrics, hw);
    }

    #[inline]
    pub fn status_snapshots(&self) -> &CachedStatusSnapshots {
        self.cache
    }

    #[cfg(feature = "ssh")]
    #[inline(never)]
    fn handle_with_opt_vfs<'a>(
        &'a mut self,
        ext_vfs: Option<&dyn HttpVfs>,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        acme: &dyn AcmeChallengeStore,
        scratch: &mut [u8],
    ) -> ResponseBody<'a> {
        // Release any large-file heap buffer from a previous request immediately.
        if self.vfs_resp_buf.capacity() > 0 {
            self.vfs_resp_buf = Vec::new();
        }

        // 1. ACME HTTP-01 challenge path (never breakable).
        if req.path.as_bytes().starts_with(b"/.well-known/acme-challenge/") {
            return handle_fallback_cold(&mut self.fallback, req, metrics, acme, scratch);
        }

        // 2. Self-hosted `/src*` browser & `/src.tar.gz`.
        #[cfg(feature = "embed-source")]
        if req.path.as_bytes().starts_with(b"/src") {
            if let Some(resp) = handle_src_cold(req, scratch) {
                return resp;
            }
        }

        // 3. Built-in live telemetry endpoints (never breakable).
        if req.path == "/stats" {
            return self.serve_stats(req, metrics, scratch);
        }
        if matches!(req.path, "/status" | "/status.txt" | "/status.json") {
            if let Some(resp) = self.cache.serve_cached(req, None, scratch) {
                return resp;
            }
        }

        // 4. Optional VFS lookup (`/` -> `/index.html`, otherwise `req.path`).
        //    Fast-skip when VFS is empty (0 RRAM & `/tmp/` inodes) or path is non-canonical (`LOW-1`).
        let vfs_ref: Option<&dyn HttpVfs> = match ext_vfs {
            Some(v) => Some(v),
            None => self.vfs.as_deref(),
        };
        if let Some(vfs) = vfs_ref
            && !vfs.is_empty()
            && is_canonical_vfs_http_path(req.path)
        {
            let lookup_path = if req.path == "/" {
                "/index.html"
            } else {
                req.path
            };
            if let Some(meta) = vfs.http_stat(lookup_path) {
                return serve_vfs_file_cold(
                    &mut self.vfs_resp_buf,
                    vfs,
                    lookup_path,
                    meta,
                    req,
                    scratch,
                );
            }
        }

        // 5. Fallback to built-in `/` status page, `/robots.txt`, `/favicon.svg`, 404/405.
        if let Some(resp) = self.cache.serve_cached(req, None, scratch) {
            return resp;
        }
        handle_fallback_cold(&mut self.fallback, req, metrics, acme, scratch)
    }

    #[inline]
    fn serve_stats<'a>(
        &'a mut self,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        scratch: &mut [u8],
    ) -> ResponseBody<'a> {
        // `Elegance #12 S3 / #15 Track C`: zero-copy `ResponseBody::Prebaked` straight from
        // `CachedStatsJson` (0 `memcpy`, 0 volatile `http_scratch` scrub).
        if self.pq_enabled {
            self.stats_cache.serve_stats_with_pq(
                req,
                metrics.uptime_ms,
                metrics,
                self.fallback.boot_diag(),
                self.handshakes_pq,
                true,
                scratch,
            )
        } else {
            self.stats_cache.serve_stats(
                req,
                metrics.uptime_ms,
                metrics,
                self.fallback.boot_diag(),
                scratch,
            )
        }
    }
}

/// Scoped `AppHandler` adapter borrowing a [`DemoAppHandler`] and an external [`HttpVfs`]
/// for one HTTPS poll step so the single-threaded event loop can share `BaoVfs` cleanly
/// between HTTPS (`DemoAppHandler`) and SFTP (`BaoSshServer`) with zero `unsafe`.
#[cfg(feature = "ssh")]
pub struct DemoAppWithVfs<'a, 'c> {
    pub app: &'a mut DemoAppHandler<'c>,
    pub vfs: Option<&'a dyn HttpVfs>,
}

#[cfg(feature = "ssh")]
impl Drop for DemoAppWithVfs<'_, '_> {
    #[inline]
    fn drop(&mut self) {
        // `Helium #127 HIGH-1`: Immediately release any large-file heap buffer as soon as the
        // scoped HTTPS poll step finishes so idle heap retention is strictly zero bytes.
        if self.app.vfs_resp_buf.capacity() > 0 {
            self.app.vfs_resp_buf = Vec::new();
        }
    }
}

#[cfg(feature = "ssh")]
impl AppHandler for DemoAppWithVfs<'_, '_> {
    fn handle<'a>(
        &'a mut self,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        acme: &dyn AcmeChallengeStore,
        scratch: &mut [u8],
    ) -> ResponseBody<'a> {
        self.app
            .handle_with_opt_vfs(self.vfs, req, metrics, acme, scratch)
    }
}

#[cfg(feature = "ssh")]
#[inline]
fn format_strong_etag(size: u32, crc32: u32, buf: &mut [u8; 32]) -> &str {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut pos = 0usize;
    buf[pos] = b'"';
    pos += 1;

    // Minimal lowercase hex for `size` (matches `{size:x}`).
    let mut started = false;
    for shift in (0..8).rev() {
        let nib = ((size >> (shift * 4)) & 0x0f) as usize;
        if nib != 0 || started || shift == 0 {
            buf[pos] = HEX[nib];
            pos += 1;
            started = true;
        }
    }
    buf[pos] = b'-';
    pos += 1;

    // Zero-padded 8-char lowercase hex for `crc32` (matches `{crc32:08x}`).
    for shift in (0..8).rev() {
        let nib = ((crc32 >> (shift * 4)) & 0x0f) as usize;
        buf[pos] = HEX[nib];
        pos += 1;
    }
    buf[pos] = b'"';
    pos += 1;

    core::str::from_utf8(&buf[..pos]).unwrap_or("\"0-00000000\"")
}

#[cfg(feature = "ssh")]
fn read_vfs_exact(vfs: &dyn HttpVfs, path: &str, dst: &mut [u8]) -> bool {
    let mut off = 0usize;
    while off < dst.len() {
        let Ok(n) = vfs.http_read_chunk(path, off as u32, &mut dst[off..]) else {
            return false;
        };
        if n == 0 {
            return false;
        }
        off += n;
    }
    true
}

#[cfg(feature = "ssh")]
#[cold]
#[inline(never)]
fn serve_vfs_file_cold<'a>(
    vfs_resp_buf: &'a mut Vec<u8>,
    vfs: &dyn HttpVfs,
    lookup_path: &str,
    meta: bao_sftp::HttpFileMeta,
    req: &HttpRequestView<'_>,
    scratch: &mut [u8],
) -> ResponseBody<'a> {
    if !matches!(req.method, HttpMethod::Get | HttpMethod::Head) {
        return match write_https_405_into(scratch, req.keep_alive) {
            Ok(n) => ResponseBody::Dynamic(n),
            Err(_) => ResponseBody::Prebaked(HTTPS_FALLBACK_500),
        };
    }

    // `Helium #127 LOW-2`: Enforce `MAX_VFS_HTTP_HEAP_FILE` consistently for BOTH `HEAD` and `GET`
    // (RFC 9110 §9.3.2), returning header-only 503 for `HEAD` and full 503 for `GET`.
    let size_usize = meta.size as usize;
    if size_usize > MAX_VFS_HTTP_HEAP_FILE {
        return ResponseBody::Prebaked(if req.method == HttpMethod::Head {
            HTTPS_FALLBACK_503_HEAD
        } else {
            HTTPS_FALLBACK_503
        });
    }

    let mut etag_buf = [0u8; 32];
    let etag_str = format_strong_etag(meta.size, meta.etag_crc32, &mut etag_buf);
    if req
        .if_none_match
        .is_some_and(|inm| etag_matches(inm, etag_str))
    {
        return match write_304_into(scratch, req.keep_alive, etag_str, "no-cache", false) {
            Ok(n) => ResponseBody::Dynamic(n),
            // `Helium #127 LOW-2`: Header-only 500 fallback ONLY for `HEAD`; `GET` gets full body.
            Err(_) => ResponseBody::Prebaked(if req.method == HttpMethod::Head {
                HTTPS_FALLBACK_500_HEAD
            } else {
                HTTPS_FALLBACK_500
            }),
        };
    }

    let hdr_len = {
        let mut w = ScratchBuf::new(scratch);
        w.push_str("HTTP/1.1 200 OK\r\nContent-Type: ");
        w.push_str(meta.content_type);
        w.push_str_u32("\r\nContent-Length: ", meta.size);
        w.push_str("\r\nETag: ");
        w.push_str(etag_str);
        w.push_str("\r\nCache-Control: no-cache\r\n");
        w.push_str(HTTPS_SECURITY_HEADERS);
        w.push_conn_tail(req.keep_alive);
        match w.finish() {
            Ok(n) => n,
            Err(_) => {
                return ResponseBody::Prebaked(if req.method == HttpMethod::Head {
                    HTTPS_FALLBACK_500_HEAD
                } else {
                    HTTPS_FALLBACK_500
                });
            }
        }
    };

    if req.method == HttpMethod::Head {
        return ResponseBody::Dynamic(hdr_len);
    }

    if let Some(total) = hdr_len.checked_add(size_usize)
        && total <= scratch.len()
    {
        if !read_vfs_exact(vfs, lookup_path, &mut scratch[hdr_len..total]) {
            return ResponseBody::Prebaked(HTTPS_FALLBACK_500);
        }
        return ResponseBody::Dynamic(total);
    }

    let Some(total) = hdr_len.checked_add(size_usize) else {
        return ResponseBody::Prebaked(HTTPS_FALLBACK_503);
    };

    if vfs_resp_buf.capacity() > 0 {
        *vfs_resp_buf = Vec::new();
    }
    if vfs_resp_buf.try_reserve_exact(total).is_err() {
        return ResponseBody::Prebaked(HTTPS_FALLBACK_503);
    }
    vfs_resp_buf.extend_from_slice(&scratch[..hdr_len]);
    vfs_resp_buf.resize(total, 0);
    if !read_vfs_exact(vfs, lookup_path, &mut vfs_resp_buf[hdr_len..total]) {
        // `Helium #127 HIGH-1`: Free heap capacity immediately on read error.
        *vfs_resp_buf = Vec::new();
        return ResponseBody::Prebaked(HTTPS_FALLBACK_500);
    }
    ResponseBody::Prebaked(vfs_resp_buf.as_slice())
}

impl AppHandler for DemoAppHandler<'_> {
    fn handle<'a>(
        &'a mut self,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        acme: &dyn AcmeChallengeStore,
        scratch: &mut [u8],
    ) -> ResponseBody<'a> {
        #[cfg(feature = "ssh")]
        {
            self.handle_with_opt_vfs(None, req, metrics, acme, scratch)
        }
        #[cfg(not(feature = "ssh"))]
        {
            if req.path.as_bytes().starts_with(b"/.well-known/acme-challenge/") {
                return handle_fallback_cold(&mut self.fallback, req, metrics, acme, scratch);
            }
            #[cfg(feature = "embed-source")]
            if req.path.as_bytes().starts_with(b"/src") {
                if let Some(resp) = handle_src_cold(req, scratch) {
                    return resp;
                }
            }
            if req.path == "/stats" {
                return self.serve_stats(req, metrics, scratch);
            }
            if let Some(resp) = self.cache.serve_cached(req, None, scratch) {
                return resp;
            }
            handle_fallback_cold(&mut self.fallback, req, metrics, acme, scratch)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use acme_min::SingleChallengeStore;
    use bao_traits::HttpMethod;

    #[test]
    fn routes_home_status_and_fallback_stats_cleanly() {
        let mut cache = CachedStatusSnapshots::new();
        let mut app = DemoAppHandler::new(&mut cache, BaoHttpApp::with_defaults());
        app.set_boot_diag("pke=1703u t=f5 bp=2047u");

        let metrics = ServerMetrics::default();
        let hw = HwStatusInput::const_default();
        app.force_refresh(1_000, &metrics, &hw);

        let acme = SingleChallengeStore::new();
        let mut scratch = [0u8; 3072];

        // 1. Plain-HTML `/` served zero-copy (`Prebaked`) on keep-alive from CachedStatusSnapshots
        let req_home = HttpRequestView {
            method: HttpMethod::Get,
            path: "/",
            accept_brotli: true,
            accept_gzip: true,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };
        match app.handle(&req_home, &metrics, &acme, &mut scratch) {
            ResponseBody::Prebaked(bytes) => {
                let s = core::str::from_utf8(bytes).unwrap();
                assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                assert!(s.contains("text/html"));
            }
            _ => {
                panic!("expected Prebaked zero-copy cached /")
            }
        }

        // 1b. `keep_alive: false` on `/` re-frames into `scratch` (`Dynamic(n)`) with `Connection: close`
        let req_home_close = HttpRequestView {
            keep_alive: false,
            ..req_home
        };
        match app.handle(&req_home_close, &metrics, &acme, &mut scratch) {
            ResponseBody::Dynamic(n) => {
                let s = core::str::from_utf8(&scratch[..n]).unwrap();
                assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                assert!(s.contains("Connection: close\r\n"));
                assert!(s.contains("text/html"));
            }
            _ => {
                panic!("expected Dynamic copy of cached / when keep_alive=false")
            }
        }

        // 2. `/status.json` served zero-copy (`Prebaked`) on keep-alive from CachedStatusSnapshots
        let req_json = HttpRequestView {
            path: "/status.json",
            ..req_home
        };
        match app.handle(&req_json, &metrics, &acme, &mut scratch) {
            ResponseBody::Prebaked(bytes) => {
                let s = core::str::from_utf8(bytes).unwrap();
                assert!(s.contains("application/json"));
            }
            _ => {
                panic!("expected Prebaked zero-copy cached /status.json")
            }
        }

        // 3. `/stats` served zero-copy (`Prebaked`) from 10 ms `CachedStatsJson` with `boot_diag` & cache hit on repeat
        let req_stats = HttpRequestView {
            path: "/stats",
            ..req_home
        };
        let mut metrics_t1 = metrics;
        metrics_t1.uptime_ms = 1_000;
        match app.handle(&req_stats, &metrics_t1, &acme, &mut scratch) {
            ResponseBody::Prebaked(bytes) => {
                let s = core::str::from_utf8(bytes).unwrap();
                assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                assert!(s.contains("application/json"));
                assert!(s.contains("pke=1703u t=f5 bp=2047u"));
            }
            _ => {
                panic!("expected Prebaked for /stats")
            }
        }
        assert_eq!(app.stats_cache.refresh_count(), 1);
        assert_eq!(app.stats_cache.hit_count(), 0);

        // Repeat `/stats` within 10 ms TTL hits cache without re-formatting.
        metrics_t1.uptime_ms = 1_005;
        match app.handle(&req_stats, &metrics_t1, &acme, &mut scratch) {
            ResponseBody::Prebaked(bytes) => {
                let s = core::str::from_utf8(bytes).unwrap();
                assert!(s.contains("pke=1703u t=f5 bp=2047u"));
            }
            _ => {
                panic!("expected Prebaked cache hit for /stats")
            }
        }
        assert_eq!(app.stats_cache.refresh_count(), 1);
        assert_eq!(app.stats_cache.hit_count(), 1);

        // `keep_alive: false` on `/stats` returns `Dynamic(n)` with `Connection: close`.
        let req_stats_close = HttpRequestView {
            keep_alive: false,
            ..req_stats
        };
        match app.handle(&req_stats_close, &metrics_t1, &acme, &mut scratch) {
            ResponseBody::Dynamic(n) => {
                let s = core::str::from_utf8(&scratch[..n]).unwrap();
                assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                assert!(s.contains("Connection: close\r\n"));
                assert!(s.contains("pke=1703u t=f5 bp=2047u"));
            }
            _ => {
                panic!("expected Dynamic for /stats when keep_alive=false")
            }
        }

        // Advancing past 10 ms TTL refreshes `/stats`.
        metrics_t1.uptime_ms = 1_015;
        let _ = app.handle(&req_stats, &metrics_t1, &acme, &mut scratch);
        assert_eq!(app.stats_cache.refresh_count(), 2);

        // `HEAD /stats` with `keep_alive: true` returns zero-copy header-only `Prebaked`.
        let req_stats_head = HttpRequestView {
            method: HttpMethod::Head,
            ..req_stats
        };
        match app.handle(&req_stats_head, &metrics_t1, &acme, &mut scratch) {
            ResponseBody::Prebaked(bytes) => {
                let s = core::str::from_utf8(bytes).unwrap();
                assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                assert!(s.ends_with("\r\n\r\n"));
            }
            _ => {
                panic!("expected Prebaked header-only for HEAD /stats")
            }
        }
    }

    #[test]
    fn fallback_500_emits_security_headers_and_head_is_header_only() {
        let mut cache = CachedStatusSnapshots::new();
        let mut app = DemoAppHandler::new(&mut cache, BaoHttpApp::with_defaults());
        let metrics = ServerMetrics::default();
        let hw = HwStatusInput::const_default();
        app.force_refresh(1_000, &metrics, &hw);

        let acme = SingleChallengeStore::new();
        let mut tiny_scratch = [0u8; 16];

        // Keep-alive requests serve zero-copy `Prebaked` even with a tiny scratch buffer.
        let req_ka = HttpRequestView {
            method: HttpMethod::Get,
            path: "/",
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };
        assert!(matches!(
            app.handle(&req_ka, &metrics, &acme, &mut tiny_scratch),
            ResponseBody::Prebaked(_)
        ));

        // Non-keep-alive requests must re-frame into `scratch`; an undersized scratch triggers
        // the static `500 Internal Server Error` fallback with full security headers.
        let req_get = HttpRequestView {
            keep_alive: false,
            ..req_ka
        };
        match app.handle(&req_get, &metrics, &acme, &mut tiny_scratch) {
            ResponseBody::Prebaked(bytes) => {
                let s = core::str::from_utf8(bytes).unwrap();
                assert!(s.starts_with("HTTP/1.1 500 Internal Server Error\r\n"));
                assert!(s.contains("Cache-Control: no-store\r\n"));
                assert!(s.contains("X-Content-Type-Options: nosniff\r\n"));
                assert!(s.contains("X-Frame-Options: DENY\r\n"));
                assert!(s.contains("Referrer-Policy: no-referrer\r\n"));
                assert!(s.contains("Strict-Transport-Security: max-age=31536000\r\n"));
                assert!(s.ends_with("\r\n\r\nInternal Server Error\n"));
            }
            _ => {
                panic!("expected Prebaked 500 fallback")
            }
        }

        let req_head = HttpRequestView {
            method: HttpMethod::Head,
            ..req_get
        };
        match app.handle(&req_head, &metrics, &acme, &mut tiny_scratch) {
            ResponseBody::Prebaked(bytes) => {
                let s = core::str::from_utf8(bytes).unwrap();
                assert!(s.starts_with("HTTP/1.1 500 Internal Server Error\r\n"));
                assert!(s.contains("Content-Length: 22\r\n"));
                assert!(s.contains("Cache-Control: no-store\r\n"));
                assert!(s.contains("X-Content-Type-Options: nosniff\r\n"));
                assert!(s.contains("X-Frame-Options: DENY\r\n"));
                assert!(s.contains("Referrer-Policy: no-referrer\r\n"));
                assert!(s.contains("Strict-Transport-Security: max-age=31536000\r\n"));
                assert!(s.ends_with("\r\n\r\n"));
            }
            _ => {
                panic!("expected Prebaked 500 HEAD fallback")
            }
        }
    }

    #[cfg(feature = "ssh")]
    #[test]
    fn vfs_serves_rram_index_tmp_files_etag_304_head_and_preserves_builtin_routes() {
        use bao_sftp::{BaoVfs, OpenFlags, RRAM_FS_BASE, RRAM_FS_LEN};
        use bao1x_rram_vault::{RramRegion, SimRram};

        let sim = SimRram::new_bao1x_vault();
        let region: RramRegion<RRAM_FS_BASE, RRAM_FS_LEN, SimRram> =
            RramRegion::new_user_data(sim);
        let mut vfs = BaoVfs::mount(region, 16 * 1024).expect("mount test VFS");

        let mut cache = CachedStatusSnapshots::new();
        let metrics = ServerMetrics::default();
        let hw = HwStatusInput::const_default();
        cache.force_refresh(1_000, &metrics, &hw);
        let acme = SingleChallengeStore::new();
        let mut scratch = [0u8; 3072];

        let base_req = HttpRequestView {
            method: HttpMethod::Get,
            path: "/",
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };

        // 1. Empty VFS falls back cleanly to built-in `/` status page.
        {
            let mut app = DemoAppHandler::with_vfs(&mut cache, BaoHttpApp::with_defaults(), &mut vfs);
            match app.handle(&base_req, &metrics, &acme, &mut scratch) {
                ResponseBody::Prebaked(bytes) => {
                    let s = core::str::from_utf8(bytes).unwrap();
                    assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                    assert!(s.contains("text/html"));
                }
                _ => panic!("expected built-in Prebaked / when VFS has no /index.html"),
            }
        }

        // 2. Upload `/index.html` into RRAM and `/tmp/hello.txt` into SRAM.
        let index_body = b"<!doctype html><h1>Custom RRAM Home</h1>";
        let h_idx = vfs
            .open("/index.html", OpenFlags::write_create_truncate(), 0o644, 1_700_000_000)
            .expect("open /index.html");
        vfs.write_handle(h_idx, 0, index_body, 1_700_000_000)
            .expect("write /index.html");
        vfs.close(h_idx, 1_700_000_000).expect("commit /index.html");

        let tmp_body = b"hello from /tmp sram!\n";
        let h_tmp = vfs
            .open("/tmp/hello.txt", OpenFlags::write_create_truncate(), 0o644, 1_700_000_000)
            .expect("open /tmp/hello.txt");
        vfs.write_handle(h_tmp, 0, tmp_body, 1_700_000_000)
            .expect("write /tmp/hello.txt");
        vfs.close(h_tmp, 1_700_000_000).expect("close /tmp/hello.txt");

        // 3. `/` now serves RRAM `/index.html` (with ETag, 304, HEAD), while `/status` & `/stats` remain built-in!
        {
            let mut app = DemoAppHandler::with_vfs(&mut cache, BaoHttpApp::with_defaults(), &mut vfs);
            let etag = match app.handle(&base_req, &metrics, &acme, &mut scratch) {
                ResponseBody::Dynamic(n) => {
                    let s = core::str::from_utf8(&scratch[..n]).unwrap();
                    assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                    assert!(s.contains("Content-Type: text/html; charset=utf-8\r\n"));
                    assert!(s.contains("Cache-Control: no-cache\r\n"));
                    assert!(s.contains("X-Content-Type-Options: nosniff\r\n"));
                    assert!(s.ends_with("<!doctype html><h1>Custom RRAM Home</h1>"));
                    let line = s.lines().find(|l| l.starts_with("ETag: ")).expect("ETag header");
                    alloc::string::String::from(&line["ETag: ".len()..])
                }
                _ => panic!("expected Dynamic VFS response for small /index.html"),
            };

            // Conditional GET with matching ETag -> 304 Not Modified.
            let req_304 = HttpRequestView {
                if_none_match: Some(etag.as_str()),
                ..base_req
            };
            match app.handle(&req_304, &metrics, &acme, &mut scratch) {
                ResponseBody::Dynamic(n) => {
                    let s = core::str::from_utf8(&scratch[..n]).unwrap();
                    assert!(s.starts_with("HTTP/1.1 304 Not Modified\r\n"));
                    assert!(s.ends_with("\r\n\r\n"));
                }
                _ => panic!("expected Dynamic 304 Not Modified"),
            }

            // HEAD / -> headers only, exact Content-Length.
            let req_head = HttpRequestView {
                method: HttpMethod::Head,
                ..base_req
            };
            match app.handle(&req_head, &metrics, &acme, &mut scratch) {
                ResponseBody::Dynamic(n) => {
                    let s = core::str::from_utf8(&scratch[..n]).unwrap();
                    assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                    assert!(s.ends_with("\r\n\r\n"));
                }
                _ => panic!("expected Dynamic HEAD response"),
            }

            // POST / -> 405 Method Not Allowed.
            let req_post = HttpRequestView {
                method: HttpMethod::Post,
                ..base_req
            };
            match app.handle(&req_post, &metrics, &acme, &mut scratch) {
                ResponseBody::Dynamic(n) => {
                    let s = core::str::from_utf8(&scratch[..n]).unwrap();
                    assert!(s.starts_with("HTTP/1.1 405 Method Not Allowed\r\n"));
                }
                _ => panic!("expected Dynamic 405 Method Not Allowed"),
            }

            // `/status` and `/stats` remain built-in even when VFS is mounted.
            let req_status = HttpRequestView {
                path: "/status",
                ..base_req
            };
            assert!(matches!(
                app.handle(&req_status, &metrics, &acme, &mut scratch),
                ResponseBody::Prebaked(_)
            ));
            let req_stats = HttpRequestView {
                path: "/stats",
                ..base_req
            };
            assert!(matches!(
                app.handle(&req_stats, &metrics, &acme, &mut scratch),
                ResponseBody::Prebaked(_)
            ));

            // `/tmp/hello.txt` is served from SRAM!
            let req_tmp = HttpRequestView {
                path: "/tmp/hello.txt",
                ..base_req
            };
            match app.handle(&req_tmp, &metrics, &acme, &mut scratch) {
                ResponseBody::Dynamic(n) => {
                    let s = core::str::from_utf8(&scratch[..n]).unwrap();
                    assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                    assert!(s.contains("Content-Type: text/plain; charset=utf-8\r\n"));
                    assert!(s.ends_with("hello from /tmp sram!\n"));
                }
                _ => panic!("expected Dynamic VFS response for /tmp/hello.txt"),
            }
        }

        // 4. Removing `/index.html` falls back cleanly to built-in `/`.
        vfs.remove("/index.html").expect("remove /index.html");
        {
            let mut app = DemoAppHandler::with_vfs(&mut cache, BaoHttpApp::with_defaults(), &mut vfs);
            match app.handle(&base_req, &metrics, &acme, &mut scratch) {
                ResponseBody::Prebaked(bytes) => {
                    let s = core::str::from_utf8(bytes).unwrap();
                    assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                    assert!(!s.contains("Custom RRAM Home"));
                }
                _ => panic!("expected built-in Prebaked / after removing /index.html"),
            }
        }
    }

    #[cfg(feature = "ssh")]
    #[test]
    fn helium127_high1_drop_and_read_error_release_vfs_heap_and_empty_fast_path() {
        use core::cell::Cell;

        assert_eq!(MAX_VFS_HTTP_HEAP_FILE, 48 * 1024);

        struct MockVfs {
            empty: bool,
            file_size: u32,
            fail_read: bool,
            stat_calls: Cell<usize>,
        }

        impl HttpVfs for MockVfs {
            fn is_empty(&self) -> bool {
                self.empty
            }

            fn http_stat(&self, clean_path: &str) -> Option<bao_sftp::HttpFileMeta> {
                self.stat_calls.set(self.stat_calls.get() + 1);
                if clean_path == "/big.bin" {
                    Some(bao_sftp::HttpFileMeta {
                        size: self.file_size,
                        mtime: 1_700_000_000,
                        etag_crc32: 0xDEAD_BEEF,
                        content_type: "application/octet-stream",
                        is_ram: false,
                    })
                } else {
                    None
                }
            }

            fn http_read_chunk(
                &self,
                _clean_path: &str,
                offset: u32,
                out: &mut [u8],
            ) -> Result<usize, bao_sftp::FsError> {
                if self.fail_read {
                    return Err(bao_sftp::FsError::Io);
                }
                let rem = (self.file_size as usize).saturating_sub(offset as usize);
                let n = rem.min(out.len());
                out[..n].fill(b'A');
                Ok(n)
            }
        }

        let mut cache = CachedStatusSnapshots::new();
        let metrics = ServerMetrics::default();
        let hw = HwStatusInput::const_default();
        cache.force_refresh(1_000, &metrics, &hw);
        let acme = SingleChallengeStore::new();
        let mut scratch = [0u8; 1024];

        // 1. O(1) empty-VFS fast path skips `http_stat` completely!
        let empty_vfs = MockVfs {
            empty: true,
            file_size: 0,
            fail_read: false,
            stat_calls: Cell::new(0),
        };
        let mut app = DemoAppHandler::new(&mut cache, BaoHttpApp::with_defaults());
        {
            let mut view = DemoAppWithVfs {
                app: &mut app,
                vfs: Some(&empty_vfs),
            };
            let req_root = HttpRequestView {
                method: HttpMethod::Get,
                path: "/",
                accept_brotli: false,
                accept_gzip: false,
                if_none_match: None,
                keep_alive: true,
                body: &[],
            };
            assert!(matches!(
                view.handle(&req_root, &metrics, &acme, &mut scratch),
                ResponseBody::Prebaked(_)
            ));
            let req_robots = HttpRequestView {
                path: "/robots.txt",
                ..req_root
            };
            let _ = view.handle(&req_robots, &metrics, &acme, &mut scratch);
        }
        assert_eq!(empty_vfs.stat_calls.get(), 0);

        // 2. `Drop for DemoAppWithVfs` immediately frees `vfs_resp_buf` after a heap-buffered file!
        let large_vfs = MockVfs {
            empty: false,
            file_size: 4096,
            fail_read: false,
            stat_calls: Cell::new(0),
        };
        let req_big = HttpRequestView {
            method: HttpMethod::Get,
            path: "/big.bin",
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };
        {
            let mut view = DemoAppWithVfs {
                app: &mut app,
                vfs: Some(&large_vfs),
            };
            match view.handle(&req_big, &metrics, &acme, &mut scratch) {
                ResponseBody::Prebaked(bytes) => {
                    assert!(bytes.len() > 4096);
                    let hdr_end = bytes
                        .windows(4)
                        .position(|w| w == b"\r\n\r\n")
                        .expect("header terminator");
                    let hdrs = core::str::from_utf8(&bytes[..hdr_end + 4]).unwrap();
                    assert!(hdrs.starts_with("HTTP/1.1 200 OK\r\n"));
                    assert!(hdrs.contains(HTTPS_SECURITY_HEADERS));
                }
                _ => panic!("expected Prebaked heap response for 4096 B VFS file"),
            }
            assert!(view.app.vfs_resp_buf.capacity() >= 4096);
        }
        // Dropping `DemoAppWithVfs` must drop `vfs_resp_buf` capacity back to 0 immediately!
        assert_eq!(app.vfs_resp_buf.capacity(), 0);

        // 3. `read_vfs_exact` failure on a heap-buffered file returns 500 AND immediately frees heap!
        let failing_vfs = MockVfs {
            empty: false,
            file_size: 4096,
            fail_read: true,
            stat_calls: Cell::new(0),
        };
        {
            let mut view = DemoAppWithVfs {
                app: &mut app,
                vfs: Some(&failing_vfs),
            };
            match view.handle(&req_big, &metrics, &acme, &mut scratch) {
                ResponseBody::Prebaked(bytes) => {
                    assert_eq!(bytes, HTTPS_FALLBACK_500);
                }
                _ => panic!("expected Prebaked 500 on VFS read error"),
            }
            // Capacity must ALREADY be 0 even before `DemoAppWithVfs` is dropped!
            assert_eq!(view.app.vfs_resp_buf.capacity(), 0);
        }
    }

    #[cfg(feature = "ssh")]
    #[test]
    fn helium127_med2_low1_low2_security_headers_canonical_paths_and_head_get_consistency() {
        use bao_sftp::{BaoVfs, OpenFlags, RRAM_FS_BASE, RRAM_FS_LEN};
        use bao1x_rram_vault::{RramRegion, SimRram};

        // `MED-2` & `LOW-2`: Static 503 constants carry full `HTTPS_SECURITY_HEADERS` and
        // `HTTPS_FALLBACK_503_HEAD` is a zero-duplicate prefix slice.
        assert_eq!(HTTPS_FALLBACK_503.as_ptr(), HTTPS_FALLBACK_503_HEAD.as_ptr());
        let s503 = core::str::from_utf8(HTTPS_FALLBACK_503).unwrap();
        assert!(s503.starts_with("HTTP/1.1 503 Service Unavailable\r\n"));
        assert!(s503.contains("Content-Length: 20\r\n"));
        assert!(s503.contains("Cache-Control: no-store\r\n"));
        assert!(s503.contains(HTTPS_SECURITY_HEADERS));
        assert!(s503.ends_with("\r\n\r\nService Unavailable\n"));
        let s503_head = core::str::from_utf8(HTTPS_FALLBACK_503_HEAD).unwrap();
        assert!(s503_head.contains(HTTPS_SECURITY_HEADERS));
        assert!(s503_head.ends_with("\r\n\r\n"));

        // Real `BaoVfs::is_empty()` transitions cleanly across RRAM and `/tmp/`.
        let sim = SimRram::new_bao1x_vault();
        let region: RramRegion<RRAM_FS_BASE, RRAM_FS_LEN, SimRram> =
            RramRegion::new_user_data(sim);
        let mut vfs = BaoVfs::mount(region, 16 * 1024).expect("mount test VFS");
        assert!(HttpVfs::is_empty(&vfs));

        // Upload `/status`, `/stats`, and `/page.txt` to test `LOW-1` non-canonical path rejection.
        for (path, body) in [
            ("/status", b"SPOOFED STATUS" as &[u8]),
            ("/stats", b"SPOOFED STATS"),
            ("/page.txt", b"canonical vfs page"),
        ] {
            let h = vfs
                .open(path, OpenFlags::write_create_truncate(), 0o644, 1_700_000_000)
                .expect("open");
            vfs.write_handle(h, 0, body, 1_700_000_000).expect("write");
            vfs.close(h, 1_700_000_000).expect("close");
        }
        assert!(!HttpVfs::is_empty(&vfs));

        let mut cache = CachedStatusSnapshots::new();
        let metrics = ServerMetrics::default();
        let hw = HwStatusInput::const_default();
        cache.force_refresh(1_000, &metrics, &hw);
        let acme = SingleChallengeStore::new();
        let mut scratch = [0u8; 3072];

        let mut app = DemoAppHandler::with_vfs(&mut cache, BaoHttpApp::with_defaults(), &mut vfs);
        let base_req = HttpRequestView {
            method: HttpMethod::Get,
            path: "/page.txt",
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };

        // `MED-2`: VFS 200 OK includes full `HTTPS_SECURITY_HEADERS` (HSTS, XFO, Referrer-Policy, nosniff).
        let etag = match app.handle(&base_req, &metrics, &acme, &mut scratch) {
            ResponseBody::Dynamic(n) => {
                let s = core::str::from_utf8(&scratch[..n]).unwrap();
                assert!(s.starts_with("HTTP/1.1 200 OK\r\n"));
                assert!(s.contains(HTTPS_SECURITY_HEADERS));
                assert!(s.ends_with("canonical vfs page"));
                let line = s.lines().find(|l| l.starts_with("ETag: ")).expect("ETag");
                alloc::string::String::from(&line["ETag: ".len()..])
            }
            _ => panic!("expected Dynamic 200 OK for /page.txt"),
        };

        // `LOW-1`: Non-canonical paths (`//status`, `/./stats`, `/./.well-known/acme-challenge/x`,
        // `//page.txt`, `/./page.txt`, `/page.txt/`, `/page.txt/.`) NEVER resolve to VFS files!
        for bad_path in [
            "//status",
            "/./stats",
            "/./.well-known/acme-challenge/x",
            "//page.txt",
            "/./page.txt",
            "/page.txt/",
            "/page.txt/.",
        ] {
            let req = HttpRequestView {
                path: bad_path,
                ..base_req
            };
            let resp_bytes = match app.handle(&req, &metrics, &acme, &mut scratch) {
                ResponseBody::Dynamic(n) => &scratch[..n],
                ResponseBody::Prebaked(b) | ResponseBody::Static(b) => b,
                ResponseBody::SplitStatic { head_len, .. } => &scratch[..head_len],
            };
            let s = core::str::from_utf8(resp_bytes).unwrap();
            assert!(
                !s.contains("SPOOFED") && !s.contains("canonical vfs page"),
                "non-canonical path `{bad_path}` unexpectedly resolved to VFS: {s}"
            );
            assert!(
                s.starts_with("HTTP/1.1 404 Not Found\r\n"),
                "expected 404 for non-canonical path `{bad_path}`, got: {s}"
            );
        }

        // `LOW-2` part 1: `write_304_into` scratch overflow returns full 500 on `GET` and
        // header-only 500 on `HEAD`!
        let mut tiny_scratch = [0u8; 16];
        let req_get_304 = HttpRequestView {
            if_none_match: Some(etag.as_str()),
            ..base_req
        };
        match app.handle(&req_get_304, &metrics, &acme, &mut tiny_scratch) {
            ResponseBody::Prebaked(bytes) => {
                assert_eq!(bytes, HTTPS_FALLBACK_500);
                assert!(core::str::from_utf8(bytes).unwrap().ends_with("Internal Server Error\n"));
            }
            _ => panic!("expected Prebaked full 500 on GET 304 scratch overflow"),
        }
        let req_head_304 = HttpRequestView {
            method: HttpMethod::Head,
            ..req_get_304
        };
        match app.handle(&req_head_304, &metrics, &acme, &mut tiny_scratch) {
            ResponseBody::Prebaked(bytes) => {
                assert_eq!(bytes, HTTPS_FALLBACK_500_HEAD);
                assert!(core::str::from_utf8(bytes).unwrap().ends_with("\r\n\r\n"));
            }
            _ => panic!("expected Prebaked header-only 500 on HEAD 304 scratch overflow"),
        }

        // `LOW-2` part 2: Files > `MAX_VFS_HTTP_HEAP_FILE` return 503 consistently for BOTH
        // `GET` (with body) and `HEAD` (header-only), both carrying full `HTTPS_SECURITY_HEADERS`!
        struct OversizedVfs;
        impl HttpVfs for OversizedVfs {
            fn http_stat(&self, clean_path: &str) -> Option<bao_sftp::HttpFileMeta> {
                (clean_path == "/huge.bin").then_some(bao_sftp::HttpFileMeta {
                    size: (MAX_VFS_HTTP_HEAP_FILE + 1) as u32,
                    mtime: 1_700_000_000,
                    etag_crc32: 0x1234_5678,
                    content_type: "application/octet-stream",
                    is_ram: false,
                })
            }

            fn http_read_chunk(
                &self,
                _clean_path: &str,
                _offset: u32,
                _out: &mut [u8],
            ) -> Result<usize, bao_sftp::FsError> {
                panic!("oversized VFS file must never be read")
            }
        }

        let mut app_huge = DemoAppHandler::new(&mut cache, BaoHttpApp::with_defaults());
        let oversized = OversizedVfs;
        let mut view = DemoAppWithVfs {
            app: &mut app_huge,
            vfs: Some(&oversized),
        };
        let req_huge_get = HttpRequestView {
            method: HttpMethod::Get,
            path: "/huge.bin",
            ..base_req
        };
        match view.handle(&req_huge_get, &metrics, &acme, &mut scratch) {
            ResponseBody::Prebaked(bytes) => assert_eq!(bytes, HTTPS_FALLBACK_503),
            _ => panic!("expected Prebaked 503 for oversized GET"),
        }
        let req_huge_head = HttpRequestView {
            method: HttpMethod::Head,
            ..req_huge_get
        };
        match view.handle(&req_huge_head, &metrics, &acme, &mut scratch) {
            ResponseBody::Prebaked(bytes) => assert_eq!(bytes, HTTPS_FALLBACK_503_HEAD),
            _ => panic!("expected Prebaked header-only 503 for oversized HEAD"),
        }
    }
}
