#![no_std]
#![forbid(unsafe_code)]
//! Zero-allocation `#![no_std]` minimalist `cgit`-style XIP RRAM source-tree browser
//! and deterministic `/src.tar.gz` responder for `bao-httpd` on Baochip-1x.
//!
//! All HTML pages, directory listings, shared stylesheet `/src/s.css`, and
//! `/src.tar.gz` are pre-generated and pre-compressed (Gzip-9 for `/src/*` HTML;
//! plain CSS for `/src/s.css`; raw `.tar.gz` for `/src.tar.gz`) at compile time in
//! `build.rs` and served zero-copy straight from XIP RRAM via
//! [`ResponseBody::SplitStatic`] (dynamically formatted HTTP/1.1 headers + static
//! XIP RRAM payload).
//!
//! Runtime footprint:
//! - **0 heap allocations** (crate does not even link `alloc`)
//! - **0 B static SRAM** (`.bss` = 0, `.data` = 0)
//! - **O(log N)** binary-search routing over [`SRC_ROUTES`]
//! - Feature-gated behind `embed-source` (disable for `sram-boot` -> **0 B** `.rodata`).

#[cfg(feature = "embed-source")]
use bao_traits::http_util::{
    BufFull, HTTPS_FALLBACK_500, HTTPS_FALLBACK_500_HEAD, HTTPS_SECURITY_HEADERS, ScratchBuf,
    etag_matches, write_304_into, write_https_405_into,
};
#[cfg(feature = "embed-source")]
use bao_traits::HttpMethod;
use bao_traits::{HttpRequestView, ResponseBody};

/// One pre-baked XIP RRAM route entry generated at compile time.
#[derive(Debug, Clone, Copy)]
pub struct SrcEntry {
    /// Exact HTTP route path (e.g. `"/src/"`, `"/src/s.css"`, `"/src/crates/tls-slim/src/lib.rs"`, `"/src.tar.gz"`).
    pub path: &'static str,
    /// Representation-specific strong `ETag` (gzip HTML, CSS, or tarball on `/src.tar.gz`).
    pub etag: &'static str,
    /// Pre-baked raw response payload in XIP RRAM (gzipped HTML for `/src/*`,
    /// plain CSS for `/src/s.css`, or raw `.tar.gz` for `/src.tar.gz`).
    pub body: &'static [u8],
}

impl SrcEntry {
    /// Pre-baked response payload (`&'static [u8]` in XIP RRAM).
    #[inline]
    pub const fn body(&self) -> &'static [u8] {
        self.body
    }

    /// Representation-specific strong `ETag`.
    #[inline]
    pub const fn etag(&self) -> &'static str {
        self.etag
    }
}

include!(concat!(env!("OUT_DIR"), "/src_routes.rs"));

/// Binary-search [`SRC_ROUTES`] by exact route path in O(log N) with zero allocations.
#[inline]
pub fn lookup_src_route(path: &str) -> Option<&'static SrcEntry> {
    if SRC_ROUTES.is_empty() {
        return None;
    }
    SRC_ROUTES
        .binary_search_by(|e| e.path.as_bytes().cmp(path.as_bytes()))
        .ok()
        .map(|idx| &SRC_ROUTES[idx])
}

/// Route `/src`, `/src/...`, and `/src.tar.gz` requests with zero heap allocations
/// and zero static SRAM.
///
/// Returns `None` for non-`/src*` routes (or when `embed-source` is disabled) so
/// `bao-server` falls through to `/` / `/status` / standard `404`.
#[cfg(not(feature = "embed-source"))]
#[inline]
pub fn handle_src_request<'a>(
    _req: &HttpRequestView<'_>,
    _scratch: &mut [u8],
) -> Option<ResponseBody<'a>> {
    None
}

/// Route `/src`, `/src/...`, and `/src.tar.gz` requests with zero heap allocations
/// and zero static SRAM.
///
/// - `GET`: formats HTTP/1.1 200 headers dynamically into `scratch` and streams the
///   pre-baked XIP RRAM body zero-copy via [`ResponseBody::SplitStatic`]
/// - `HEAD`: returns the dynamically formatted header-only response via [`ResponseBody::Dynamic`]
/// - `/src.tar.gz`: emits `Connection: close` and `Accept-Ranges: none` (`force_close: true`)
/// - `/src/s.css`: shared stylesheet (`text/css; charset=utf-8`) enabling strict `style-src 'self'` CSP
/// - `If-None-Match`: returns `304 Not Modified`
/// - `/src` (and `/src/<dir>` missing trailing slash): returns `301 Moved Permanently`
/// - `POST` / other methods on `/src*`: returns `405 Method Not Allowed` (`Allow: GET, HEAD`)
/// - Non-`/src*` routes (and unknown `/src/...` paths): returns `None`
#[cfg(feature = "embed-source")]
pub fn handle_src_request<'a>(
    req: &HttpRequestView<'_>,
    scratch: &mut [u8],
) -> Option<ResponseBody<'a>> {
    let path = strip_query(req.path);
    if !is_src_namespace(path) {
        return None;
    }

    if req.method != HttpMethod::Get && req.method != HttpMethod::Head {
        return Some(dynamic_or_500(
            write_https_405_into(scratch, req.keep_alive),
            false,
        ));
    }

    let head_only = req.method == HttpMethod::Head;

    if path == "/src" {
        return Some(write_301("/src/", req.keep_alive, head_only, scratch));
    }

    if let Some(entry) = lookup_src_route(path) {
        let is_tarball = path == "/src.tar.gz";
        let is_css = path == "/src/s.css";
        let etag = entry.etag();
        let keep_alive = req.keep_alive && !is_tarball;

        if let Some(inm) = req.if_none_match {
            if etag_matches(inm, etag) {
                let vary_encoding = !is_tarball && !is_css;
                return Some(dynamic_or_500(
                    write_304_into(
                        scratch,
                        keep_alive,
                        etag,
                        "public, max-age=86400",
                        vary_encoding,
                    ),
                    head_only,
                ));
            }
        }

        let head_len = match write_200_header(
            is_tarball,
            is_css,
            entry.body.len(),
            etag,
            keep_alive,
            scratch,
        ) {
            Ok(n) => n,
            Err(_) => {
                return Some(ResponseBody::Static(if head_only {
                    HTTPS_FALLBACK_500_HEAD
                } else {
                    HTTPS_FALLBACK_500
                }));
            }
        };

        if head_only {
            return Some(ResponseBody::Dynamic(head_len));
        }

        return Some(ResponseBody::SplitStatic {
            head_len,
            body: entry.body,
            force_close: !keep_alive,
        });
    }

    // Redirect `/src/<dir>` (missing trailing slash) -> `301 /src/<dir>/` if it is a known dir.
    if !path.ends_with('/') {
        if let Some(dir_entry) = lookup_dir_without_slash(path) {
            return Some(write_301(dir_entry.path, req.keep_alive, head_only, scratch));
        }
    }

    None
}

#[cfg(feature = "embed-source")]
#[inline]
fn is_src_namespace(path: &str) -> bool {
    path == "/src" || path == "/src.tar.gz" || path.starts_with("/src/")
}

#[cfg(feature = "embed-source")]
#[inline]
fn strip_query(path: &str) -> &str {
    match path.as_bytes().iter().position(|&b| b == b'?') {
        Some(idx) => &path[..idx],
        None => path,
    }
}

#[cfg(feature = "embed-source")]
#[inline]
fn lookup_dir_without_slash(path: &str) -> Option<&'static SrcEntry> {
    let req = path.as_bytes();
    SRC_ROUTES
        .binary_search_by(|e| cmp_entry_to_path_with_slash(e.path.as_bytes(), req))
        .ok()
        .map(|idx| &SRC_ROUTES[idx])
}

#[cfg(feature = "embed-source")]
#[inline]
fn cmp_entry_to_path_with_slash(entry: &[u8], req: &[u8]) -> core::cmp::Ordering {
    use core::cmp::Ordering;
    let common = entry.len().min(req.len());
    match entry[..common].cmp(&req[..common]) {
        Ordering::Equal => {}
        ord => return ord,
    }
    if entry.len() <= req.len() {
        Ordering::Less
    } else {
        match entry[req.len()].cmp(&b'/') {
            Ordering::Equal => {
                if entry.len() == req.len() + 1 {
                    Ordering::Equal
                } else {
                    Ordering::Greater
                }
            }
            ord => ord,
        }
    }
}

#[cfg(feature = "embed-source")]
#[inline]
fn dynamic_or_500(res: Result<usize, BufFull>, head_only: bool) -> ResponseBody<'static> {
    match res {
        Ok(n) => ResponseBody::Dynamic(n),
        Err(_) => ResponseBody::Static(if head_only {
            HTTPS_FALLBACK_500_HEAD
        } else {
            HTTPS_FALLBACK_500
        }),
    }
}

#[cfg(feature = "embed-source")]
#[inline(never)]
fn write_200_header(
    is_tarball: bool,
    is_css: bool,
    body_len: usize,
    etag: &str,
    keep_alive: bool,
    scratch: &mut [u8],
) -> Result<usize, BufFull> {
    let (ct_extra, suffix) = if is_tarball {
        (
            "application/gzip\r\nContent-Disposition: attachment; filename=\"bao-httpd-src.tar.gz\"",
            "\r\nCache-Control: public, max-age=86400, immutable\r\nAccept-Ranges: none\r\n",
        )
    } else if is_css {
        (
            "text/css; charset=utf-8",
            "\r\nCache-Control: public, max-age=86400\r\n",
        )
    } else {
        (
            "text/html; charset=utf-8\r\nContent-Encoding: gzip",
            concat!(
                "\r\nCache-Control: public, max-age=86400\r\n",
                "Vary: Accept-Encoding\r\n",
                "Content-Security-Policy: default-src 'none'; style-src 'self'; base-uri 'none'; frame-ancestors 'none'\r\n",
            ),
        )
    };
    let mut w = ScratchBuf::new(scratch);
    w.push_str("HTTP/1.1 200 OK\r\nContent-Type: ");
    w.push_str(ct_extra);
    w.push_str("\r\nContent-Length: ");
    w.push_usize(body_len);
    w.push_str("\r\nETag: ");
    w.push_str(etag);
    w.push_str(suffix);
    w.push_str(HTTPS_SECURITY_HEADERS);
    w.push_conn_tail(keep_alive);
    w.finish()
}

#[cfg(feature = "embed-source")]
#[cold]
#[inline(never)]
fn write_301(
    location: &str,
    keep_alive: bool,
    head_only: bool,
    scratch: &mut [u8],
) -> ResponseBody<'static> {
    let mut w = ScratchBuf::new(scratch);
    w.push_str("HTTP/1.1 301 Moved Permanently\r\nLocation: ");
    w.push_str(location);
    w.push_str("\r\nContent-Length: 0\r\nCache-Control: public, max-age=86400\r\n");
    w.push_str(HTTPS_SECURITY_HEADERS);
    w.push_conn_tail(keep_alive);
    dynamic_or_500(w.finish(), head_only)
}

#[cfg(all(test, feature = "embed-source"))]
mod tests {
    extern crate std;

    use std::collections::BTreeMap;
    use std::io::{Read, Write};
    use std::process::Command;
    use std::string::String;
    use std::vec::Vec;

    use bao_traits::{HttpMethod, HttpRequestView, ResponseBody};
    use flate2::read::GzDecoder;
    use flate2::{Compression, GzBuilder};

    use crate::{
        SRC_DIR_COUNT, SRC_FILE_COUNT, SRC_HTML_GZ_BYTES, SRC_ROUTES, SRC_TARBALL_BYTES,
        handle_src_request, lookup_src_route,
    };

    fn make_req<'a>(method: HttpMethod, path: &'a str) -> HttpRequestView<'a> {
        HttpRequestView {
            method,
            path,
            accept_brotli: true,
            accept_gzip: true,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        }
    }

    fn decompress_gzip(input: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        let mut dec = GzDecoder::new(input);
        dec.read_to_end(&mut out).expect("gzip decompress");
        out
    }

    fn parse_ustar(tar: &[u8]) -> BTreeMap<String, (u32, u64, u64, u64, Vec<u8>)> {
        assert_eq!(tar.len() % 512, 0, "tar must be 512-byte aligned");
        let mut out = BTreeMap::new();
        let mut off = 0;
        while off + 512 <= tar.len() {
            let hdr = &tar[off..off + 512];
            if hdr.iter().all(|&b| b == 0) {
                break;
            }
            assert_eq!(&hdr[257..263], b"ustar\0", "ustar magic");
            assert_eq!(&hdr[263..265], b"00", "ustar version");

            let stored_cksum = parse_octal(&hdr[148..156]);
            let mut sum = 0u64;
            for (i, &b) in hdr.iter().enumerate() {
                if (148..156).contains(&i) {
                    sum += u64::from(b' ');
                } else {
                    sum += u64::from(b);
                }
            }
            assert_eq!(stored_cksum, sum, "tar header checksum mismatch at {off}");

            let name = cstr(&hdr[0..100]);
            let prefix = cstr(&hdr[345..500]);
            let full_path = if prefix.is_empty() {
                name
            } else {
                std::format!("{prefix}/{name}")
            };
            let mode = parse_octal(&hdr[100..108]) as u32;
            let uid = parse_octal(&hdr[108..116]);
            let gid = parse_octal(&hdr[116..124]);
            let size = parse_octal(&hdr[124..136]) as usize;
            let mtime = parse_octal(&hdr[136..148]);
            assert_eq!(hdr[156], b'0', "expected regular file");

            let data_start = off + 512;
            let data_end = data_start + size;
            let data = tar[data_start..data_end].to_vec();
            out.insert(full_path, (mode, uid, gid, mtime, data));

            let padded = (size + 511) & !511;
            off = data_start + padded;
        }
        out
    }

    fn rebuild_ustar(entries: &BTreeMap<String, (u32, u64, u64, u64, Vec<u8>)>) -> Vec<u8> {
        let mut tar = Vec::new();
        for (rel, (mode, uid, gid, mtime, data)) in entries {
            let mut hdr = [0u8; 512];
            let b = rel.as_bytes();
            hdr[..b.len()].copy_from_slice(b);
            write_oct(&mut hdr[100..108], u64::from(*mode), 7);
            write_oct(&mut hdr[108..116], *uid, 7);
            write_oct(&mut hdr[116..124], *gid, 7);
            write_oct(&mut hdr[124..136], data.len() as u64, 11);
            write_oct(&mut hdr[136..148], *mtime, 11);
            hdr[148..156].fill(b' ');
            hdr[156] = b'0';
            hdr[257..263].copy_from_slice(b"ustar\0");
            hdr[263..265].copy_from_slice(b"00");
            write_oct(&mut hdr[329..337], 0, 7);
            write_oct(&mut hdr[337..345], 0, 7);
            let sum: u32 = hdr.iter().map(|&x| u32::from(x)).sum();
            write_oct(&mut hdr[148..155], u64::from(sum), 6);
            hdr[155] = b' ';
            tar.extend_from_slice(&hdr);
            tar.extend_from_slice(data);
            let rem = data.len() % 512;
            if rem != 0 {
                tar.resize(tar.len() + (512 - rem), 0);
            }
        }
        tar.resize(tar.len() + 1024, 0);
        tar
    }

    fn write_oct(dst: &mut [u8], val: u64, digits: usize) {
        let s = std::format!("{val:0digits$o}");
        dst[..digits].copy_from_slice(s.as_bytes());
        dst[digits] = 0;
    }

    fn parse_octal(field: &[u8]) -> u64 {
        let s = core::str::from_utf8(field)
            .expect("octal utf8")
            .trim_matches(|c: char| c == '\0' || c == ' ');
        if s.is_empty() {
            0
        } else {
            u64::from_str_radix(s, 8).expect("valid octal")
        }
    }

    fn cstr(field: &[u8]) -> String {
        let end = field.iter().position(|&b| b == 0).unwrap_or(field.len());
        String::from_utf8(field[..end].to_vec()).expect("utf8 path")
    }

    #[test]
    fn route_table_is_sorted_complete_and_within_rram_budget() {
        assert!(
            SRC_FILE_COUNT >= 150,
            "expected >=150 allowlisted files (complete reproducible tree), got {SRC_FILE_COUNT}"
        );
        assert!(SRC_DIR_COUNT >= 25, "expected >=25 directories, got {SRC_DIR_COUNT}");
        assert_eq!(SRC_ROUTES.len(), 2 + SRC_DIR_COUNT + SRC_FILE_COUNT);

        for w in SRC_ROUTES.windows(2) {
            assert!(
                w[0].path.as_bytes() < w[1].path.as_bytes(),
                "SRC_ROUTES not strictly sorted: {} vs {}",
                w[0].path,
                w[1].path
            );
        }

        for entry in SRC_ROUTES {
            let found = lookup_src_route(entry.path).expect("lookup must succeed");
            assert_eq!(found.path, entry.path);
        }

        // Verify all critical reproducible build inputs are present.
        for required in [
            "/src/",
            "/src/s.css",
            "/src.tar.gz",
            "/src/crates/tls-slim/src/lib.rs",
            "/src/crates/bao-traits/src/lib.rs",
            "/src/crates/src-browser/src/lib.rs",
            "/src/crates/bao-sim-host/Cargo.toml",
            "/src/crates/bao1x-p256-bio/src/lib.rs",
            "/src/crates/bao1x-p256-bio/blobs/p256_3core_c0.bin",
            "/src/crates/bao1x-p256-bio/blobs/p256_3core_c1.bin",
            "/src/crates/bao1x-p256-bio/blobs/p256_3core_c2.bin",
            "/src/crates/bao1x-mlkem-bio/src/lib.rs",
            "/src/crates/bao1x-mlkem-bio/blobs/baoweb_2k1p_768_c0.bin",
            "/src/crates/bao1x-mlkem-bio/blobs/baoweb_2k1p_768_c1.bin",
            "/src/crates/bao1x-mlkem-bio/blobs/baoweb_2k1p_768_c2.bin",
            "/src/crates/bao1x-acme-net/certs/isrg_root_x2.der",
            "/src/README.md",
            "/src/crates/http-core/site/favicon.svg",
            "/src/crates/http-core/site/robots.txt",
            "/src/crates/bao1x-zkne-sym/blobs/ghash_shoup22_dma_c3.bin",
            "/src/tools/bao_flash.py",
            "/src/bins/bao1x-httpd/src/main.rs",
            "/src/bins/bao1x-httpd/Cargo.lock",
        ] {
            assert!(
                lookup_src_route(required).is_some(),
                "missing required reproducible build route: {required}"
            );
        }
        assert!(
            lookup_src_route("/src/crates/http-core/site/index.html").is_none(),
            "dead index.html must not be served in /src/ or /src.tar.gz"
        );

        let total_rodata_payload = SRC_HTML_GZ_BYTES + SRC_TARBALL_BYTES;
        std::eprintln!(
            "src-browser baked stats: files={SRC_FILE_COUNT}, dirs={SRC_DIR_COUNT}, \
             tarball={SRC_TARBALL_BYTES} B ({:.1} KiB), html_gz={SRC_HTML_GZ_BYTES} B ({:.1} KiB), \
             total={total_rodata_payload} B ({:.1} KiB / {:.2} MiB)",
            SRC_TARBALL_BYTES as f64 / 1024.0,
            SRC_HTML_GZ_BYTES as f64 / 1024.0,
            total_rodata_payload as f64 / 1024.0,
            total_rodata_payload as f64 / (1024.0 * 1024.0),
        );
        // Firmware XIP RRAM ceiling is 0x6006_0300..0x603B_0000 (3,391 KiB); leave >= 700 KiB for .text + .rodata.
        assert!(
            total_rodata_payload < 2_700_000,
            "total payload ({total_rodata_payload} B) exceeds 2.7 MB RRAM self-host budget!"
        );
    }

    #[test]
    fn gzip_only_static_streaming_and_tarball_headers_every_route() {
        let mut scratch = [0u8; 4096];

        for entry in SRC_ROUTES {
            if entry.path == "/src.tar.gz" {
                let req = make_req(HttpMethod::Get, "/src.tar.gz");
                let (head_len, body, force_close) =
                    match handle_src_request(&req, &mut scratch).expect("tarball hit") {
                        ResponseBody::SplitStatic {
                            head_len,
                            body,
                            force_close,
                        } => (head_len, body, force_close),
                        _ => panic!("/src.tar.gz MUST stream via ResponseBody::SplitStatic"),
                    };
                assert!(force_close, "/src.tar.gz MUST set force_close = true");
                let hdr = core::str::from_utf8(&scratch[..head_len]).expect("hdr utf8");
                assert!(hdr.starts_with("HTTP/1.1 200 OK\r\n"));
                assert!(hdr.ends_with("\r\n\r\n"));
                assert!(hdr.contains("Content-Type: application/gzip\r\n"));
                assert!(hdr.contains(
                    "Content-Disposition: attachment; filename=\"bao-httpd-src.tar.gz\"\r\n"
                ));
                assert!(!hdr.contains("Content-Encoding:"));
                assert!(hdr.contains(&std::format!("Content-Length: {}\r\n", SRC_TARBALL_BYTES)));
                assert!(hdr.contains(&std::format!("ETag: {}\r\n", entry.etag)));
                assert!(hdr.contains("Accept-Ranges: none\r\n"));
                assert!(hdr.contains("Connection: close\r\n"));
                assert!(hdr.contains("Cache-Control: public, max-age=86400, immutable\r\n"));
                assert!(hdr.contains("X-Content-Type-Options: nosniff\r\n"));
                assert!(hdr.contains("X-Frame-Options: DENY\r\n"));
                assert!(hdr.contains("Referrer-Policy: no-referrer\r\n"));
                assert!(hdr.contains("Strict-Transport-Security: max-age=31536000\r\n"));
                assert_eq!(body.len(), SRC_TARBALL_BYTES);
                continue;
            }

            if entry.path == "/src/s.css" {
                let req = make_req(HttpMethod::Get, "/src/s.css");
                let (head_len, body, force_close) =
                    match handle_src_request(&req, &mut scratch).expect("css hit") {
                        ResponseBody::SplitStatic {
                            head_len,
                            body,
                            force_close,
                        } => (head_len, body, force_close),
                        _ => panic!("/src/s.css MUST stream via ResponseBody::SplitStatic"),
                    };
                assert!(!force_close);
                let hdr = core::str::from_utf8(&scratch[..head_len]).expect("hdr utf8");
                assert!(hdr.starts_with("HTTP/1.1 200 OK\r\n"));
                assert!(hdr.ends_with("\r\n\r\n"));
                assert!(hdr.contains("Content-Type: text/css; charset=utf-8\r\n"));
                assert!(!hdr.contains("Content-Encoding:"));
                assert!(hdr.contains(&std::format!("Content-Length: {}\r\n", body.len())));
                assert!(hdr.contains(&std::format!("ETag: {}\r\n", entry.etag)));
                assert!(hdr.contains("Cache-Control: public, max-age=86400\r\n"));
                assert!(hdr.contains("X-Content-Type-Options: nosniff\r\n"));
                assert!(hdr.contains("X-Frame-Options: DENY\r\n"));
                assert!(hdr.contains("Referrer-Policy: no-referrer\r\n"));
                assert!(hdr.contains("Strict-Transport-Security: max-age=31536000\r\n"));
                assert!(hdr.contains("Connection: keep-alive\r\n"));
                let css = core::str::from_utf8(body).expect("css utf8");
                assert!(css.contains("body{"));
                assert!(css.contains("monospace"));
                continue;
            }

            let req = make_req(HttpMethod::Get, entry.path);
            let (head_len, body_gz, force_close) =
                match handle_src_request(&req, &mut scratch).expect("route hit") {
                    ResponseBody::SplitStatic {
                        head_len,
                        body,
                        force_close,
                    } => (head_len, body, force_close),
                    _ => panic!("keep-alive GET {} MUST be SplitStatic", entry.path),
                };
            assert!(!force_close);
            let hdr_gz = core::str::from_utf8(&scratch[..head_len]).expect("hdr utf8");
            assert!(hdr_gz.starts_with("HTTP/1.1 200 OK\r\n"));
            assert!(hdr_gz.ends_with("\r\n\r\n"));
            assert!(hdr_gz.contains("Content-Type: text/html; charset=utf-8\r\n"));
            assert!(hdr_gz.contains("Content-Encoding: gzip\r\n"));
            assert!(hdr_gz.contains(&std::format!("Content-Length: {}\r\n", body_gz.len())));
            assert!(hdr_gz.contains(&std::format!("ETag: {}\r\n", entry.etag)));
            assert!(hdr_gz.contains("Cache-Control: public, max-age=86400\r\n"));
            assert!(hdr_gz.contains("Vary: Accept-Encoding\r\n"));
            assert!(hdr_gz.contains(
                "Content-Security-Policy: default-src 'none'; style-src 'self'; base-uri 'none'; frame-ancestors 'none'\r\n"
            ));
            assert!(hdr_gz.contains("X-Content-Type-Options: nosniff\r\n"));
            assert!(hdr_gz.contains("X-Frame-Options: DENY\r\n"));
            assert!(hdr_gz.contains("Referrer-Policy: no-referrer\r\n"));
            assert!(hdr_gz.contains("Strict-Transport-Security: max-age=31536000\r\n"));
            assert!(hdr_gz.contains("Connection: keep-alive\r\n"));

            let html_gz = decompress_gzip(body_gz);
            let html = core::str::from_utf8(&html_gz).expect("valid utf8 html");
            assert!(html.starts_with("<!doctype html>"));
            assert!(html.contains("<link rel=stylesheet href=/src/s.css>"));
            assert!(!html.contains("<style>"), "inline <style> must be deduplicated on {}", entry.path);
            assert!(html.contains("Bao1x tech demo — not for production use"));
            assert!(html.contains("/src.tar.gz"));
            assert!(!html.contains("<script"), "zero JS invariant violated on {}", entry.path);
        }
    }

    #[test]
    fn html_escaping_and_line_numbers_verified() {
        let entry = lookup_src_route("/src/crates/bao-traits/src/lib.rs").expect("bao-traits");
        let html_bytes = decompress_gzip(entry.body);
        let html = core::str::from_utf8(&html_bytes).expect("utf8");

        assert!(html.contains("<pre>#![no_std]"));
        assert!(html.contains("&lt;"));
        assert!(html.contains("&gt;"));
        assert!(html.contains("&amp;"));
        assert!(html.contains("&#39;"));
        assert!(html.contains("sha256 "));
        assert!(html.contains("<a href=\"/src/crates/bao-traits/src/\">parent</a>"));

        let pre_start = html.find("<pre>").expect("<pre>");
        let pre_end = html.find("</pre>").expect("</pre>");
        let pre_inner = &html[pre_start + 5..pre_end];
        assert!(!pre_inner.contains('<'), "unescaped '<' inside <pre>!");
        assert!(!pre_inner.contains('>'), "unescaped '>' inside <pre>!");

        // QW-5: inline #[cfg(test)] modules are omitted from embedded .rs files.
        let mlkem_entry =
            lookup_src_route("/src/crates/bao1x-mlkem-bio/src/lib.rs").expect("mlkem lib.rs");
        let mlkem_html = String::from_utf8(decompress_gzip(mlkem_entry.body)).unwrap();
        assert!(mlkem_html.contains("pub use bio3_driver::Bio3Mlkem768Driver;"));
        assert!(mlkem_html.contains("// [inline #[cfg(test)] module omitted]"));
        assert!(!mlkem_html.contains("KAT1_EK_HEX"));
    }

    #[test]
    fn directory_listing_format_and_breadcrumbs() {
        let root_entry = lookup_src_route("/src/").expect("/src/");
        let html = String::from_utf8(decompress_gzip(root_entry.body)).unwrap();
        assert!(html.contains("<th>mode</th>"));
        assert!(html.contains("<th>name</th>"));
        assert!(html.contains("<a href=\"/src/crates/\">crates/</a>"));
        assert!(html.contains("<a href=\"/src/bins/\">bins/</a>"));
        assert!(html.contains("<a href=\"/src/tools/\">tools/</a>"));
        assert!(!html.contains("../</a>"), "root /src/ should not have ../");

        let sub_entry = lookup_src_route("/src/crates/tls-slim/").expect("/src/crates/tls-slim/");
        let sub_html = String::from_utf8(decompress_gzip(sub_entry.body)).unwrap();
        assert!(sub_html.contains("<a href=\"/src/crates/\">../</a>"));
        assert!(sub_html.contains("<a href=\"/src/crates/tls-slim/Cargo.toml\">Cargo.toml</a>"));
        assert!(sub_html.contains("<a href=\"/src/crates/tls-slim/src/\">src/</a>"));
    }

    #[test]
    fn head_304_301_405_and_fallthrough_routing() {
        let mut scratch = [0u8; 2048];

        for p in [
            "/",
            "/status",
            "/status.json",
            "/status.txt",
            "/stats",
            "/srcfoo",
            "/srcevil",
        ] {
            let req = make_req(HttpMethod::Get, p);
            assert!(
                handle_src_request(&req, &mut scratch).is_none(),
                "path {p} must fall through"
            );
        }

        let req_404 = make_req(HttpMethod::Get, "/src/does/not/exist.rs");
        assert!(handle_src_request(&req_404, &mut scratch).is_none());

        let req_redir = make_req(HttpMethod::Get, "/src");
        let n = match handle_src_request(&req_redir, &mut scratch).unwrap() {
            ResponseBody::Dynamic(n) => n,
            _ => panic!("expected Dynamic 301"),
        };
        let redir_str = core::str::from_utf8(&scratch[..n]).unwrap();
        assert!(redir_str.starts_with("HTTP/1.1 301 Moved Permanently\r\n"));
        assert!(redir_str.contains("Location: /src/\r\n"));

        let req_dir_redir = make_req(HttpMethod::Get, "/src/crates/tls-slim?ref=hn");
        let n = match handle_src_request(&req_dir_redir, &mut scratch).unwrap() {
            ResponseBody::Dynamic(n) => n,
            _ => panic!("expected Dynamic 301"),
        };
        let dir_redir_str = core::str::from_utf8(&scratch[..n]).unwrap();
        assert!(dir_redir_str.starts_with("HTTP/1.1 301 Moved Permanently\r\n"));
        assert!(dir_redir_str.contains("Location: /src/crates/tls-slim/\r\n"));

        for p in ["/src", "/src/", "/src/s.css", "/src.tar.gz", "/src/crates/tls-slim/src/lib.rs"] {
            let req_post = make_req(HttpMethod::Post, p);
            let n = match handle_src_request(&req_post, &mut scratch).unwrap() {
                ResponseBody::Dynamic(n) => n,
                _ => panic!("expected Dynamic 405"),
            };
            let s = core::str::from_utf8(&scratch[..n]).unwrap();
            assert!(s.starts_with("HTTP/1.1 405 Method Not Allowed\r\n"));
            assert!(s.contains("Allow: GET, HEAD\r\n"));
            assert!(s.contains("Cache-Control: no-store\r\n"));
            assert!(s.contains("X-Content-Type-Options: nosniff\r\n"));
            assert!(s.contains("X-Frame-Options: DENY\r\n"));
            assert!(s.contains("Referrer-Policy: no-referrer\r\n"));
            assert!(s.contains("Strict-Transport-Security: max-age=31536000\r\n"));
        }

        let req_head = make_req(HttpMethod::Head, "/src/");
        let n = match handle_src_request(&req_head, &mut scratch).unwrap() {
            ResponseBody::Dynamic(n) => n,
            _ => panic!("expected Dynamic HEAD"),
        };
        let head_str = core::str::from_utf8(&scratch[..n]).unwrap();
        assert!(head_str.ends_with("Connection: keep-alive\r\n\r\n"));
        assert!(head_str.starts_with("HTTP/1.1 200 OK\r\n"));

        let mut req_head_close = make_req(HttpMethod::Head, "/src/");
        req_head_close.keep_alive = false;
        let n = match handle_src_request(&req_head_close, &mut scratch).unwrap() {
            ResponseBody::Dynamic(n) => n,
            _ => panic!("expected Dynamic HEAD close"),
        };
        let s = core::str::from_utf8(&scratch[..n]).unwrap();
        assert!(s.ends_with("Connection: close\r\n\r\n"));

        // GET with keep_alive=false must emit Connection: close AND force_close=true (Audit #67 LOW).
        let mut req_get_close = make_req(HttpMethod::Get, "/src/crates/bao-server/src/lib.rs");
        req_get_close.keep_alive = false;
        let (head_len, _body, force_close) =
            match handle_src_request(&req_get_close, &mut scratch).unwrap() {
                ResponseBody::SplitStatic {
                    head_len,
                    body,
                    force_close,
                } => (head_len, body, force_close),
                _ => panic!("expected SplitStatic for close GET"),
            };
        assert!(force_close);
        let hdr_close = core::str::from_utf8(&scratch[..head_len]).unwrap();
        assert!(hdr_close.ends_with("Connection: close\r\n\r\n"));

        let entry = lookup_src_route("/src/").unwrap();
        for inm in [
            entry.etag,
            &std::format!("W/{}", entry.etag),
            &std::format!("\"other\", {}, \"z\"", entry.etag),
            "*",
        ] {
            let mut req_304 = make_req(HttpMethod::Get, "/src/");
            req_304.if_none_match = Some(inm);
            let n = match handle_src_request(&req_304, &mut scratch).unwrap() {
                ResponseBody::Dynamic(n) => n,
                _ => panic!("expected Dynamic 304 for inm={inm}"),
            };
            let s = core::str::from_utf8(&scratch[..n]).unwrap();
            assert!(s.starts_with("HTTP/1.1 304 Not Modified\r\n"));
            assert!(s.contains(&std::format!("ETag: {}\r\n", entry.etag)));
            assert!(s.contains("Vary: Accept-Encoding\r\n"));
        }

        // 304 on /src/s.css must NOT emit Vary: Accept-Encoding.
        let css_entry = lookup_src_route("/src/s.css").unwrap();
        let mut req_css_304 = make_req(HttpMethod::Get, "/src/s.css");
        req_css_304.if_none_match = Some(css_entry.etag);
        let n = match handle_src_request(&req_css_304, &mut scratch).unwrap() {
            ResponseBody::Dynamic(n) => n,
            _ => panic!("expected Dynamic 304 for /src/s.css"),
        };
        let css_304 = core::str::from_utf8(&scratch[..n]).unwrap();
        assert!(css_304.starts_with("HTTP/1.1 304 Not Modified\r\n"));
        assert!(!css_304.contains("Vary:"));

        let mut req_miss = make_req(HttpMethod::Get, "/src/");
        req_miss.if_none_match = Some("\"deadbeef-gz\"");
        assert!(matches!(
            handle_src_request(&req_miss, &mut scratch).unwrap(),
            ResponseBody::SplitStatic { .. }
        ));

        let mut empty_scratch = [];
        let req_post_tiny = make_req(HttpMethod::Post, "/src/");
        assert!(matches!(
            handle_src_request(&req_post_tiny, &mut empty_scratch).unwrap(),
            ResponseBody::Static(_)
        ));
        let req_redir_tiny = make_req(HttpMethod::Get, "/src");
        assert!(matches!(
            handle_src_request(&req_redir_tiny, &mut empty_scratch).unwrap(),
            ResponseBody::Static(_)
        ));
        let req_get_tiny = make_req(HttpMethod::Get, "/src/");
        assert!(matches!(
            handle_src_request(&req_get_tiny, &mut empty_scratch).unwrap(),
            ResponseBody::Static(b) if b == crate::HTTPS_FALLBACK_500
        ));
        let req_head_tiny = make_req(HttpMethod::Head, "/src/");
        assert!(matches!(
            handle_src_request(&req_head_tiny, &mut empty_scratch).unwrap(),
            ResponseBody::Static(b) if b == crate::HTTPS_FALLBACK_500_HEAD
        ));
        let fallback_500 = core::str::from_utf8(crate::HTTPS_FALLBACK_500).unwrap();
        assert!(fallback_500.contains("Cache-Control: no-store\r\n"));
        assert!(fallback_500.contains("X-Content-Type-Options: nosniff\r\n"));
    }

    #[test]
    fn tarball_is_valid_deterministic_and_matches_allowlist() {
        let tgz_entry = lookup_src_route("/src.tar.gz").expect("/src.tar.gz");
        let tgz_body = tgz_entry.body;

        assert_eq!(&tgz_body[0..3], &[0x1f, 0x8b, 0x08]);
        assert_eq!(&tgz_body[4..8], &[0, 0, 0, 0], "gzip mtime must be 0");
        assert_eq!(tgz_body[9], 3, "gzip OS must be 3 (Unix)");

        let tar_bytes = decompress_gzip(tgz_body);
        let entries = parse_ustar(&tar_bytes);
        assert_eq!(entries.len(), SRC_FILE_COUNT);

        let mut prev_path: Option<&str> = None;
        for (path, (mode, uid, gid, mtime, _data)) in &entries {
            assert_eq!(*uid, 0, "uid must be 0 for {path}");
            assert_eq!(*gid, 0, "gid must be 0 for {path}");
            assert_eq!(*mtime, 0, "mtime must be 0 for {path}");
            assert!(
                *mode == 0o644 || *mode == 0o755,
                "unexpected mode {mode:o} for {path}"
            );
            assert!(
                path.starts_with("crates/")
                    || path.starts_with("bins/")
                    || path.starts_with("tools/")
                    || path == "Cargo.lock"
                    || path == "README.md",
                "non-normalized tar path: {path}"
            );
            assert!(!path.contains("/target/") && !path.contains("/tests/"));
            if let Some(prev) = prev_path {
                assert!(prev.as_bytes() < path.as_bytes());
            }
            prev_path = Some(path.as_str());

            let route = std::format!("/src/{path}");
            assert!(
                lookup_src_route(&route).is_some(),
                "tarball file {path} missing HTML route {route}"
            );
        }

        // Re-serialize ustar + gzip-9 from the parsed entries and assert byte-for-byte determinism!
        let rebuilt_tar = rebuild_ustar(&entries);
        assert_eq!(
            rebuilt_tar, tar_bytes,
            "ustar archive not byte-for-byte deterministic"
        );
        let mut gz = GzBuilder::new()
            .mtime(0)
            .operating_system(3)
            .write(Vec::new(), Compression::best());
        gz.write_all(&rebuilt_tar).unwrap();
        let rebuilt_tgz = gz.finish().unwrap();
        assert_eq!(
            rebuilt_tgz, tgz_body,
            "gzip-9 stream not byte-for-byte deterministic"
        );

        // Cross-check with system `tar -tz` if available.
        if let Ok(mut child) = Command::new("tar")
            .args(["-tz"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
        {
            child.stdin.as_mut().unwrap().write_all(tgz_body).unwrap();
            let output = child.wait_with_output().unwrap();
            assert!(
                output.status.success(),
                "system tar -tz failed: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            let tar_list: Vec<&str> = core::str::from_utf8(&output.stdout)
                .unwrap()
                .lines()
                .collect();
            assert_eq!(tar_list.len(), SRC_FILE_COUNT);
        }
    }

    #[test]
    fn zero_secret_or_workstation_path_leaks_anywhere() {
        const FORBIDDEN_CS: &[&str] = &[
            concat!("BEGIN ", "PRIVATE KEY"),
            concat!("BEGIN RSA ", "PRIVATE KEY"),
            concat!("BEGIN EC ", "PRIVATE KEY"),
            concat!("BEGIN OPENSSH ", "PRIVATE KEY"),
            concat!("AK", "IA"),
            concat!("gh", "p_"),
            concat!("xo", "xb-"),
            concat!("/ho", "me/"),
            concat!("/Us", "ers/"),
            concat!("C:\\Us", "ers\\"),
        ];
        const FORBIDDEN_CI: &[&str] = &[
            concat!("ssh-", "ed25519 "),
            concat!("ssh-", "rsa "),
        ];

        let extra_ci: Vec<Vec<u8>> = std::env::var("BAO_EXTRA_DENY_PATTERNS")
            .ok()
            .map(|val| {
                val.split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(|s| s.as_bytes().to_vec())
                    .collect()
            })
            .unwrap_or_default();

        let assert_clean = |label: &str, data: &[u8]| {
            for pat in FORBIDDEN_CS {
                let needle = pat.as_bytes();
                assert!(
                    !data.windows(needle.len()).any(|w| w == needle),
                    "LEAK {pat:?} in {label}!"
                );
            }
            for pat in FORBIDDEN_CI {
                let needle = pat.as_bytes();
                assert!(
                    !data
                        .windows(needle.len())
                        .any(|w| w.eq_ignore_ascii_case(needle)),
                    "LEAK {pat:?} in {label}!"
                );
            }
            for pat in &extra_ci {
                assert!(
                    !data
                        .windows(pat.len())
                        .any(|w| w.eq_ignore_ascii_case(pat.as_slice())),
                    "LEAK {:?} in {label}!",
                    String::from_utf8_lossy(pat)
                );
            }
        };

        for entry in SRC_ROUTES {
            if entry.path == "/src.tar.gz" {
                let tar_bytes = decompress_gzip(entry.body);
                let entries = parse_ustar(&tar_bytes);
                for (path, (_, _, _, _, data)) in &entries {
                    assert_clean(&std::format!("tar-path:{path}"), path.as_bytes());
                    if !path.ends_with(".bin") && !path.ends_with(".der") {
                        assert_clean(&std::format!("tar:{path}"), data);
                    }
                }
            } else if entry.path == "/src/s.css" {
                assert_clean(entry.path, entry.body);
            } else {
                let html = decompress_gzip(entry.body);
                assert_clean(entry.path, &html);
            }
        }
    }
}

#[cfg(all(test, not(feature = "embed-source")))]
mod tests_disabled {
    use bao_traits::{HttpMethod, HttpRequestView};

    use crate::{
        SRC_DIR_COUNT, SRC_FILE_COUNT, SRC_ROUTES, SRC_TARBALL_BYTES, handle_src_request,
        lookup_src_route,
    };

    #[test]
    fn disabled_embed_source_is_empty_and_falls_through() {
        assert_eq!(SRC_FILE_COUNT, 0);
        assert_eq!(SRC_DIR_COUNT, 0);
        assert_eq!(SRC_TARBALL_BYTES, 0);
        assert!(SRC_ROUTES.is_empty());
        assert!(lookup_src_route("/src/").is_none());
        assert!(lookup_src_route("/src.tar.gz").is_none());

        let mut scratch = [0u8; 256];
        for path in ["/src", "/src/", "/src.tar.gz", "/"] {
            let req = HttpRequestView {
                method: HttpMethod::Get,
                path,
                accept_brotli: true,
                accept_gzip: true,
                if_none_match: None,
                keep_alive: true,
                body: &[],
            };
            assert!(handle_src_request(&req, &mut scratch).is_none());
        }
    }
}
