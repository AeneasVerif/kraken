//! Minimal HTTP/1.1 ACME request formatter and streaming response parser.
//!
//! Handles only what RFC 8555 ACME v2 needs: `GET`/`HEAD`/`POST`, `Content-Length`,
//! `Transfer-Encoding: chunked`, and the headers `Replay-Nonce`, `Location`,
//! `Retry-After`, and `Date`. Supports both `https://` and plain `http://` (for `bao-mock-ca`).

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use acme_min::{AcmeHttpRequest, AcmeHttpResponse};
use bao_traits::HttpMethod;

/// Hard cap on buffered HTTP response headers (8 KiB).
pub const MAX_HTTP_HEADER_BYTES: usize = 8_192;
/// Hard cap on buffered HTTP response body (32 KiB; ACME certs + directory are < 8 KiB).
pub const MAX_HTTP_BODY_BYTES: usize = 32_768;
/// Hard cap on buffered HTTP/1.1 chunked trailer section (2 KiB, `MED-5`).
pub const MAX_HTTP_TRAILER_BYTES: usize = 2_048;
/// Maximum number of `1xx` interim responses skipped before rejecting (`MED-5`).
pub const MAX_HTTP_INTERIM_RESPONSES: u8 = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HttpError {
    InvalidUrl,
    MalformedResponse,
    HeadersTooLarge,
    BodyTooLarge,
    UnexpectedEof,
}

/// Parsed `http://` or `https://` URL.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedUrl {
    pub use_tls: bool,
    pub host: String,
    pub port: u16,
    pub path: String,
}

impl ParsedUrl {
    pub fn parse(url: &str) -> Result<Self, HttpError> {
        let (use_tls, rest) = if let Some(r) = url.strip_prefix("https://") {
            (true, r)
        } else if let Some(r) = url.strip_prefix("http://") {
            (false, r)
        } else {
            return Err(HttpError::InvalidUrl);
        };

        if has_invalid_url_bytes(url) {
            return Err(HttpError::InvalidUrl);
        }

        let (authority, path) = match rest.find('/') {
            Some(idx) => (&rest[..idx], &rest[idx..]),
            None => (rest, "/"),
        };
        if authority.is_empty() || authority.contains('@') || authority.contains('?') {
            return Err(HttpError::InvalidUrl);
        }

        let default_port = if use_tls { 443 } else { 80 };
        let (host, port) = match authority.split_once(':') {
            Some((h, p)) => {
                if h.is_empty() || p.is_empty() || !p.bytes().all(|b| b.is_ascii_digit()) {
                    return Err(HttpError::InvalidUrl);
                }
                let port = p.parse::<u16>().map_err(|_| HttpError::InvalidUrl)?;
                if port == 0 {
                    return Err(HttpError::InvalidUrl);
                }
                (h, port)
            }
            None => (authority, default_port),
        };

        if host.is_empty() || has_invalid_url_bytes(host) {
            return Err(HttpError::InvalidUrl);
        }
        if path.is_empty() || !path.starts_with('/') || has_invalid_url_bytes(path) {
            return Err(HttpError::InvalidUrl);
        }

        Ok(Self {
            use_tls,
            host: String::from(host),
            port,
            path: String::from(path),
        })
    }

    /// Return the parsed IPv4 octets if `host` is a dotted-quad IPv4 literal.
    pub fn ipv4_literal(&self) -> Option<[u8; 4]> {
        parse_ipv4_literal(&self.host)
    }

    pub fn is_default_port(&self) -> bool {
        (self.use_tls && self.port == 443) || (!self.use_tls && self.port == 80)
    }
}

/// Parse a strict dotted-quad IPv4 literal (e.g. `"10.77.0.1"`).
pub fn parse_ipv4_literal(s: &str) -> Option<[u8; 4]> {
    let mut out = [0u8; 4];
    let mut count = 0usize;
    for part in s.split('.') {
        if count >= 4 || part.is_empty() || (part.len() > 1 && part.starts_with('0')) {
            return None;
        }
        out[count] = part.parse::<u8>().ok()?;
        count += 1;
    }
    if count == 4 { Some(out) } else { None }
}

/// Serialize an [`AcmeHttpRequest`] as an HTTP/1.1 wire request (`Connection: close`).
pub fn format_acme_http1(req: &AcmeHttpRequest, url: &ParsedUrl) -> Vec<u8> {
    let method = match req.method {
        HttpMethod::Get => "GET",
        HttpMethod::Head => "HEAD",
        HttpMethod::Post => "POST",
    };

    let mut hdr = String::with_capacity(256);
    let _ = write!(hdr, "{method} {} HTTP/1.1\r\n", url.path);
    if url.is_default_port() {
        let _ = write!(hdr, "Host: {}\r\n", url.host);
    } else {
        let _ = write!(hdr, "Host: {}:{}\r\n", url.host, url.port);
    }
    hdr.push_str("User-Agent: bao-httpd/1.0\r\n");
    if let Some(ct) = req.content_type {
        let _ = write!(hdr, "Content-Type: {ct}\r\n");
    }
    if let Some(accept) = req.accept {
        let _ = write!(hdr, "Accept: {accept}\r\n");
    }
    if req.method == HttpMethod::Post || !req.body.is_empty() {
        let _ = write!(hdr, "Content-Length: {}\r\n", req.body.len());
    }
    hdr.push_str("Connection: close\r\n\r\n");

    let mut wire = hdr.into_bytes();
    wire.extend_from_slice(&req.body);
    wire
}

/// Owned HTTP/1.1 response ready to borrow as [`AcmeHttpResponse`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnedHttpResponse {
    pub status: u16,
    pub replay_nonce: Option<String>,
    pub location: Option<String>,
    pub retry_after_secs: Option<u64>,
    pub date_header: Option<String>,
    pub body: Vec<u8>,
}

impl OwnedHttpResponse {
    pub fn as_acme_response(&self) -> AcmeHttpResponse<'_> {
        AcmeHttpResponse {
            status: self.status,
            replay_nonce: self.replay_nonce.as_deref(),
            location: self.location.as_deref(),
            retry_after_secs: self.retry_after_secs,
            date_header: self.date_header.as_deref(),
            body: &self.body,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BodyMode {
    None,
    ContentLength(usize),
    Chunked,
    UntilEof,
}

/// Streaming zero-panic HTTP/1.1 response parser for ACME replies.
pub struct HttpResponseParser {
    is_head: bool,
    headers_done: bool,
    interim_responses: u8,
    status: u16,
    replay_nonce: Option<String>,
    location: Option<String>,
    retry_after_secs: Option<u64>,
    date_header: Option<String>,
    body_mode: BodyMode,
    buf: Vec<u8>,
    body: Vec<u8>,
    chunk_rem: Option<usize>,
    awaiting_trailers: bool,
    done: bool,
}

impl HttpResponseParser {
    pub fn new(method: HttpMethod) -> Self {
        Self {
            is_head: method == HttpMethod::Head,
            headers_done: false,
            interim_responses: 0,
            status: 0,
            replay_nonce: None,
            location: None,
            retry_after_secs: None,
            date_header: None,
            body_mode: BodyMode::UntilEof,
            buf: Vec::new(),
            body: Vec::new(),
            chunk_rem: None,
            awaiting_trailers: false,
            done: false,
        }
    }

    pub fn is_complete(&self) -> bool {
        self.done
    }

    /// Feed newly received plaintext bytes; returns `Ok(true)` once complete.
    pub fn feed(&mut self, data: &[u8]) -> Result<bool, HttpError> {
        if self.done {
            return Ok(true);
        }
        if !data.is_empty() {
            let cap = if self.headers_done {
                MAX_HTTP_BODY_BYTES + MAX_HTTP_TRAILER_BYTES
            } else {
                MAX_HTTP_HEADER_BYTES + MAX_HTTP_BODY_BYTES + MAX_HTTP_TRAILER_BYTES
            };
            if self.buf.len().saturating_add(data.len()) > cap {
                return Err(if self.headers_done {
                    HttpError::BodyTooLarge
                } else {
                    HttpError::HeadersTooLarge
                });
            }
            self.buf.try_reserve(data.len()).map_err(|_| {
                if self.headers_done {
                    HttpError::BodyTooLarge
                } else {
                    HttpError::HeadersTooLarge
                }
            })?;
            self.buf.extend_from_slice(data);
        }

        while !self.headers_done {
            if let Some(end) = find_crlf_crlf(&self.buf) {
                if end + 4 > MAX_HTTP_HEADER_BYTES {
                    return Err(HttpError::HeadersTooLarge);
                }
                let is_interim = self.parse_headers(end)?;
                self.buf.drain(..end + 4);
                if is_interim {
                    self.interim_responses = self.interim_responses.saturating_add(1);
                    if self.interim_responses > MAX_HTTP_INTERIM_RESPONSES {
                        return Err(HttpError::MalformedResponse);
                    }
                    continue;
                }
                self.headers_done = true;
            } else if self.buf.len() > MAX_HTTP_HEADER_BYTES {
                return Err(HttpError::HeadersTooLarge);
            } else {
                return Ok(false);
            }
        }

        self.consume_body()?;
        Ok(self.done)
    }

    /// Signal peer EOF; finalizes `UntilEof` responses or fails if truncated.
    pub fn on_eof(&mut self) -> Result<bool, HttpError> {
        if self.done {
            return Ok(true);
        }
        if !self.headers_done {
            return Err(HttpError::UnexpectedEof);
        }
        match self.body_mode {
            BodyMode::UntilEof => {
                let len = self.buf.len();
                self.append_body(len)?;
                self.done = true;
                Ok(true)
            }
            BodyMode::None => {
                self.done = true;
                Ok(true)
            }
            BodyMode::ContentLength(_) | BodyMode::Chunked => Err(HttpError::UnexpectedEof),
        }
    }

    pub fn take_response(&mut self) -> Result<OwnedHttpResponse, HttpError> {
        if !self.done {
            return Err(HttpError::UnexpectedEof);
        }
        Ok(OwnedHttpResponse {
            status: self.status,
            replay_nonce: self.replay_nonce.take(),
            location: self.location.take(),
            retry_after_secs: self.retry_after_secs.take(),
            date_header: self.date_header.take(),
            body: core::mem::take(&mut self.body),
        })
    }

    /// Parse an HTTP/1.1 header block; returns `Ok(true)` if this is a skippable `1xx` interim
    /// response (`100` / `102..=199`), or `Ok(false)` for the final response (`MED-5`, `Audit #66 LOW-03`).
    fn parse_headers(&mut self, header_end: usize) -> Result<bool, HttpError> {
        let head = core::str::from_utf8(&self.buf[..header_end])
            .map_err(|_| HttpError::MalformedResponse)?;
        let mut lines = head.split("\r\n");
        let status_line = lines.next().ok_or(HttpError::MalformedResponse)?;
        // Audit #66 LOW-03: Reject bare `\r`/`\n` or CTLs inside the status line.
        if status_line
            .bytes()
            .any(|b| b == b'\r' || b == b'\n' || (b < 0x20 && b != b'\t') || b == 0x7f)
        {
            return Err(HttpError::MalformedResponse);
        }
        // Format: "HTTP/1.1 200 OK" or "HTTP/1.0 200" (RFC 9112 §4)
        let rest = status_line
            .strip_prefix("HTTP/1.1 ")
            .or_else(|| status_line.strip_prefix("HTTP/1.0 "))
            .ok_or(HttpError::MalformedResponse)?;
        if rest.len() < 3 || (rest.len() > 3 && rest.as_bytes()[3] != b' ') {
            return Err(HttpError::MalformedResponse);
        }
        let code_str = &rest[..3];
        if !code_str.bytes().all(|b| b.is_ascii_digit()) {
            return Err(HttpError::MalformedResponse);
        }
        let status = code_str
            .parse::<u16>()
            .map_err(|_| HttpError::MalformedResponse)?;
        if !(100..=599).contains(&status) {
            return Err(HttpError::MalformedResponse);
        }
        if status == 101 {
            // ACME never requests protocol upgrades; fail closed on 101 Switching Protocols.
            return Err(HttpError::MalformedResponse);
        }
        if (100..=199).contains(&status) {
            // Validate interim header syntax strictly without polluting final response fields.
            for line in lines {
                if line.is_empty() {
                    continue;
                }
                let _ = split_and_validate_header(line)?;
            }
            return Ok(true);
        }
        self.status = status;

        let mut content_len: Option<usize> = None;
        let mut saw_transfer_encoding = false;

        for line in lines {
            if line.is_empty() {
                continue;
            }
            let (name, val) = split_and_validate_header(line)?;
            if name.eq_ignore_ascii_case("replay-nonce") {
                self.replay_nonce = Some(try_string_from(val)?);
            } else if name.eq_ignore_ascii_case("location") {
                self.location = Some(try_string_from(val)?);
            } else if name.eq_ignore_ascii_case("retry-after") {
                if let Ok(secs) = val.parse::<u64>() {
                    self.retry_after_secs = Some(secs);
                }
            } else if name.eq_ignore_ascii_case("date") {
                self.date_header = Some(try_string_from(val)?);
            } else if name.eq_ignore_ascii_case("content-length") {
                if val.is_empty() || !val.bytes().all(|b| b.is_ascii_digit()) {
                    return Err(HttpError::MalformedResponse);
                }
                let n = val
                    .parse::<usize>()
                    .map_err(|_| HttpError::MalformedResponse)?;
                if n > MAX_HTTP_BODY_BYTES {
                    return Err(HttpError::BodyTooLarge);
                }
                if let Some(prev) = content_len {
                    if prev != n {
                        return Err(HttpError::MalformedResponse);
                    }
                }
                content_len = Some(n);
            } else if name.eq_ignore_ascii_case("transfer-encoding") {
                // Audit #66 LOW-03: Reject duplicate `Transfer-Encoding` or any value other than
                // exact ASCII case-insensitive `"chunked"` (RFC 9112 §6.3).
                if saw_transfer_encoding || !val.eq_ignore_ascii_case("chunked") {
                    return Err(HttpError::MalformedResponse);
                }
                saw_transfer_encoding = true;
            }
        }

        // RFC 9112 §6.3: reject combined `Content-Length` + `Transfer-Encoding` (`MED-5`).
        if saw_transfer_encoding && content_len.is_some() {
            return Err(HttpError::MalformedResponse);
        }

        self.body_mode = if self.is_head || matches!(status, 204 | 304) {
            BodyMode::None
        } else if saw_transfer_encoding {
            BodyMode::Chunked
        } else if let Some(n) = content_len {
            BodyMode::ContentLength(n)
        } else {
            BodyMode::UntilEof
        };

        Ok(false)
    }

    /// Move `take` bytes from the front of `self.buf` into `self.body` under `MAX_HTTP_BODY_BYTES`.
    fn append_body(&mut self, take: usize) -> Result<(), HttpError> {
        if take == 0 {
            return Ok(());
        }
        if self.body.len().saturating_add(take) > MAX_HTTP_BODY_BYTES {
            return Err(HttpError::BodyTooLarge);
        }
        self.body
            .try_reserve(take)
            .map_err(|_| HttpError::BodyTooLarge)?;
        self.body.extend_from_slice(&self.buf[..take]);
        if take >= self.buf.len() {
            self.buf.clear();
        } else {
            self.buf.drain(..take);
        }
        Ok(())
    }

    fn consume_body(&mut self) -> Result<(), HttpError> {
        match self.body_mode {
            BodyMode::None => {
                self.buf.clear();
                self.done = true;
            }
            BodyMode::ContentLength(want) => {
                let need = want.saturating_sub(self.body.len());
                let take = need.min(self.buf.len());
                self.append_body(take)?;
                if self.body.len() >= want {
                    self.done = true;
                }
            }
            BodyMode::UntilEof => {
                let len = self.buf.len();
                self.append_body(len)?;
            }
            BodyMode::Chunked => {
                loop {
                    if self.awaiting_trailers {
                        if self.buf.starts_with(b"\r\n") {
                            self.buf.drain(..2);
                            self.done = true;
                            break;
                        }
                        if let Some(t_end) = find_crlf_crlf(&self.buf) {
                            if t_end + 4 > MAX_HTTP_TRAILER_BYTES {
                                return Err(HttpError::HeadersTooLarge);
                            }
                            self.buf.drain(..t_end + 4);
                            self.done = true;
                            break;
                        }
                        if self.buf.len() > MAX_HTTP_TRAILER_BYTES {
                            return Err(HttpError::HeadersTooLarge);
                        }
                        break;
                    }
                    if let Some(rem) = self.chunk_rem {
                        if rem == 0 {
                            // Need trailing CRLF after chunk payload
                            if self.buf.len() < 2 {
                                break;
                            }
                            if &self.buf[..2] != b"\r\n" {
                                return Err(HttpError::MalformedResponse);
                            }
                            self.buf.drain(..2);
                            self.chunk_rem = None;
                            continue;
                        }
                        let take = rem.min(self.buf.len());
                        if take == 0 {
                            break;
                        }
                        self.append_body(take)?;
                        self.chunk_rem = Some(rem - take);
                    } else {
                        let Some(eol) = find_crlf(&self.buf) else {
                            if self.buf.len() > 128 {
                                return Err(HttpError::MalformedResponse);
                            }
                            break;
                        };
                        let line = core::str::from_utf8(&self.buf[..eol])
                            .map_err(|_| HttpError::MalformedResponse)?;
                        let hex_str = line.split(';').next().unwrap_or("").trim();
                        if hex_str.is_empty() || !hex_str.bytes().all(|b| b.is_ascii_hexdigit()) {
                            return Err(HttpError::MalformedResponse);
                        }
                        let chunk_len = usize::from_str_radix(hex_str, 16)
                            .map_err(|_| HttpError::MalformedResponse)?;
                        self.buf.drain(..eol + 2);
                        if chunk_len == 0 {
                            // Transition O(1) to trailer-wait state (capped at 2 KiB, `MED-5`).
                            self.awaiting_trailers = true;
                            continue;
                        } else {
                            if self.body.len().saturating_add(chunk_len) > MAX_HTTP_BODY_BYTES {
                                return Err(HttpError::BodyTooLarge);
                            }
                            self.chunk_rem = Some(chunk_len);
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// Validate a single HTTP/1.1 header line per RFC 9112 §5.1 / RFC 9110 §5.5 (`Audit #66 LOW-03`):
/// rejects bare `\r`/`\n`, missing `:`, empty header names, whitespace/CTL/non-ASCII in header
/// names, and CTL bytes (other than HTAB) in header values.
fn split_and_validate_header(line: &str) -> Result<(&str, &str), HttpError> {
    if line.bytes().any(|b| b == b'\r' || b == b'\n') {
        return Err(HttpError::MalformedResponse);
    }
    let Some((name, raw_val)) = line.split_once(':') else {
        return Err(HttpError::MalformedResponse);
    };
    if name.is_empty() || name.bytes().any(|b| b <= 0x20 || b >= 0x7f) {
        return Err(HttpError::MalformedResponse);
    }
    if raw_val
        .bytes()
        .any(|b| (b < 0x20 && b != b'\t') || b == 0x7f)
    {
        return Err(HttpError::MalformedResponse);
    }
    Ok((name, raw_val.trim()))
}

fn try_string_from(s: &str) -> Result<String, HttpError> {
    let mut out = String::new();
    out.try_reserve_exact(s.len())
        .map_err(|_| HttpError::HeadersTooLarge)?;
    out.push_str(s);
    Ok(out)
}

fn has_invalid_url_bytes(s: &str) -> bool {
    s.bytes()
        .any(|b| b <= b' ' || b >= 0x7f || b == b'#' || b == b'\\')
}

fn find_crlf(buf: &[u8]) -> Option<usize> {
    buf.windows(2).position(|w| w == b"\r\n")
}

fn find_crlf_crlf(buf: &[u8]) -> Option<usize> {
    buf.windows(4).position(|w| w == b"\r\n\r\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn low1_url_parser_rejects_fragment_backslash_non_ascii_and_query_authority() {
        for bad in [
            "https://ca.example.org/dir#frag",
            "https://ca.example.org/dir\\path",
            "https://ca.example.org/dir\u{0080}",
            "https://ca.example.org?foo=bar",
            "https://user@ca.example.org/dir",
            "https://:443/dir",
            "http://:80/dir",
            "https://a:80:443/dir",
            "https://a:0/dir",
            "https://a:/dir",
            "https://a:+443/dir",
        ] {
            assert_eq!(ParsedUrl::parse(bad), Err(HttpError::InvalidUrl), "url={bad}");
        }
        let ok = ParsedUrl::parse("https://ca.example.org/dir?k=v").unwrap();
        assert_eq!(ok.host, "ca.example.org");
        assert_eq!(ok.path, "/dir?k=v");
    }

    #[test]
    fn med5_interim_1xx_skip_and_cap() {
        let mut p = HttpResponseParser::new(HttpMethod::Post);
        assert!(!p.feed(b"HTTP/1.1 100 Continue\r\nReplay-Nonce: fake\r\n\r\n").unwrap());
        assert!(p.feed(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok").unwrap());
        let r = p.take_response().unwrap();
        assert_eq!(r.status, 200);
        assert_eq!(r.replay_nonce, None);
        assert_eq!(r.body, b"ok");

        // 5 interim 1xx responses exceed MAX_HTTP_INTERIM_RESPONSES (4) -> MalformedResponse.
        let mut p2 = HttpResponseParser::new(HttpMethod::Post);
        let five = b"HTTP/1.1 100 Continue\r\n\r\n".repeat(5);
        assert_eq!(p2.feed(&five), Err(HttpError::MalformedResponse));

        // 101 Switching Protocols rejected.
        let mut p3 = HttpResponseParser::new(HttpMethod::Get);
        assert_eq!(
            p3.feed(b"HTTP/1.1 101 Switching Protocols\r\n\r\n"),
            Err(HttpError::MalformedResponse)
        );
    }

    #[test]
    fn med5_framing_conflicts_te_tokens_and_chunked_trailers() {
        // Conflicting duplicate Content-Length -> MalformedResponse.
        let mut p = HttpResponseParser::new(HttpMethod::Get);
        assert_eq!(
            p.feed(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 4\r\n\r\nab"),
            Err(HttpError::MalformedResponse)
        );

        // Identical duplicate Content-Length -> OK.
        let mut p_dup = HttpResponseParser::new(HttpMethod::Get);
        assert!(
            p_dup
                .feed(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 2\r\n\r\nab")
                .unwrap()
        );
        assert_eq!(p_dup.take_response().unwrap().body, b"ab");

        // Combined Content-Length + Transfer-Encoding -> MalformedResponse.
        let mut p_both = HttpResponseParser::new(HttpMethod::Get);
        assert_eq!(
            p_both.feed(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nab\r\n0\r\n\r\n"),
            Err(HttpError::MalformedResponse)
        );

        // Transfer-Encoding whose final token is NOT chunked -> MalformedResponse.
        let mut p_te = HttpResponseParser::new(HttpMethod::Get);
        assert_eq!(
            p_te.feed(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked, gzip\r\n\r\n"),
            Err(HttpError::MalformedResponse)
        );

        // Streaming chunked trailers across splits (zero prepend realloc) + 2 KiB cap.
        let mut p_ch = HttpResponseParser::new(HttpMethod::Get);
        assert!(!p_ch.feed(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: CHUNKED\r\n\r\n3\r\nabc\r\n0\r\nX-Tr:").unwrap());
        assert!(!p_ch.feed(b" val\r\n").unwrap());
        assert!(p_ch.feed(b"\r\n").unwrap());
        assert_eq!(p_ch.take_response().unwrap().body, b"abc");

        let mut p_big_tr = HttpResponseParser::new(HttpMethod::Get);
        assert!(!p_big_tr.feed(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n").unwrap());
        let big_trailer = alloc::vec![b'a'; MAX_HTTP_TRAILER_BYTES + 1];
        assert_eq!(p_big_tr.feed(&big_trailer), Err(HttpError::HeadersTooLarge));
    }

    #[test]
    fn audit66_low03_strict_http1_status_header_and_single_chunked_validation() {
        // Valid status lines: HTTP/1.1 and HTTP/1.0, with and without reason phrase.
        for ok_wire in [
            b"HTTP/1.1 200\r\nContent-Length: 2\r\n\r\nok".as_slice(),
            b"HTTP/1.0 200 OK\r\nContent-Length: 2\r\n\r\nok".as_slice(),
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: ChUnKeD\r\n\r\n2\r\nok\r\n0\r\n\r\n".as_slice(),
        ] {
            let mut p = HttpResponseParser::new(HttpMethod::Get);
            assert!(p.feed(ok_wire).unwrap());
            assert_eq!(p.take_response().unwrap().body, b"ok");
        }

        // Strict status-line validation: reject non-1.0/1.1 versions, missing space, leading space,
        // non-3-digit code, bare CR/LF, or CTL in status line.
        for bad_status in [
            b"HTTP/1.9 200 OK\r\nContent-Length: 0\r\n\r\n".as_slice(),
            b"HTTP/1.10 200 OK\r\nContent-Length: 0\r\n\r\n".as_slice(),
            b" HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n".as_slice(),
            b"HTTP/1.1\t200 OK\r\nContent-Length: 0\r\n\r\n".as_slice(),
            b"HTTP/1.1 200OK\r\nContent-Length: 0\r\n\r\n".as_slice(),
            b"HTTP/1.1 20 OK\r\nContent-Length: 0\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\nContent-Length: 0\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\rContent-Length: 0\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 O\x00K\r\nContent-Length: 0\r\n\r\n".as_slice(),
        ] {
            let mut p = HttpResponseParser::new(HttpMethod::Get);
            assert_eq!(
                p.feed(bad_status),
                Err(HttpError::MalformedResponse),
                "must reject bad status line: {:?}",
                core::str::from_utf8(bad_status)
            );
        }

        // Strict header-name / CTL / bare-CR-LF validation (on both final and 1xx interim responses).
        for bad_hdr in [
            b"HTTP/1.1 200 OK\r\nNoColonLine\r\nContent-Length: 0\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\nContent-Length : 0\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\n Content-Length: 0\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\nX-Test\t: 1\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\n: val\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\nX-Bad\x7f: 1\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\nX-Ctl: a\x00b\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\nX-A: 1\nX-B: 2\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\nX-A: 1\rX-B: 2\r\n\r\n".as_slice(),
            b"HTTP/1.1 100 Continue\r\nBad Name : 1\r\n\r\n".as_slice(),
            b"HTTP/1.1 100 Continue\r\nX-A: 1\nX-B: 2\r\n\r\n".as_slice(),
        ] {
            let mut p = HttpResponseParser::new(HttpMethod::Get);
            assert_eq!(
                p.feed(bad_hdr),
                Err(HttpError::MalformedResponse),
                "must reject malformed header: {:?}",
                core::str::from_utf8(bad_hdr)
            );
        }

        // Strict single `Transfer-Encoding: chunked` only (reject duplicates and stacked codings).
        for bad_te in [
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked, identity\r\n\r\n0\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\n".as_slice(),
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: \r\n\r\n".as_slice(),
        ] {
            let mut p = HttpResponseParser::new(HttpMethod::Get);
            assert_eq!(
                p.feed(bad_te),
                Err(HttpError::MalformedResponse),
                "must reject duplicate/non-exact Transfer-Encoding: {:?}",
                core::str::from_utf8(bad_te)
            );
        }
    }
}
