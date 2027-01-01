//! Strict, zero-allocation, zero-panic HTTP/1.1 keep-alive request parser.
//!
//! Designed for untrusted public-internet traffic on a memory-constrained MCU:
//! - Hard 2 KiB cap on total header block (`431 Request Header Fields Too Large`)
//! - Hard 32-header cap (`431 Request Header Fields Too Large`)
//! - Hard 256-byte URI cap (`414 URI Too Long`)
//! - Read-only (`GET` / `HEAD` only): rejects `POST` and other methods with
//!   `405 Method Not Allowed` (`Allow: GET, HEAD`) and non-zero request bodies
//!   with `413 Payload Too Large`
//! - Rejects `Transfer-Encoding`, duplicate `Content-Length`, bare CR/LF,
//!   obs-fold, whitespace before `:`, NUL/CTL bytes, missing/duplicate `Host`,
//!   and path-traversal segments (`400 Bad Request`).

use bao_traits::http_util::trim_ows;
pub use bao_traits::http_util::etag_matches;
use bao_traits::{HttpMethod, HttpRequestView};

/// Maximum allowed size of request line + headers + `\r\n\r\n` (2 KiB).
pub const MAX_HEADER_BYTES: usize = 2048;
/// Maximum allowed number of HTTP header fields.
pub const MAX_HEADERS: usize = 32;
/// Maximum allowed request-target length in bytes.
pub const MAX_URI_BYTES: usize = 256;
/// Maximum allowed request body length in bytes (0 — strictly read-only server).
pub const MAX_BODY_BYTES: usize = 0;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HttpVersion {
    Http10,
    Http11,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseError {
    MalformedRequestLine,
    InvalidMethod,
    MethodNotAllowed,
    UnsupportedVersion,
    UriTooLong,
    HeaderTooLarge,
    TooManyHeaders,
    MalformedHeader,
    MissingHost,
    DuplicateHost,
    InvalidHost,
    InvalidContentLength,
    ConflictingContentLength,
    UnsupportedTransferEncoding,
    PayloadTooLarge,
    BareLineEnding,
    InvalidControlChar,
}

impl ParseError {
    #[inline]
    pub const fn status_code(self) -> u16 {
        match self {
            Self::HeaderTooLarge | Self::TooManyHeaders => 431,
            Self::PayloadTooLarge => 413,
            Self::UriTooLong => 414,
            Self::MethodNotAllowed => 405,
            Self::UnsupportedVersion => 505,
            Self::MalformedRequestLine
            | Self::InvalidMethod
            | Self::MalformedHeader
            | Self::MissingHost
            | Self::DuplicateHost
            | Self::InvalidHost
            | Self::InvalidContentLength
            | Self::ConflictingContentLength
            | Self::UnsupportedTransferEncoding
            | Self::BareLineEnding
            | Self::InvalidControlChar => 400,
        }
    }

    #[inline]
    pub const fn reason_phrase(self) -> &'static str {
        match self.status_code() {
            400 => "Bad Request",
            405 => "Method Not Allowed",
            413 => "Payload Too Large",
            414 => "URI Too Long",
            431 => "Request Header Fields Too Large",
            505 => "HTTP Version Not Supported",
            _ => "Bad Request",
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct ParsedRequest<'a> {
    /// Pin-compatible request view for `bao_traits::AppHandler`.
    pub view: HttpRequestView<'a>,
    /// Negotiated HTTP version (`HTTP/1.0` or `HTTP/1.1`).
    pub version: HttpVersion,
    /// Validated `Host` header value (always `Some` for HTTP/1.1).
    pub host: Option<&'a str>,
    /// Full request target including optional `?query`.
    pub raw_target: &'a str,
    /// Parsed `Content-Length` in bytes.
    pub content_length: usize,
    /// Total bytes consumed from the input buffer (headers + body).
    /// Next keep-alive / pipelined request starts at `&buf[consumed..]`.
    pub consumed: usize,
}

#[derive(Debug)]
pub enum ParseResult<'a> {
    Complete(ParsedRequest<'a>),
    Incomplete,
    Error(ParseError),
}

/// Parse a single HTTP/1.1 (or HTTP/1.0) request from the head of `buf`.
///
/// Safe for streaming/partial byte-by-byte reads and keep-alive pipelining:
/// returns `Incomplete` when more bytes are needed, `Complete(req)` with
/// `req.consumed` bytes to advance, or `Error(err)` on malformed/oversized input.
pub fn parse_http1_request(buf: &[u8]) -> ParseResult<'_> {
    if buf.is_empty() {
        return ParseResult::Incomplete;
    }

    // 1. Scan up to MAX_HEADER_BYTES for `\r\n\r\n`, rejecting bare CR/LF and NUL early.
    let scan_limit = buf.len().min(MAX_HEADER_BYTES);

    let mut first_crlf: Option<usize> = None;
    let mut header_end: Option<usize> = None;

    let mut i = 0;
    while i < scan_limit {
        let b = buf[i];
        if b == 0 {
            return ParseResult::Error(ParseError::InvalidControlChar);
        }
        if b == b'\n' {
            if i == 0 || buf[i - 1] != b'\r' {
                return ParseResult::Error(ParseError::BareLineEnding);
            }
            if first_crlf.is_none() {
                first_crlf = Some(i - 1);
            }
            if i >= 3
                && buf[i - 3] == b'\r'
                && buf[i - 2] == b'\n'
                && buf[i - 1] == b'\r'
            {
                header_end = Some(i + 1);
                break;
            }
        } else if b == b'\r' {
            if i + 1 < scan_limit {
                if buf[i + 1] != b'\n' {
                    return ParseResult::Error(ParseError::BareLineEnding);
                }
            } else if buf.len() > scan_limit {
                // Header continues past MAX_HEADER_BYTES.
                return ParseResult::Error(ParseError::HeaderTooLarge);
            }
        }
        i += 1;
    }

    // If the request line has arrived, validate it right away so bad/oversized
    // request lines fail fast even before `\r\n\r\n`.
    let req_line_end = match first_crlf {
        Some(pos) => pos,
        None => {
            if buf.len() >= MAX_HEADER_BYTES {
                return ParseResult::Error(ParseError::HeaderTooLarge);
            }
            return ParseResult::Incomplete;
        }
    };

    let (method, raw_target, path, version) = match parse_request_line(&buf[..req_line_end]) {
        Ok(parts) => parts,
        Err(e) => return ParseResult::Error(e),
    };

    let header_end = match header_end {
        Some(end) => end,
        None => {
            if buf.len() >= MAX_HEADER_BYTES {
                return ParseResult::Error(ParseError::HeaderTooLarge);
            }
            return ParseResult::Incomplete;
        }
    };

    // 2. Parse header lines strictly.
    let mut host: Option<&str> = None;
    let mut if_none_match: Option<&str> = None;
    let mut content_length: usize = 0;
    let mut saw_content_length = false;
    let mut saw_close = false;
    let mut saw_keep_alive = false;
    let mut br_ok = false;
    let mut br_zero = false;
    let mut gz_ok = false;
    let mut gz_zero = false;
    let mut header_count: usize = 0;

    let headers_end_excl_blank = header_end - 2; // points to the final `\r\n`
    let mut cursor = req_line_end + 2;

    while cursor < headers_end_excl_blank {
        // Reject obs-fold (folded continuation headers).
        let first = buf[cursor];
        if first == b'\r' {
            break;
        }
        if first == b' ' || first == b'\t' {
            return ParseResult::Error(ParseError::MalformedHeader);
        }

        header_count += 1;
        if header_count > MAX_HEADERS {
            return ParseResult::Error(ParseError::TooManyHeaders);
        }

        // Single-pass header name scan + RFC 9110 tchar validation up to `:`.
        let mut p = cursor;
        while p < headers_end_excl_blank {
            let b = buf[p];
            if b == b':' {
                break;
            }
            if !is_tchar(b) {
                return ParseResult::Error(ParseError::MalformedHeader);
            }
            p += 1;
        }
        if p == cursor || p >= headers_end_excl_blank || buf[p] != b':' {
            return ParseResult::Error(ParseError::MalformedHeader);
        }
        let name = &buf[cursor..p];

        // Single-pass header value scan + forbidden CTL check up to `\r` (Pass 1 guaranteed `\r\n`).
        let val_start = p + 1;
        let mut q = val_start;
        while q < headers_end_excl_blank {
            let b = buf[q];
            if b == b'\r' {
                break;
            }
            if (b < 0x20 && b != b'\t') || b == 0x7F {
                return ParseResult::Error(ParseError::InvalidControlChar);
            }
            q += 1;
        }
        let val = trim_ows(&buf[val_start..q]);
        cursor = q + 2;

        // Dispatch by exact header-name length (all 6 recognized headers have distinct lengths!).
        match name.len() {
            4 if eq_ascii_ci_lower(name, b"host") => {
                if host.is_some() {
                    return ParseResult::Error(ParseError::DuplicateHost);
                }
                match validate_host(val) {
                    Some(h) => host = Some(h),
                    None => return ParseResult::Error(ParseError::InvalidHost),
                }
            }
            10 if eq_ascii_ci_lower(name, b"connection") => {
                parse_connection_header(val, &mut saw_close, &mut saw_keep_alive);
            }
            13 if eq_ascii_ci_lower(name, b"if-none-match") => {
                if !val.is_empty() {
                    match core::str::from_utf8(val) {
                        Ok(s) => if_none_match = Some(s),
                        Err(_) => return ParseResult::Error(ParseError::MalformedHeader),
                    }
                }
            }
            14 if eq_ascii_ci_lower(name, b"content-length") => {
                if saw_content_length {
                    return ParseResult::Error(ParseError::ConflictingContentLength);
                }
                saw_content_length = true;
                match parse_content_length(val) {
                    Ok(n) => content_length = n,
                    Err(e) => return ParseResult::Error(e),
                }
            }
            15 if eq_ascii_ci_lower(name, b"accept-encoding") => {
                parse_accept_encoding(val, &mut br_ok, &mut br_zero, &mut gz_ok, &mut gz_zero);
            }
            17 if eq_ascii_ci_lower(name, b"transfer-encoding") => {
                // Reject Transfer-Encoding outright to eliminate CL.TE / TE.CL smuggling.
                return ParseResult::Error(ParseError::UnsupportedTransferEncoding);
            }
            _ => {}
        }
    }

    // 3. RFC 9112 §3.2: HTTP/1.1 requests MUST include a valid Host header.
    if version == HttpVersion::Http11 && host.is_none() {
        return ParseResult::Error(ParseError::MissingHost);
    }

    // 4. Wait for request body if Content-Length > 0.
    let total_len = match header_end.checked_add(content_length) {
        Some(n) => n,
        None => return ParseResult::Error(ParseError::PayloadTooLarge),
    };
    if buf.len() < total_len {
        return ParseResult::Incomplete;
    }

    let keep_alive = match version {
        HttpVersion::Http11 => !saw_close,
        HttpVersion::Http10 => saw_keep_alive && !saw_close,
    };

    let view = HttpRequestView {
        method,
        path,
        accept_brotli: br_ok && !br_zero,
        accept_gzip: gz_ok && !gz_zero,
        if_none_match,
        keep_alive,
        body: &buf[header_end..total_len],
    };

    ParseResult::Complete(ParsedRequest {
        view,
        version,
        host,
        raw_target,
        content_length,
        consumed: total_len,
    })
}

fn parse_request_line(
    line: &[u8],
) -> Result<(HttpMethod, &str, &str, HttpVersion), ParseError> {
    if line.is_empty() {
        return Err(ParseError::MalformedRequestLine);
    }

    // Must be exactly `METHOD SP TARGET SP VERSION` with single spaces.
    let sp1 = find_byte(line, b' ').ok_or(ParseError::MalformedRequestLine)?;
    let rest = &line[sp1 + 1..];
    let sp2 = find_byte(rest, b' ').ok_or(ParseError::MalformedRequestLine)?;

    let method_bytes = &line[..sp1];
    let target_bytes = &rest[..sp2];
    let version_bytes = &rest[sp2 + 1..];

    // Reject extra spaces or empty components.
    if method_bytes.is_empty()
        || target_bytes.is_empty()
        || version_bytes.is_empty()
        || find_byte(version_bytes, b' ').is_some()
    {
        return Err(ParseError::MalformedRequestLine);
    }

    // Fast path for `GET` (99.9% of requests); outline `HEAD` / invalid / disallowed methods.
    let method = if method_bytes == b"GET" {
        HttpMethod::Get
    } else {
        parse_non_get_method(method_bytes)?
    };

    // Validate target URI in one pass: ASCII VCHAR excl. `#`/`\`, locate `?`, and detect `.`/`%`.
    if target_bytes.len() > MAX_URI_BYTES {
        return Err(ParseError::UriTooLong);
    }
    if target_bytes[0] != b'/' {
        return Err(ParseError::MalformedRequestLine);
    }
    let mut q_pos: Option<usize> = None;
    let mut has_dot_or_pct = false;
    let mut ti = 0usize;
    while ti < target_bytes.len() {
        let b = target_bytes[ti];
        if !(0x21..=0x7E).contains(&b) || b == b'#' || b == b'\\' {
            return Err(ParseError::MalformedRequestLine);
        }
        if q_pos.is_none() {
            if b == b'?' {
                q_pos = Some(ti);
            } else if b == b'.' || b == b'%' {
                has_dot_or_pct = true;
            }
        }
        ti += 1;
    }

    let raw_target =
        core::str::from_utf8(target_bytes).map_err(|_| ParseError::MalformedRequestLine)?;
    let path = match q_pos {
        Some(q) => &raw_target[..q],
        None => raw_target,
    };

    if has_dot_or_pct && has_path_traversal(path.as_bytes()) {
        return Err(ParseError::MalformedRequestLine);
    }

    // Fast path for `HTTP/1.1`; outline `HTTP/1.0` & unsupported versions.
    let version = if version_bytes == b"HTTP/1.1" {
        HttpVersion::Http11
    } else {
        parse_other_version(version_bytes)?
    };

    Ok((method, raw_target, path, version))
}

#[cold]
#[inline(never)]
fn parse_non_get_method(method_bytes: &[u8]) -> Result<HttpMethod, ParseError> {
    if method_bytes == b"HEAD" {
        return Ok(HttpMethod::Head);
    }
    if method_bytes.len() > 16 || !is_valid_token(method_bytes) {
        return Err(ParseError::InvalidMethod);
    }
    Err(ParseError::MethodNotAllowed)
}

#[cold]
#[inline(never)]
fn parse_other_version(version_bytes: &[u8]) -> Result<HttpVersion, ParseError> {
    if version_bytes == b"HTTP/1.0" {
        return Ok(HttpVersion::Http10);
    }
    if version_bytes.len() == 8
        && &version_bytes[..5] == b"HTTP/"
        && version_bytes[5].is_ascii_digit()
        && version_bytes[6] == b'.'
        && version_bytes[7].is_ascii_digit()
    {
        return Err(ParseError::UnsupportedVersion);
    }
    Err(ParseError::MalformedRequestLine)
}

#[cold]
#[inline(never)]
fn has_path_traversal(path: &[u8]) -> bool {
    // Reject literal `..` path segments and percent-encoded `..` variants.
    let mut i = 0;
    while i < path.len() {
        while i < path.len() && path[i] == b'/' {
            i += 1;
        }
        let start = i;
        while i < path.len() && path[i] != b'/' {
            i += 1;
        }
        let seg = &path[start..i];
        if seg == b".."
            || eq_ascii_ci_lower(seg, b"%2e%2e")
            || eq_ascii_ci_lower(seg, b".%2e")
            || eq_ascii_ci_lower(seg, b"%2e.")
        {
            return true;
        }
    }
    false
}

fn validate_host(val: &[u8]) -> Option<&str> {
    if val.is_empty() || val.len() > 253 {
        return None;
    }
    if val[0] == b'[' {
        return validate_host_ipv6(val);
    }

    // Single-pass hostname + optional `:port` validation (all ASCII -> valid UTF-8).
    let mut i = 0usize;
    while i < val.len() {
        let b = val[i];
        if b == b':' {
            if i == 0 {
                return None;
            }
            return validate_host_port(&val[i + 1..]).then(|| core::str::from_utf8(val).ok())?;
        }
        if !(b.is_ascii_alphanumeric() || b == b'.' || b == b'-') {
            return None;
        }
        i += 1;
    }

    core::str::from_utf8(val).ok()
}

#[cold]
#[inline(never)]
fn validate_host_ipv6(val: &[u8]) -> Option<&str> {
    let close = find_byte(val, b']')?;
    let inner = &val[1..close];
    if inner.is_empty() {
        return None;
    }
    for &b in inner {
        if !(b.is_ascii_hexdigit() || b == b':' || b == b'.') {
            return None;
        }
    }
    let after = &val[close + 1..];
    if after.is_empty() {
        core::str::from_utf8(val).ok()
    } else if after[0] == b':' && validate_host_port(&after[1..]) {
        core::str::from_utf8(val).ok()
    } else {
        None
    }
}

#[cold]
#[inline(never)]
fn validate_host_port(port: &[u8]) -> bool {
    if port.is_empty() || port.len() > 5 {
        return false;
    }
    let mut p: u32 = 0;
    for &b in port {
        if !b.is_ascii_digit() {
            return false;
        }
        p = p * 10 + u32::from(b - b'0');
    }
    p > 0 && p <= 65_535
}

#[inline(never)]
fn parse_connection_header(val: &[u8], saw_close: &mut bool, saw_keep_alive: &mut bool) {
    let mut start = 0;
    while start <= val.len() {
        let mut end = start;
        while end < val.len() && val[end] != b',' {
            end += 1;
        }
        let tok = trim_ows(&val[start..end]);
        if eq_ascii_ci_lower(tok, b"close") {
            *saw_close = true;
        } else if eq_ascii_ci_lower(tok, b"keep-alive") {
            *saw_keep_alive = true;
        }
        if end == val.len() {
            break;
        }
        start = end + 1;
    }
}

#[inline(never)]
fn parse_accept_encoding(
    val: &[u8],
    br_ok: &mut bool,
    br_zero: &mut bool,
    gz_ok: &mut bool,
    gz_zero: &mut bool,
) {
    let mut start = 0;
    while start <= val.len() {
        let mut end = start;
        while end < val.len() && val[end] != b',' {
            end += 1;
        }
        let item = trim_ows(&val[start..end]);
        if !item.is_empty() {
            let (coding, q_nonzero) = match find_byte(item, b';') {
                Some(semi) => (trim_ows(&item[..semi]), parse_q_nonzero(&item[semi + 1..])),
                None => (item, true),
            };
            if eq_ascii_ci_lower(coding, b"br") {
                if q_nonzero {
                    *br_ok = true;
                } else {
                    *br_zero = true;
                }
            } else if eq_ascii_ci_lower(coding, b"gzip") || eq_ascii_ci_lower(coding, b"x-gzip") {
                if q_nonzero {
                    *gz_ok = true;
                } else {
                    *gz_zero = true;
                }
            }
        }
        if end == val.len() {
            break;
        }
        start = end + 1;
    }
}

/// Returns `false` if a `q=0` / `q=0.0` / `q=0.000` weight parameter is present.
#[cold]
#[inline(never)]
fn parse_q_nonzero(params: &[u8]) -> bool {
    let mut start = 0;
    while start <= params.len() {
        let mut end = start;
        while end < params.len() && params[end] != b';' {
            end += 1;
        }
        let part = trim_ows(&params[start..end]);
        if let Some(eq) = find_byte(part, b'=') {
            let k = trim_ows(&part[..eq]);
            let v = trim_ows(&part[eq + 1..]);
            if eq_ascii_ci_lower(k, b"q") {
                return qvalue_is_nonzero(v);
            }
        }
        if end == params.len() {
            break;
        }
        start = end + 1;
    }
    true
}

fn qvalue_is_nonzero(v: &[u8]) -> bool {
    if v.is_empty() {
        return false;
    }
    let mut has_nonzero_digit = false;
    let mut seen_dot = false;
    for &b in v {
        if b == b'.' {
            if seen_dot {
                return false;
            }
            seen_dot = true;
        } else if b.is_ascii_digit() {
            if b != b'0' {
                has_nonzero_digit = true;
            }
        } else {
            return false;
        }
    }
    has_nonzero_digit
}

#[cold]
#[inline(never)]
fn parse_content_length(val: &[u8]) -> Result<usize, ParseError> {
    if val.is_empty() {
        return Err(ParseError::InvalidContentLength);
    }
    let mut acc: usize = 0;
    for &b in val {
        if !b.is_ascii_digit() {
            return Err(ParseError::InvalidContentLength);
        }
        let digit = (b - b'0') as usize;
        acc = match acc.checked_mul(10).and_then(|v| v.checked_add(digit)) {
            Some(v) => v,
            None => return Err(ParseError::PayloadTooLarge),
        };
        if acc > MAX_BODY_BYTES {
            return Err(ParseError::PayloadTooLarge);
        }
    }
    Ok(acc)
}

#[inline]
fn find_byte(haystack: &[u8], needle: u8) -> Option<usize> {
    let mut i = 0;
    while i < haystack.len() {
        if haystack[i] == needle {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Case-insensitive ASCII comparison against an already-lowercase ASCII literal `lower_b`.
#[inline]
fn eq_ascii_ci_lower(a: &[u8], lower_b: &[u8]) -> bool {
    if a.len() != lower_b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i].to_ascii_lowercase() != lower_b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Precomputed RFC 9110 §5.6.2 `tchar` 128-bit ASCII bitmask (2 instructions vs 15 branches).
const TCHAR_MASK: u128 = {
    let mut mask = 0u128;
    let mut b = 0u8;
    while b < 128 {
        let is_t = (b >= b'0' && b <= b'9')
            || (b >= b'A' && b <= b'Z')
            || (b >= b'a' && b <= b'z')
            || matches!(
                b,
                b'!' | b'#'
                    | b'$'
                    | b'%'
                    | b'&'
                    | b'\''
                    | b'*'
                    | b'+'
                    | b'-'
                    | b'.'
                    | b'^'
                    | b'_'
                    | b'`'
                    | b'|'
                    | b'~'
            );
        if is_t {
            mask |= 1u128 << b;
        }
        b += 1;
    }
    mask
};

#[inline(always)]
fn is_tchar(b: u8) -> bool {
    b < 128 && ((TCHAR_MASK >> b) & 1) != 0
}

#[inline]
fn is_valid_token(s: &[u8]) -> bool {
    if s.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < s.len() {
        if !is_tchar(s[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tchar_mask_matches_rfc9110_reference_for_all_bytes() {
        for b in 0u8..=255 {
            let expected = b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'!' | b'#'
                        | b'$'
                        | b'%'
                        | b'&'
                        | b'\''
                        | b'*'
                        | b'+'
                        | b'-'
                        | b'.'
                        | b'^'
                        | b'_'
                        | b'`'
                        | b'|'
                        | b'~'
                );
            assert_eq!(is_tchar(b), expected, "mismatch at byte {b:#04x}");
        }
    }
}
