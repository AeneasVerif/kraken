//! Zero-alloc HTTP/1.1 framing and routing for `/`, `/status`, `/status.json`, and `/status.txt`.

use bao_traits::http_util::{
    CONN_CLOSE_TAIL, CONN_KEEP_ALIVE_TAIL, HTTPS_SECURITY_HEADERS, write_https_405_into,
};
pub use bao_traits::http_util::{
    HTTPS_FALLBACK_500 as FALLBACK_500, HTTPS_FALLBACK_500_HEAD as FALLBACK_500_HEAD,
};
use bao_traits::{HttpMethod, HttpRequestView, ResponseBody, ServerMetrics};

use crate::buf::{BufFull, ScratchBuf};
use crate::html::{render_home_html, render_status_html_with_conn};
use crate::json::render_status_json;
use crate::text::render_status_text_with_conn;
use crate::{ConnInfo, HwStatusInput};

const CT_JSON: &str = "application/json";
const CT_TEXT: &str = "text/plain; charset=utf-8";
const CT_HTML: &str = "text/html; charset=utf-8";

const HTTP_200_CT_PREFIX: &str = "HTTP/1.1 200 OK\r\nContent-Type: ";
const HTTP_CL_PREFIX: &str = "\r\nContent-Length: ";
const CACHE_NO_STORE_HEADER: &str = "\r\nCache-Control: no-store\r\n";

const CSP_NONE: &str = "";
const CSP_STATUS_HTML: &str =
    "Content-Security-Policy: default-src 'none'; base-uri 'none'; frame-ancestors 'none'\r\n";
const CSP_HOME_HTML: &str =
    "Content-Security-Policy: default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'; frame-ancestors 'none'\r\n";

#[derive(Clone, Copy)]
pub(crate) enum StatusRoute {
    Home,
    Json,
    Text,
    Html,
}

impl StatusRoute {
    const fn headers(self) -> (&'static str, &'static str) {
        match self {
            Self::Home => (CT_HTML, CSP_HOME_HTML),
            Self::Html => (CT_HTML, CSP_STATUS_HTML),
            Self::Json => (CT_JSON, CSP_NONE),
            Self::Text => (CT_TEXT, CSP_NONE),
        }
    }

    pub(crate) const fn hdr_len(self, body_len: usize, keep_alive: bool) -> usize {
        let (content_type, csp) = self.headers();
        let conn = if keep_alive {
            CONN_KEEP_ALIVE_TAIL
        } else {
            CONN_CLOSE_TAIL
        };
        HTTP_200_CT_PREFIX.len()
            + content_type.len()
            + HTTP_CL_PREFIX.len()
            + decimal_digits(body_len)
            + CACHE_NO_STORE_HEADER.len()
            + HTTPS_SECURITY_HEADERS.len()
            + csp.len()
            + conn.len()
    }

    /// Reserved header prefix length for zero-`memmove` 1 Hz keep-alive caching (4-digit body len).
    pub(crate) const fn ka_hdr_reserve(self) -> usize {
        self.hdr_len(9_999, true)
    }
}

macro_rules! def_render_http {
    ($name:ident => $route:ident, $render:path) => {
        pub fn $name(
            metrics: &ServerMetrics, hw: &HwStatusInput, keep_alive: bool, head_only: bool, scratch: &mut [u8],
        ) -> Result<usize, BufFull> {
            let body_len = $render(metrics, hw, scratch)?;
            frame_in_place(StatusRoute::$route, keep_alive, head_only, scratch, body_len)
        }
    };
    ($name:ident, $name_conn:ident => $route:ident, $render:path) => {
        #[inline]
        pub fn $name(
            metrics: &ServerMetrics, hw: &HwStatusInput, keep_alive: bool, head_only: bool, scratch: &mut [u8],
        ) -> Result<usize, BufFull> {
            $name_conn(metrics, hw, None, keep_alive, head_only, scratch)
        }
        pub fn $name_conn(
            metrics: &ServerMetrics, hw: &HwStatusInput, conn: Option<&ConnInfo<'_>>,
            keep_alive: bool, head_only: bool, scratch: &mut [u8],
        ) -> Result<usize, BufFull> {
            let body_len = $render(metrics, hw, conn, scratch)?;
            frame_in_place(StatusRoute::$route, keep_alive, head_only, scratch, body_len)
        }
    };
}

// Complete HTTP/1.1 `200 OK` response renderers for `/`, `/status.json`, `/status.txt`, and `/status`.
def_render_http!(render_home_html_http => Home, render_home_html);
def_render_http!(render_status_json_http => Json, render_status_json);
def_render_http!(render_status_text_http, render_status_text_http_with_conn => Text, render_status_text_with_conn);
def_render_http!(render_status_html_http, render_status_html_http_with_conn => Html, render_status_html_with_conn);

#[inline]
const fn decimal_digits(mut n: usize) -> usize {
    let mut digits = 1;
    while n >= 10 {
        n /= 10;
        digits += 1;
    }
    digits
}

#[inline(never)]
pub(crate) fn write_200_headers_into(
    w: &mut ScratchBuf<'_>,
    route: StatusRoute,
    body_len: usize,
    keep_alive: bool,
) {
    let (content_type, csp) = route.headers();
    w.push_str(HTTP_200_CT_PREFIX);
    w.push_str(content_type);
    w.push_str(HTTP_CL_PREFIX);
    w.push_usize(body_len);
    w.push_str(CACHE_NO_STORE_HEADER);
    w.push_str(HTTPS_SECURITY_HEADERS);
    w.push_str(csp);
    w.push_conn_tail(keep_alive);
}

/// Non-generic in-place HTTP/1.1 200 OK framer (zero monomorphization overhead).
#[inline(never)]
pub(crate) fn frame_in_place(
    route: StatusRoute,
    keep_alive: bool,
    head_only: bool,
    scratch: &mut [u8],
    body_len: usize,
) -> Result<usize, BufFull> {
    let hdr_len = route.hdr_len(body_len, keep_alive);
    let total = if head_only {
        if hdr_len > scratch.len() {
            return Err(BufFull);
        }
        hdr_len
    } else {
        let total = hdr_len.checked_add(body_len).ok_or(BufFull)?;
        if total > scratch.len() {
            return Err(BufFull);
        }
        scratch.copy_within(0..body_len, hdr_len);
        total
    };

    let hdr_buf = scratch.get_mut(..hdr_len).ok_or(BufFull)?;
    let mut w = ScratchBuf::new(hdr_buf);
    write_200_headers_into(&mut w, route, body_len, keep_alive);
    w.finish()?;
    Ok(total)
}

/// Frame an existing body slice with HTTP/1.1 200 OK headers into `scratch`.
#[inline(never)]
pub(crate) fn frame_slice(
    route: StatusRoute,
    body: &[u8],
    keep_alive: bool,
    head_only: bool,
    scratch: &mut [u8],
) -> Result<usize, BufFull> {
    let mut w = ScratchBuf::new(scratch);
    write_200_headers_into(&mut w, route, body.len(), keep_alive);
    if !head_only {
        w.push_bytes(body);
    }
    w.finish()
}

#[inline]
pub(crate) fn fallback_500(head_only: bool) -> ResponseBody<'static> {
    ResponseBody::Prebaked(if head_only {
        FALLBACK_500_HEAD
    } else {
        FALLBACK_500
    })
}

#[inline]
pub(crate) fn dynamic_or_500(res: Result<usize, BufFull>, head_only: bool) -> ResponseBody<'static> {
    match res {
        Ok(n) => ResponseBody::Dynamic(n),
        Err(_) => fallback_500(head_only),
    }
}

/// Match a status route and validate `GET`/`HEAD` (returning `Err(405)` for other methods).
pub(crate) fn match_status_request(
    req: &HttpRequestView<'_>,
    scratch: &mut [u8],
) -> Option<Result<(StatusRoute, bool), ResponseBody<'static>>> {
    let path = req.path.split_once('?').map_or(req.path, |(p, _)| p);
    let route = match path {
        "/" => StatusRoute::Home,
        "/status.json" => StatusRoute::Json,
        "/status.txt" => StatusRoute::Text,
        "/status" => StatusRoute::Html,
        _ => return None,
    };
    if req.method != HttpMethod::Get && req.method != HttpMethod::Head {
        return Some(Err(write_405(req.keep_alive, scratch)));
    }
    Some(Ok((route, req.method == HttpMethod::Head)))
}

/// Dispatch `/`, `/status`, `/status.json`, and `/status.txt` requests directly (without caching).
#[inline]
pub fn handle_status_request(
    req: &HttpRequestView<'_>,
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    scratch: &mut [u8],
) -> Option<ResponseBody<'static>> {
    handle_status_request_with_conn(req, metrics, hw, None, scratch)
}

/// Dispatch `/`, `/status`, `/status.json`, and `/status.txt` requests with optional per-request `ConnInfo`.
pub fn handle_status_request_with_conn(
    req: &HttpRequestView<'_>,
    metrics: &ServerMetrics,
    hw: &HwStatusInput,
    conn: Option<&ConnInfo<'_>>,
    scratch: &mut [u8],
) -> Option<ResponseBody<'static>> {
    let (route, head_only) = match match_status_request(req, scratch)? {
        Ok(r) => r,
        Err(resp) => return Some(resp),
    };
    let res = match route {
        StatusRoute::Home => render_home_html(metrics, hw, scratch),
        StatusRoute::Json => render_status_json(metrics, hw, scratch),
        StatusRoute::Text => render_status_text_with_conn(metrics, hw, conn, scratch),
        StatusRoute::Html => render_status_html_with_conn(metrics, hw, conn, scratch),
    }
    .and_then(|body_len| frame_in_place(route, req.keep_alive, head_only, scratch, body_len));
    Some(dynamic_or_500(res, head_only))
}

#[inline]
pub(crate) fn write_405(keep_alive: bool, scratch: &mut [u8]) -> ResponseBody<'static> {
    dynamic_or_500(write_https_405_into(scratch, keep_alive), false)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn write_405_includes_common_security_headers_without_double_crlf() {
        let mut scratch = [0u8; 512];
        let ResponseBody::Dynamic(n) = write_405(true, &mut scratch) else {
            panic!("expected Dynamic 405 response");
        };
        let resp = core::str::from_utf8(&scratch[..n]).expect("utf8");
        let (hdrs, body) = resp.split_once("\r\n\r\n").expect("header/body split");
        assert!(hdrs.starts_with("HTTP/1.1 405 Method Not Allowed\r\n"));
        assert!(hdrs.contains("Allow: GET, HEAD\r\n"));
        assert!(hdrs.contains("Content-Length: 19\r\n"));
        assert!(hdrs.contains("Cache-Control: no-store\r\n"));
        assert!(hdrs.contains("X-Content-Type-Options: nosniff\r\n"));
        assert!(hdrs.contains("X-Frame-Options: DENY\r\n"));
        assert!(hdrs.contains("Referrer-Policy: no-referrer\r\n"));
        assert!(hdrs.contains("Strict-Transport-Security: max-age=31536000\r\n"));
        assert!(hdrs.ends_with("Connection: keep-alive"));
        assert_eq!(body, "Method Not Allowed\n");
    }

    #[test]
    fn fallback_500_has_security_headers() {
        let resp = core::str::from_utf8(FALLBACK_500).expect("utf8");
        let (hdrs, body) = resp.split_once("\r\n\r\n").expect("header/body split");
        assert!(hdrs.starts_with("HTTP/1.1 500 Internal Server Error\r\n"));
        assert!(hdrs.contains("Content-Type: text/plain; charset=utf-8\r\n"));
        assert!(hdrs.contains("Content-Length: 22\r\n"));
        assert!(hdrs.contains("Cache-Control: no-store\r\n"));
        assert!(hdrs.contains("X-Content-Type-Options: nosniff\r\n"));
        assert!(hdrs.contains("X-Frame-Options: DENY\r\n"));
        assert!(hdrs.contains("Referrer-Policy: no-referrer\r\n"));
        assert!(hdrs.contains("Strict-Transport-Security: max-age=31536000\r\n"));
        assert!(hdrs.ends_with("Connection: close"));
        assert_eq!(body, "Internal Server Error\n");
        assert_eq!(body.len(), 22);

        let head_resp = core::str::from_utf8(FALLBACK_500_HEAD).expect("utf8");
        let (head_hdrs, head_body) = head_resp.split_once("\r\n\r\n").expect("head split");
        assert_eq!(head_hdrs, hdrs);
        assert!(head_body.is_empty());

        // Verify HEAD fallback routes to FALLBACK_500_HEAD when scratch is too small.
        let req = HttpRequestView {
            method: HttpMethod::Head,
            path: "/status.json",
            accept_brotli: false,
            accept_gzip: false,
            if_none_match: None,
            keep_alive: true,
            body: &[],
        };
        let mut tiny = [0u8; 8];
        let r = handle_status_request(&req, &ServerMetrics::default(), &HwStatusInput::const_default(), &mut tiny)
            .expect("status route");
        assert!(matches!(r, ResponseBody::Prebaked(b) if b == FALLBACK_500_HEAD));
    }
}
