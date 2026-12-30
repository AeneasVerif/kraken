//! Build-time pre-compressed XIP RRAM static assets.
//!
//! Each asset stores complete pre-baked HTTP/1.1 `200 OK` responses (`&'static [u8]`)
//! for Brotli (quality 11), Gzip (level 9), and identity encodings so hot-path
//! `GET` and `HEAD` requests stream straight from Baochip-1x XIP RRAM with zero
//! RAM copy and zero heap allocations.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Encoding {
    Brotli,
    Gzip,
    Identity,
}

impl Encoding {
    /// Choose best encoding with strict preference `br` > `gzip` > identity.
    #[inline]
    pub const fn select(accept_brotli: bool, accept_gzip: bool) -> Self {
        if accept_brotli {
            Self::Brotli
        } else if accept_gzip {
            Self::Gzip
        } else {
            Self::Identity
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct StaticAsset {
    pub path: &'static str,
    pub content_type: &'static str,
    pub etag_br: &'static str,
    pub etag_gzip: &'static str,
    pub etag_raw: &'static str,
    pub raw_len: usize,
    pub gzip_len: usize,
    pub brotli_len: usize,
    pub header_len_br: usize,
    pub header_len_gzip: usize,
    pub header_len_raw: usize,
    pub resp_br: &'static [u8],
    pub resp_gzip: &'static [u8],
    pub resp_raw: &'static [u8],
}

impl StaticAsset {
    /// Complete pre-baked HTTP/1.1 response (status + headers + body) for `GET`.
    #[inline]
    pub const fn response_get(&self, enc: Encoding) -> &'static [u8] {
        match enc {
            Encoding::Brotli => self.resp_br,
            Encoding::Gzip => self.resp_gzip,
            Encoding::Identity => self.resp_raw,
        }
    }

    /// Pre-baked HTTP/1.1 header slice (status + headers + `\r\n`) for `HEAD`.
    #[inline]
    pub fn response_head(&self, enc: Encoding) -> &'static [u8] {
        match enc {
            Encoding::Brotli => &self.resp_br[..self.header_len_br],
            Encoding::Gzip => &self.resp_gzip[..self.header_len_gzip],
            Encoding::Identity => &self.resp_raw[..self.header_len_raw],
        }
    }

    /// Representation-specific strong `ETag` (including surrounding quotes).
    #[inline]
    pub const fn etag(&self, enc: Encoding) -> &'static str {
        match enc {
            Encoding::Brotli => self.etag_br,
            Encoding::Gzip => self.etag_gzip,
            Encoding::Identity => self.etag_raw,
        }
    }

    /// Body slice (excluding HTTP headers) for inspection/testing.
    #[inline]
    pub fn body(&self, enc: Encoding) -> &'static [u8] {
        match enc {
            Encoding::Brotli => &self.resp_br[self.header_len_br..],
            Encoding::Gzip => &self.resp_gzip[self.header_len_gzip..],
            Encoding::Identity => &self.resp_raw[self.header_len_raw..],
        }
    }
}

include!(concat!(env!("OUT_DIR"), "/xip_assets.rs"));

/// Look up a pre-baked static asset by request path (aliasing `/index.html` -> `/`).
#[inline]
pub fn lookup_static_asset(path: &str) -> Option<&'static StaticAsset> {
    let lookup = if path == "/index.html" { "/" } else { path };
    let mut i = 0;
    while i < XIP_ASSETS.len() {
        if XIP_ASSETS[i].path.as_bytes() == lookup.as_bytes() {
            return Some(&XIP_ASSETS[i]);
        }
        i += 1;
    }
    None
}
