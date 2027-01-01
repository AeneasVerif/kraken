#![no_std]
#![forbid(unsafe_code)]
//! Zero-allocation `no_std` HTTP/1.1 engine, build-time Brotli-11/Gzip-9 XIP RRAM
//! asset packer, and dynamic telemetry core for `bao-httpd` on Baochip-1x.
//!
//! Hot-path request parsing, routing, static asset serving (`ResponseBody::Prebaked`),
//! and read-only dynamic responses (`/stats`, `/badge.svg`, `304`, errors)
//! perform **zero heap allocations** and **never panic** on untrusted network input.

pub mod app;
pub mod assets;
pub mod parser;

pub use app::{
    AppConfig, BaoHttpApp, FALLBACK_500_HEAD, HTTPS_FALLBACK_500, HTTPS_FALLBACK_500_HEAD,
    write_error_response, write_parse_error,
};
pub use assets::{Encoding, StaticAsset, XIP_ASSETS, lookup_static_asset};
pub use parser::{
    HttpVersion, MAX_BODY_BYTES, MAX_HEADER_BYTES, MAX_HEADERS, MAX_URI_BYTES, ParseError,
    ParseResult, ParsedRequest, etag_matches, parse_http1_request,
};
