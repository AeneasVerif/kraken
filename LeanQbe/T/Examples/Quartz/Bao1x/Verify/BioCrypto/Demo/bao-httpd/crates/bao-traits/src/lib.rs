#![no_std]
#![forbid(unsafe_code)]
//! Pinned hardware/protocol boundary traits for `bao-httpd` on Baochip-1x.
//!
//! Designed so TCP/IP (`smoltcp`), TLS 1.3 (`tls-rustls` / `tls-slim`),
//! ACME v2 (`acme-min`), HTTP/1.1 (`http-core`), Linux virtual Baochip
//! (`bao-sim-host`), and Baochip-1x silicon HALs compile independently with
//! zero circular dependencies.

pub mod http_util;
pub mod sha256;

/// Monotonic millisecond clock plus optional SNTP-synced Unix epoch time.
pub trait Clock {
    /// Monotonic milliseconds since boot (must never go backwards).
    fn now_ms(&self) -> u64;

    /// Current Unix timestamp in seconds, if synced via SNTP / RTC.
    fn unix_time_secs(&self) -> Option<u64>;

    /// Update wall-clock Unix timestamp (e.g., from SNTP or HTTP Date fallback).
    fn set_unix_time_secs(&mut self, secs: u64);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NetError {
    TxFull,
    FrameTooLarge,
    LinkDown,
    HardwareFault,
}

/// Raw L2 Ethernet frame device (adapts to `smoltcp`, Linux `tap0`,
/// USB-HS `CDC-ACM` framed bridge, `CDC-ECM/NCM`, or W5500 `MACRAW`).
pub trait NetDevice {
    fn mtu(&self) -> usize {
        1500
    }
    fn mac_addr(&self) -> [u8; 6];
    /// Pop one received L2 Ethernet frame into `buf`; returns frame length or `None`.
    fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize>;
    /// Enqueue one L2 Ethernet frame for transmission.
    fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError>;
    /// Returns `true` when the underlying TX queue has room for at least one full-MTU frame.
    /// Allows `smoltcp` to apply backpressure (`transmit() -> None`) instead of dropping packets!
    #[inline]
    fn tx_ready(&self) -> bool {
        true
    }
    /// Optional zero-copy direct-to-DMA TCP frame transmission path.
    ///
    /// Returns `Ok(true)` if the frame was serialized and enqueued directly into DMA memory,
    /// `Ok(false)` if unsupported (caller falls back to [`Self::send_frame`]), or
    /// `Err(NetError)` on backpressure/link/length fault.
    #[inline]
    fn send_tcp_frame_direct(
        &mut self,
        _frame_len: usize,
        _hdr_words: &[u32],
        _tcp_partial_sum: u32,
        _p1: &[u8],
        _p2: &[u8],
    ) -> Result<bool, NetError> {
        Ok(false)
    }
    /// Optional non-blocking hardware I/O progress hook (e.g. drain USB-NCM Event Ring &
    /// flush staged TX NTBs) invoked while waiting on asynchronous crypto offload.
    #[inline]
    fn poll_hw_io(&mut self) {}
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct JobId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CryptoError {
    QueueFull,
    InvalidInput,
    AuthFailed,
    UnknownJob,
    HardwareFault,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CryptoPoll<T> {
    Pending,
    Ready(Result<T, CryptoError>),
}

/// Non-blocking X25519 offload (backed by 4-core BIO Batch-4 = 383 ops/s).
pub trait AsyncX25519 {
    /// Obtain a fresh ephemeral `(sk, pk)` pair (from idle pool or fast basepoint mul).
    fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError>;

    /// Submit a variable-base `X25519(sk, peer_pk)` job without blocking.
    fn submit_x25519(&mut self, sk: &[u8; 32], peer_pk: &[u8; 32]) -> Result<JobId, CryptoError>;

    /// Poll a previously submitted X25519 job. Consumes the job once `Ready`.
    fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]>;

    /// Cancel an abandoned handshake's job (frees queue slot).
    fn cancel_x25519(&mut self, id: JobId);

    fn queue_depth(&self) -> usize;
    fn queue_capacity(&self) -> usize;

    /// Returns `true` when the backend can admit a new TLS handshake immediately
    /// without blocking or shedding (e.g. queue has room and any ephemeral key pool
    /// is non-empty, `OPT-1.3b`).
    fn ready_for_handshake(&self) -> bool {
        self.queue_depth() < self.queue_capacity()
    }
}

/// Non-blocking ECDSA P-256 signing (backed by SCE PKE, BIO P-256, or Xous key-vault).
/// Private key never needs to leave the signer implementation.
pub trait AsyncP256Sign {
    /// Uncompressed SEC1 public key (`0x04 || X || Y`).
    fn public_key_sec1(&self) -> [u8; 65];

    /// Submit a 32-byte SHA-256 digest for ECDSA P-256 signing.
    fn submit_p256_sign(&mut self, digest: &[u8; 32]) -> Result<JobId, CryptoError>;

    /// Poll signature completion; returns fixed 64-byte big-endian `r || s`.
    fn poll_p256_sign(&mut self, id: JobId) -> CryptoPoll<[u8; 64]>;

    fn cancel_p256_sign(&mut self, id: JobId);
}

/// FIPS 203 ML-KEM-768 encapsulation key length (bytes).
pub const MLKEM768_EK_LEN: usize = 1184;
/// FIPS 203 ML-KEM-768 ciphertext length (bytes).
pub const MLKEM768_CT_LEN: usize = 1088;
/// FIPS 203 ML-KEM-768 shared secret length (bytes).
pub const MLKEM768_SS_LEN: usize = 32;

/// Hybrid TLS 1.3 `X25519MLKEM768` (`0x11EC`) server-side ML-KEM-768 encapsulation provider.
/// Plain X25519 (`0x001D`) handshakes NEVER call this trait (0.0% overhead).
pub trait Mlkem768Encaps {
    /// Returns `true` if this provider can perform ML-KEM-768 encapsulation.
    ///
    /// Stub providers such as [`NoMlkem768`] override this to return `false` so TLS
    /// servers passing `Some(&mut NoMlkem768)` never select `0x11EC` or emit an
    /// `0x11EC` HelloRetryRequest (`Neon #19 MED-03`).
    #[inline]
    fn is_available(&self) -> bool {
        true
    }

    /// Validate `ek` (FIPS 203 §7.2 modulus `< 3329` check, constant-time) and encapsulate
    /// `ss_out` into `ct_out` using 32 bytes of fresh CSPRNG entropy `m`.
    /// Must return `Err(CryptoError::InvalidInput)` if `ek` fails modulus validation.
    fn encaps(
        &mut self,
        ek: &[u8; MLKEM768_EK_LEN],
        m: &[u8; 32],
        ct_out: &mut [u8; MLKEM768_CT_LEN],
        ss_out: &mut [u8; MLKEM768_SS_LEN],
    ) -> Result<(), CryptoError>;
}

/// Zero-sized stub implementing [`Mlkem768Encaps`], reporting `is_available() == false`
/// and returning `Err(CryptoError::HardwareFault)` from `encaps`.
#[derive(Debug, Default, Clone, Copy)]
pub struct NoMlkem768;

impl Mlkem768Encaps for NoMlkem768 {
    #[inline]
    fn is_available(&self) -> bool {
        false
    }

    fn encaps(
        &mut self,
        _ek: &[u8; MLKEM768_EK_LEN],
        _m: &[u8; 32],
        _ct_out: &mut [u8; MLKEM768_CT_LEN],
        _ss_out: &mut [u8; MLKEM768_SS_LEN],
    ) -> Result<(), CryptoError> {
        Err(CryptoError::HardwareFault)
    }
}

/// Fast synchronous symmetric primitives (SCE AES-128-GCM / SHA-256 / TRNG).
pub trait SymCrypto {
    fn fill_random(&mut self, out: &mut [u8]) -> Result<(), CryptoError>;
    fn sha256(&self, data: &[u8]) -> [u8; 32];

    /// Returns `true` when hardware-accelerated SHA-256 / HMAC-SHA256 is active
    /// (e.g., Baochip-1x SCE `combohash`), allowing callers like `tls-slim` to choose
    /// between 2-kick hardware HMAC and pre-hashed software `HmacSha256Key`.
    #[inline]
    fn has_hw_sha256(&self) -> bool {
        false
    }

    /// One-shot SHA-256 over a slice sequence (zero heap allocation).
    fn sha256_slices(&self, parts: &[&[u8]]) -> [u8; 32] {
        sha256::sha256_slices(parts)
    }

    /// Compress one or more full 64-byte SHA-256 blocks into `state` using hardware
    /// acceleration when available.
    ///
    /// Returns `true` if `state` was updated in hardware, or `false` (leaving `state`
    /// completely unmodified) to trigger transparent software fallback.
    #[inline]
    fn sha256_compress_blocks(&self, _state: &mut [u32; 8], _blocks: &[u8]) -> bool {
        false
    }

    /// One-shot RFC 2104 HMAC-SHA256 over a multi-slice message (zero heap allocation).
    fn hmac_sha256_slices(&self, key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
        sha256::HmacSha256Key::new(key).mac_slices(parts)
    }

    /// Compute multiple HMAC-SHA256 tags under the same `key` (e.g. TLS 1.3 HKDF-Expand-Label
    /// under a single PRK), allowing hardware engines (SCE `combohash`) to hoist key loading,
    /// prechecks, and final scrub across the batch (`Neon #41 Q2 Rank 3`).
    fn hmac_sha256_batch_same_key(
        &self,
        key: &[u8],
        inputs: &[&[&[u8]]],
        outputs: &mut [[u8; 32]],
    ) {
        for (parts, out) in inputs.iter().zip(outputs.iter_mut()) {
            *out = self.hmac_sha256_slices(key, parts);
        }
    }

    fn aes128_gcm_encrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
    ) -> Result<[u8; 16], CryptoError>;
    fn aes128_gcm_decrypt_in_place(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        buf: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), CryptoError>;

    /// Encrypt `plaintext` + trailing 1-byte `inner_type` directly into `dst_ct`
    /// (`dst_ct.len() == plaintext.len() + 1`) with zero intermediate plaintext copy (`OPT-5I`).
    /// Defaults to copy + `aes128_gcm_encrypt_in_place`.
    fn aes128_gcm_encrypt_tls_record(
        &self,
        key: &[u8; 16],
        nonce: &[u8; 12],
        aad: &[u8],
        plaintext: &[u8],
        inner_type: u8,
        dst_ct: &mut [u8],
    ) -> Result<[u8; 16], CryptoError> {
        if plaintext.len().checked_add(1) != Some(dst_ct.len()) {
            return Err(CryptoError::InvalidInput);
        }
        dst_ct[..plaintext.len()].copy_from_slice(plaintext);
        dst_ct[plaintext.len()] = inner_type;
        self.aes128_gcm_encrypt_in_place(key, nonce, aad, dst_ct)
    }

    /// Execute `f` with a stack-scoped idle callback invoked while waiting on asynchronous
    /// crypto hardware (e.g. BIO Core 3 GHASH). Defaults to running `f()` directly.
    ///
    /// Bounded by `where Self: Sized` so `&dyn SymCrypto` remains object-safe.
    #[inline]
    fn with_idle_poll<R>(&self, _on_idle: &mut dyn FnMut(), f: impl FnOnce() -> R) -> R
    where
        Self: Sized,
    {
        f()
    }

    /// Optional hook to explicitly scrub cached symmetric traffic keys when all active
    /// sessions drain to idle (`Helium #119 INFO-1`).
    #[inline]
    fn clear_cached_keys(&self) {}
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotId {
    CertBundle,
    AcmeAccount,
    AppCounters,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NvError {
    BufferTooSmall,
    Corrupt,
    WriteFailed,
}

/// Power-loss-safe dual-slot A/B non-volatile store (RRAM on Baochip-1x).
pub trait NvStore {
    /// Load latest valid slot payload into `out`; `Ok(None)` if empty.
    fn load(&self, slot: SlotId, out: &mut [u8]) -> Result<Option<usize>, NvError>;
    /// Atomically persist `data` into the inactive A/B half with generation + CRC32.
    fn store(&mut self, slot: SlotId, data: &[u8]) -> Result<(), NvError>;
}

/// Default Baochip-1x application heap cap: 1.2 MiB (`floor(1.2 * 1024 * 1024)` bytes).
pub const DEFAULT_HEAP_LIMIT_BYTES: usize = 1_258_291;

/// Live telemetry snapshot from a hard-capped allocator.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct AllocStats {
    pub live_bytes: usize,
    pub peak_bytes: usize,
    pub limit_bytes: usize,
    pub alloc_count: usize,
    pub dealloc_count: usize,
    pub failed_allocs: usize,
}

/// Live server telemetry snapshot exposed to dynamic `/stats` route and load tests.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct ServerMetrics {
    pub uptime_ms: u64,
    pub active_conns: u16,
    pub max_conns: u16,
    pub inflight_handshakes: u16,
    pub bio_queue_depth: u16,
    pub handshakes_full: u64,
    pub handshakes_resumed: u64,
    pub handshakes_shed: u64,
    pub handshakes_timed_out: u64,
    pub conns_evicted_lru: u64,
    pub requests_total: u64,
    pub bytes_tx_total: u64,
    pub heap_used_bytes: u32,
    pub heap_peak_bytes: u32,
    pub heap_limit_bytes: u32,
    pub cert_expires_unix: u64,
}

/// Shared ACME validation token bridge between `acme-min`, `http-core`, and TLS ALPN.
pub trait AcmeChallengeStore {
    fn set_http01(&mut self, token: &[u8], key_auth: &[u8]);
    fn clear_http01(&mut self);
    fn get_http01(&self, token: &[u8]) -> Option<&[u8]>;

    fn set_alpn01_cert_der(&mut self, cert_der: &[u8]);
    fn clear_alpn01_cert(&mut self);
    fn get_alpn01_cert_der(&self) -> Option<&[u8]>;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HttpMethod {
    Get,
    Head,
    Post,
}

#[derive(Debug, Clone, Copy)]
pub struct HttpRequestView<'a> {
    pub method: HttpMethod,
    pub path: &'a str,
    pub accept_brotli: bool,
    pub accept_gzip: bool,
    pub if_none_match: Option<&'a str>,
    pub keep_alive: bool,
    pub body: &'a [u8],
}

/// Response body: either zero-copy static XIP RRAM bytes (`Static`), borrowed
/// pre-baked cache bytes (`Prebaked`), formatted dynamic bytes (`Dynamic`), or
/// dynamically formatted headers in scratch paired with a static XIP RRAM body
/// (`SplitStatic`).
pub enum ResponseBody<'a> {
    /// Complete pre-baked HTTP response (status + headers + body) in static XIP RRAM.
    /// Streamed directly via zero-heap `TxStream::Prebaked` regardless of payload size.
    Static(&'static [u8]),
    /// Complete pre-baked HTTP response borrowed from a mutable app buffer (e.g. 1 Hz cache).
    Prebaked(&'a [u8]),
    /// Dynamic response written into caller-provided scratch buffer (`len` bytes).
    Dynamic(usize),
    /// Dynamic HTTP/1.1 header prefix in caller scratch (`scratch[..head_len]`) followed by
    /// a static XIP RRAM body (`body`). Eliminates per-route duplicated HTTP headers in RRAM.
    SplitStatic {
        head_len: usize,
        body: &'static [u8],
        force_close: bool,
    },
}

/// Application route handler (static XIP assets + O(1) allocation-free dynamic routes).
pub trait AppHandler {
    fn handle<'a>(
        &'a mut self,
        req: &HttpRequestView<'_>,
        metrics: &ServerMetrics,
        acme: &dyn AcmeChallengeStore,
        scratch: &mut [u8],
    ) -> ResponseBody<'a>;
}

/// Utility: convert a fixed 64-byte big-endian ECDSA `(r || s)` signature into
/// ASN.1 DER (`SEQUENCE { INTEGER r, INTEGER s }`), returning bytes written (`<= 72`).
#[cold]
pub fn ecdsa_raw64_to_der(raw: &[u8; 64], out: &mut [u8; 72]) -> usize {
    fn write_int(src: &[u8], dst: &mut [u8]) -> usize {
        let mut start = 0;
        while start < src.len() - 1 && src[start] == 0 {
            start += 1;
        }
        let need_pad = (src[start] & 0x80) != 0;
        let len = (src.len() - start) + usize::from(need_pad);
        dst[0] = 0x02;
        dst[1] = len as u8;
        let mut idx = 2;
        if need_pad {
            dst[idx] = 0x00;
            idx += 1;
        }
        dst[idx..idx + (src.len() - start)].copy_from_slice(&src[start..]);
        2 + len
    }

    let mut tmp = [0u8; 70];
    let r_len = write_int(&raw[0..32], &mut tmp[0..35]);
    let s_len = write_int(&raw[32..64], &mut tmp[r_len..r_len + 35]);
    let seq_len = r_len + s_len;
    out[0] = 0x30;
    out[1] = seq_len as u8;
    out[2..2 + seq_len].copy_from_slice(&tmp[..seq_len]);
    2 + seq_len
}
