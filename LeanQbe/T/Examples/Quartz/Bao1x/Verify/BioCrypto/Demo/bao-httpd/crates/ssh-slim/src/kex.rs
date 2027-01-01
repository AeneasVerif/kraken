//! SSH-2 Key Exchange (`curve25519-sha256` / `curve25519-sha256@libssh.org`),
//! RFC 5656 `ecdsa-sha2-nistp256` host key & signature encoding, RFC 8731 exchange hash `H`,
//! and RFC 4253 §7.2 traffic key derivation.
//!
//! Zero-heap, `#![no_std]`, `#![forbid(unsafe_code)]`.

use bao_traits::SymCrypto;
use bao_traits::sha256::Sha256;
use zeroize::Zeroize;

use crate::wire::{
    AesGcmCipher, Reader, SSH_MSG_KEXINIT, WireError, Writer, namelist_contains, namelist_first,
    namelist_negotiate,
};

/// Server identification string `V_S` (without trailing `\r\n`).
pub const SERVER_VERSION: &[u8] = b"SSH-2.0-BaoSSH_0.1";

/// Server banner transmitted on the wire (`V_S || "\r\n"`).
pub const SERVER_BANNER: &[u8] = b"SSH-2.0-BaoSSH_0.1\r\n";

/// Classic KEX algorithm list advertising `kex-strict-s-v00@openssh.com` (Terrapin defense).
pub const SERVER_KEX_ALGS: &[u8] =
    b"curve25519-sha256,curve25519-sha256@libssh.org,kex-strict-s-v00@openssh.com";
/// Hybrid PQ + classic KEX algorithm list offered when an [`bao_traits::Mlkem768Encaps`]
/// provider is available.
pub const SERVER_KEX_ALGS_HYBRID: &[u8] =
    b"mlkem768x25519-sha256,curve25519-sha256,curve25519-sha256@libssh.org,kex-strict-s-v00@openssh.com";
pub const SERVER_HOST_KEY_ALGS: &[u8] = b"ecdsa-sha2-nistp256";
pub const SERVER_CIPHER_ALGS: &[u8] = b"aes128-gcm@openssh.com";
pub const SERVER_MAC_ALGS: &[u8] = b"hmac-sha2-256";
pub const SERVER_COMP_ALGS: &[u8] = b"none";

/// Exact length of an `ecdsa-sha2-nistp256` SSH host key blob:
/// `str("ecdsa-sha2-nistp256") [23] + str("nistp256") [12] + str(sec1[65]) [69] = 104`.
pub const HOST_KEY_BLOB_LEN: usize = 104;

/// Maximum length of our server `KEXINIT` payload (`I_S`).
pub const MAX_SERVER_KEXINIT_LEN: usize = 288;

/// Negotiated key-exchange algorithm.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KexAlg {
    /// Classic RFC 8731 `curve25519-sha256` / `curve25519-sha256@libssh.org` (`mpint(K)`).
    Curve25519Sha256,
    /// Hybrid post-quantum `mlkem768x25519-sha256` (`string(SHA-256(mlkem_ss || x25519_ss))`).
    Mlkem768X25519Sha256,
}

/// KEX negotiation errors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KexError {
    Wire(WireError),
    NoCommonKex,
    NoCommonHostKey,
    NoCommonCipher,
    NoCommonCompression,
    InvalidClientKey,
    LowOrderSharedSecret,
}

impl From<WireError> for KexError {
    #[inline]
    fn from(e: WireError) -> Self {
        Self::Wire(e)
    }
}

/// Outcome of parsing the client's `SSH_MSG_KEXINIT`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NegotiatedKex {
    /// Selected key-exchange algorithm.
    pub alg: KexAlg,
    /// True if client advertised `kex-strict-c-v00@openssh.com`.
    pub strict_kex: bool,
    /// True if `first_kex_packet_follows == true` AND client guessed wrong (RFC 4253 §7.1).
    pub skip_guessed_kex_packet: bool,
}

/// Serialize server's deterministic `SSH_MSG_KEXINIT` payload (`I_S`) from `cookie`
/// (classic `curve25519-sha256` only).
#[inline]
pub fn write_server_kexinit(cookie: &[u8; 16], out: &mut [u8]) -> Result<usize, WireError> {
    write_server_kexinit_with_hybrid(cookie, false, out)
}

/// Serialize server's deterministic `SSH_MSG_KEXINIT` payload (`I_S`) from `cookie`,
/// optionally advertising `mlkem768x25519-sha256` first when `offer_hybrid` is `true`.
#[inline(never)]
pub fn write_server_kexinit_with_hybrid(
    cookie: &[u8; 16],
    offer_hybrid: bool,
    out: &mut [u8],
) -> Result<usize, WireError> {
    let mut w = Writer::new(out);
    w.write_u8(SSH_MSG_KEXINIT)?;
    w.write_raw(cookie)?;
    w.write_string(if offer_hybrid {
        SERVER_KEX_ALGS_HYBRID
    } else {
        SERVER_KEX_ALGS
    })?;
    w.write_string(SERVER_HOST_KEY_ALGS)?;
    w.write_string(SERVER_CIPHER_ALGS)?;
    w.write_string(SERVER_CIPHER_ALGS)?;
    w.write_string(SERVER_MAC_ALGS)?;
    w.write_string(SERVER_MAC_ALGS)?;
    w.write_string(SERVER_COMP_ALGS)?;
    w.write_string(SERVER_COMP_ALGS)?;
    w.write_string(b"")?; // languages c2s
    w.write_string(b"")?; // languages s2c
    w.write_bool(false)?; // first_kex_packet_follows
    w.write_u32(0)?; // reserved
    Ok(w.len())
}

/// Parse and negotiate algorithms from the client's `SSH_MSG_KEXINIT` payload (`I_C`)
/// (classic `curve25519-sha256` only).
#[inline]
pub fn parse_client_kexinit(payload: &[u8]) -> Result<NegotiatedKex, KexError> {
    parse_client_kexinit_with_hybrid(payload, false)
}

/// Parse and negotiate algorithms from the client's `SSH_MSG_KEXINIT` payload (`I_C`),
/// allowing `mlkem768x25519-sha256` when `offer_hybrid` is `true`.
#[inline(never)]
pub fn parse_client_kexinit_with_hybrid(
    payload: &[u8],
    offer_hybrid: bool,
) -> Result<NegotiatedKex, KexError> {
    let mut r = Reader::new(payload);
    let msg_type = r.read_u8()?;
    if msg_type != SSH_MSG_KEXINIT {
        return Err(KexError::Wire(WireError::Truncated));
    }
    let _cookie = r.read_bytes(16)?;
    let kex_algs = r.read_string()?;
    let host_key_algs = r.read_string()?;
    let enc_c2s = r.read_string()?;
    let enc_s2c = r.read_string()?;
    let _mac_c2s = r.read_string()?;
    let _mac_s2c = r.read_string()?;
    let comp_c2s = r.read_string()?;
    let comp_s2c = r.read_string()?;
    let _lang_c2s = r.read_string()?;
    let _lang_s2c = r.read_string()?;
    let first_kex_follows = r.read_bool()?;
    let _reserved = r.read_u32()?;
    r.expect_eof()?;

    let strict_kex = namelist_contains(kex_algs, b"kex-strict-c-v00@openssh.com");

    const SUPPORTED_KEX_CLASSIC: [&[u8]; 2] =
        [b"curve25519-sha256", b"curve25519-sha256@libssh.org"];
    const SUPPORTED_KEX_HYBRID: [&[u8]; 3] = [
        b"mlkem768x25519-sha256",
        b"curve25519-sha256",
        b"curve25519-sha256@libssh.org",
    ];
    const SUPPORTED_HK: [&[u8]; 1] = [b"ecdsa-sha2-nistp256"];
    const SUPPORTED_CIPHER: [&[u8]; 1] = [b"aes128-gcm@openssh.com"];
    const SUPPORTED_COMP: [&[u8]; 1] = [b"none"];

    let supported_kex: &[&[u8]] = if offer_hybrid {
        &SUPPORTED_KEX_HYBRID
    } else {
        &SUPPORTED_KEX_CLASSIC
    };

    let chosen_kex =
        namelist_negotiate(kex_algs, supported_kex).ok_or(KexError::NoCommonKex)?;
    let alg = if chosen_kex == b"mlkem768x25519-sha256" {
        KexAlg::Mlkem768X25519Sha256
    } else {
        KexAlg::Curve25519Sha256
    };
    let _chosen_hk =
        namelist_negotiate(host_key_algs, &SUPPORTED_HK).ok_or(KexError::NoCommonHostKey)?;
    let _ = namelist_negotiate(enc_c2s, &SUPPORTED_CIPHER).ok_or(KexError::NoCommonCipher)?;
    let _ = namelist_negotiate(enc_s2c, &SUPPORTED_CIPHER).ok_or(KexError::NoCommonCipher)?;
    // Note: `aes128-gcm@openssh.com` is an AEAD cipher; per OpenSSH PROTOCOL §1.6 / RFC 5647,
    // MAC negotiation is ignored when an AEAD cipher is selected.
    let _ = namelist_negotiate(comp_c2s, &SUPPORTED_COMP).ok_or(KexError::NoCommonCompression)?;
    let _ = namelist_negotiate(comp_s2c, &SUPPORTED_COMP).ok_or(KexError::NoCommonCompression)?;

    // RFC 4253 §7.1: guessed first KEX packet is correct iff BOTH client and server have the
    // exact same first-preferred KEX and host-key algorithms.
    let guess_ok = namelist_first(kex_algs) == supported_kex[0]
        && namelist_first(host_key_algs) == SUPPORTED_HK[0];
    let skip_guessed_kex_packet = first_kex_follows && !guess_ok;

    Ok(NegotiatedKex {
        alg,
        strict_kex,
        skip_guessed_kex_packet,
    })
}

/// Encode an `ecdsa-sha2-nistp256` SSH host key blob `K_S` (RFC 5656 §3.1):
/// `str("ecdsa-sha2-nistp256") || str("nistp256") || str(sec1_65b)`.
#[inline(never)]
pub fn write_host_key_blob(
    pub_sec1: &[u8; 65],
    out: &mut [u8; HOST_KEY_BLOB_LEN],
) -> Result<usize, WireError> {
    let mut w = Writer::new(out);
    w.write_string(b"ecdsa-sha2-nistp256")?;
    w.write_string(b"nistp256")?;
    w.write_string(pub_sec1)?;
    Ok(w.len())
}

/// Convert a raw 64-byte big-endian ECDSA P-256 signature (`r || s`) into an RFC 5656 §3.1.2
/// SSH signature blob: `str("ecdsa-sha2-nistp256") || str(mpint(r) || mpint(s))`.
#[inline(never)]
pub fn write_ecdsa_sig_blob(
    raw_sig_64: &[u8; 64],
    out: &mut [u8; 128],
) -> Result<usize, WireError> {
    let mut inner = [0u8; 80];
    let mut iw = Writer::new(&mut inner);
    iw.write_mpint(&raw_sig_64[0..32])?;
    iw.write_mpint(&raw_sig_64[32..64])?;
    let inner_len = iw.len();

    let mut w = Writer::new(out);
    w.write_string(b"ecdsa-sha2-nistp256")?;
    w.write_string(&inner[..inner_len])?;
    Ok(w.len())
}

/// Feed an SSH `string` (`u32_be(len) || data`) into a streaming SHA-256 hasher.
#[inline]
pub fn hash_ssh_string(hasher: &mut Sha256, data: &[u8]) {
    let len = (data.len() as u32).to_be_bytes();
    hasher.update(&len);
    hasher.update(data);
}

/// Feed an unsigned big-endian integer encoded as an SSH `mpint` into a streaming SHA-256 hasher.
#[inline(never)]
pub fn hash_ssh_mpint(hasher: &mut Sha256, be_unsigned: &[u8]) {
    let mut start = 0usize;
    while start < be_unsigned.len() && be_unsigned[start] == 0 {
        start += 1;
    }
    let trimmed = &be_unsigned[start..];
    if trimmed.is_empty() {
        hasher.update(&0u32.to_be_bytes());
        return;
    }
    let need_zero = (trimmed[0] & 0x80) != 0;
    let len = (trimmed.len() + usize::from(need_zero)) as u32;
    hasher.update(&len.to_be_bytes());
    if need_zero {
        hasher.update(&[0x00]);
    }
    hasher.update(trimmed);
}

/// Derived directional `aes128-gcm@openssh.com` cipher states.
pub struct DerivedCiphers {
    pub rx: AesGcmCipher,
    pub tx: AesGcmCipher,
}

/// Derive SSH-2 directional IVs and AES-128-GCM keys per RFC 4253 §7.2 (`curve25519-sha256`).
#[inline]
pub fn derive_ciphers<C: SymCrypto + ?Sized>(
    shared_k: &[u8; 32],
    exchange_hash: &[u8; 32],
    session_id: &[u8; 32],
    sym: &C,
) -> DerivedCiphers {
    derive_ciphers_with_alg(
        shared_k,
        exchange_hash,
        session_id,
        KexAlg::Curve25519Sha256,
        sym,
    )
}

/// Derive SSH-2 directional IVs and AES-128-GCM keys per RFC 4253 §7.2:
/// - `Curve25519Sha256`: encodes `K` as `mpint(K)`.
/// - `Mlkem768X25519Sha256`: encodes `K` as `string(K)` (NOT `mpint`!).
///
/// Zeroizes temporary encoded `K` and digest buffers before returning.
#[inline(never)]
pub fn derive_ciphers_with_alg<C: SymCrypto + ?Sized>(
    shared_k: &[u8; 32],
    exchange_hash: &[u8; 32],
    session_id: &[u8; 32],
    alg: KexAlg,
    sym: &C,
) -> DerivedCiphers {
    let mut k_enc = [0u8; 37];
    let k_len = {
        let mut w = Writer::new(&mut k_enc);
        match alg {
            // 32-byte mpint is at most 4 + 1 + 32 = 37 bytes, so this never fails.
            KexAlg::Curve25519Sha256 => {
                let _ = w.write_mpint(shared_k);
            }
            // Hybrid PQ KEX encodes K as SSH `string` (4 + 32 = 36 bytes).
            KexAlg::Mlkem768X25519Sha256 => {
                let _ = w.write_string(shared_k);
            }
        }
        w.len()
    };
    let ke = &k_enc[..k_len];

    let mut d_a = sym.sha256_slices(&[ke, exchange_hash, b"A", session_id]);
    let mut d_b = sym.sha256_slices(&[ke, exchange_hash, b"B", session_id]);
    let mut d_c = sym.sha256_slices(&[ke, exchange_hash, b"C", session_id]);
    let mut d_d = sym.sha256_slices(&[ke, exchange_hash, b"D", session_id]);

    let mut iv_c2s = [0u8; 12];
    let mut iv_s2c = [0u8; 12];
    let mut key_c2s = [0u8; 16];
    let mut key_s2c = [0u8; 16];
    iv_c2s.copy_from_slice(&d_a[..12]);
    iv_s2c.copy_from_slice(&d_b[..12]);
    key_c2s.copy_from_slice(&d_c[..16]);
    key_s2c.copy_from_slice(&d_d[..16]);

    k_enc.zeroize();
    d_a.zeroize();
    d_b.zeroize();
    d_c.zeroize();
    d_d.zeroize();

    let derived = DerivedCiphers {
        rx: AesGcmCipher::new(key_c2s, iv_c2s),
        tx: AesGcmCipher::new(key_s2c, iv_s2c),
    };

    iv_c2s.zeroize();
    iv_s2c.zeroize();
    key_c2s.zeroize();
    key_s2c.zeroize();

    derived
}

#[cfg(test)]
mod tests {
    use super::*;
    use bao1x_zkne_sym::{Aes128CtrDrbg, ZkneSymCrypto};

    #[test]
    fn server_kexinit_parses_back_cleanly() {
        let cookie = [0xA5u8; 16];
        let mut buf = [0u8; MAX_SERVER_KEXINIT_LEN];
        let len = write_server_kexinit(&cookie, &mut buf).unwrap();
        assert!(len < MAX_SERVER_KEXINIT_LEN);
        let neg = parse_client_kexinit(&buf[..len]).unwrap();
        // Server KEXINIT has kex-strict-s, not kex-strict-c
        assert!(!neg.strict_kex);
        assert!(!neg.skip_guessed_kex_packet);
    }

    #[test]
    fn host_key_and_sig_blob_formats() {
        let mut pub_sec1 = [0x22u8; 65];
        pub_sec1[0] = 0x04;
        let mut hk = [0u8; HOST_KEY_BLOB_LEN];
        let len = write_host_key_blob(&pub_sec1, &mut hk).unwrap();
        assert_eq!(len, HOST_KEY_BLOB_LEN);
        let mut r = Reader::new(&hk);
        assert_eq!(r.read_string().unwrap(), b"ecdsa-sha2-nistp256");
        assert_eq!(r.read_string().unwrap(), b"nistp256");
        assert_eq!(r.read_string().unwrap(), &pub_sec1);
        r.expect_eof().unwrap();

        let mut raw_sig = [0u8; 64];
        raw_sig[0] = 0x80; // forces leading 0x00 in mpint(r)
        raw_sig[32] = 0x00;
        raw_sig[33] = 0x7F; // strips leading 0x00 in mpint(s)
        let mut sig_blob = [0u8; 128];
        let slen = write_ecdsa_sig_blob(&raw_sig, &mut sig_blob).unwrap();
        let mut r = Reader::new(&sig_blob[..slen]);
        assert_eq!(r.read_string().unwrap(), b"ecdsa-sha2-nistp256");
        let inner = r.read_string().unwrap();
        r.expect_eof().unwrap();
        let mut ir = Reader::new(inner);
        let r_mp = ir.read_string().unwrap();
        let s_mp = ir.read_string().unwrap();
        ir.expect_eof().unwrap();
        assert_eq!(r_mp.len(), 33);
        assert_eq!(r_mp[0], 0x00);
        assert_eq!(r_mp[1], 0x80);
        assert_eq!(s_mp.len(), 31);
        assert_eq!(s_mp[0], 0x7F);
    }

    #[test]
    fn key_derivation_deterministic_and_distinct() {
        let sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[7u8; 64]));
        let k = [0x88u8; 32];
        let h = [0x33u8; 32];
        let c = derive_ciphers(&k, &h, &h, &sym);
        assert_ne!(c.rx.key, c.tx.key);
        assert_ne!(c.rx.iv, c.tx.iv);
    }

    #[test]
    fn first_kex_packet_follows_checks_server_first_preference() {
        let build_kexinit = |kex: &[u8], hk: &[u8], follows: bool| {
            let mut buf = [0u8; 256];
            let mut w = Writer::new(&mut buf);
            w.write_u8(SSH_MSG_KEXINIT).unwrap();
            w.write_raw(&[0x55u8; 16]).unwrap();
            w.write_string(kex).unwrap();
            w.write_string(hk).unwrap();
            w.write_string(b"aes128-gcm@openssh.com").unwrap();
            w.write_string(b"aes128-gcm@openssh.com").unwrap();
            w.write_string(b"hmac-sha2-256").unwrap();
            w.write_string(b"hmac-sha2-256").unwrap();
            w.write_string(b"none").unwrap();
            w.write_string(b"none").unwrap();
            w.write_string(b"").unwrap();
            w.write_string(b"").unwrap();
            w.write_bool(follows).unwrap();
            w.write_u32(0).unwrap();
            let len = w.len();
            (buf, len)
        };

        // Client prefers server's 2nd KEX alg (`@libssh.org`) -> RFC 4253 §7.1 guess is WRONG.
        let (buf, len) = build_kexinit(
            b"curve25519-sha256@libssh.org,curve25519-sha256",
            b"ecdsa-sha2-nistp256",
            true,
        );
        let neg = parse_client_kexinit(&buf[..len]).unwrap();
        assert!(neg.skip_guessed_kex_packet);

        // Client prefers server's 1st KEX alg and 1st host key -> guess is CORRECT.
        let (buf, len) = build_kexinit(
            b"curve25519-sha256,curve25519-sha256@libssh.org",
            b"ecdsa-sha2-nistp256",
            true,
        );
        let neg = parse_client_kexinit(&buf[..len]).unwrap();
        assert!(!neg.skip_guessed_kex_packet);
    }

    #[test]
    fn hybrid_kexinit_negotiation_and_string_key_derivation() {
        let cookie = [0x5Au8; 16];
        let mut buf = [0u8; MAX_SERVER_KEXINIT_LEN];
        let len = write_server_kexinit_with_hybrid(&cookie, true, &mut buf).unwrap();
        assert!(len < MAX_SERVER_KEXINIT_LEN);
        let neg = parse_client_kexinit_with_hybrid(&buf[..len], true).unwrap();
        assert_eq!(neg.alg, KexAlg::Mlkem768X25519Sha256);
        assert!(!neg.skip_guessed_kex_packet);

        // When hybrid is NOT offered, same KEXINIT falls back to classic curve25519-sha256.
        let neg_classic = parse_client_kexinit_with_hybrid(&buf[..len], false).unwrap();
        assert_eq!(neg_classic.alg, KexAlg::Curve25519Sha256);

        // When MSB of K is set (0x80), mpint(K) prepends 0x00 while string(K) does NOT.
        let sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[9u8; 64]));
        let mut k = [0x11u8; 32];
        k[0] = 0x80;
        let h = [0x22u8; 32];
        let c_classic =
            derive_ciphers_with_alg(&k, &h, &h, KexAlg::Curve25519Sha256, &sym);
        let c_hybrid =
            derive_ciphers_with_alg(&k, &h, &h, KexAlg::Mlkem768X25519Sha256, &sym);
        assert_ne!(c_classic.rx.key, c_hybrid.rx.key);
        assert_ne!(c_classic.tx.key, c_hybrid.tx.key);
    }
}
