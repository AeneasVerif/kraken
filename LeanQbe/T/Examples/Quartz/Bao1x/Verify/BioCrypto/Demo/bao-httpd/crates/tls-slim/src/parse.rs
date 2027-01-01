//! Zero-alloc, zero-panic RFC 8446 ClientHello parser.
//! Extracts `X25519MLKEM768` (`0x11ec`, zero-copy byte range) and `X25519` (`0x001d`),
//! supported_groups, ALPN, SNI, early_data, PSK identity 0 + binder, and binder
//! truncation offset in BoringSSL phase order.

use crate::TlsError;

pub const TLS_AES_128_GCM_SHA256: u16 = 0x1301;
pub const GROUP_X25519: u16 = 0x001d;
pub const GROUP_X25519MLKEM768: u16 = 0x11ec;
pub const X25519MLKEM768_CLIENT_SHARE_LEN: usize = 1216;
pub const X25519MLKEM768_SERVER_SHARE_LEN: usize = 1120;
pub const SIG_ECDSA_SECP256R1_SHA256: u16 = 0x0403;
pub const TLS_VERSION_1_3: u16 = 0x0304;

pub const EXT_SERVER_NAME: u16 = 0x0000;
pub const EXT_SUPPORTED_GROUPS: u16 = 0x000a;
pub const EXT_SIGNATURE_ALGORITHMS: u16 = 0x000d;
pub const EXT_ALPN: u16 = 0x0010;
pub const EXT_PRE_SHARED_KEY: u16 = 0x0029;
pub const EXT_EARLY_DATA: u16 = 0x002a;
pub const EXT_SUPPORTED_VERSIONS: u16 = 0x002b;
pub const EXT_PSK_KEY_EXCHANGE_MODES: u16 = 0x002d;
pub const EXT_KEY_SHARE: u16 = 0x0033;
pub const EXT_QUIC_TRANSPORT_PARAMETERS: u16 = 0x0039;

/// Bounded maximum number of `ClientHello` extensions (`BSSL-DIFF-1-04` / `DIFF-5-02`).
/// Blocks quadratic duplicate-scan CPU DoS while comfortably exceeding real browsers (~12-20).
pub const MAX_CH_EXTENSIONS: usize = 64;

#[derive(Clone, Copy)]
pub struct PskOffer<'a> {
    pub identity: &'a [u8],
    pub binder: &'a [u8],
}

pub struct ParsedClientHello<'a> {
    pub legacy_session_id: &'a [u8],
    pub has_aes128_gcm_sha256: bool,
    pub has_ecdsa_p256_sha256: bool,
    pub has_supported_groups: bool,
    pub has_supported_x25519: bool,
    pub supports_x25519mlkem768: bool,
    pub has_key_share: bool,
    /// Number of `KeyShareEntry` elements in the `key_share` extension (`0..=32`).
    /// Used to enforce RFC 8446 §4.2.8 (`key_share_count == 1`) on post-HRR CH2 (`Neon #19 MED-01`).
    pub key_share_count: u8,
    /// Raw offered `X25519` (`0x001D`) `key_exchange` slice (exact 32-byte length is validated
    /// only when `X25519` is selected, `Neon #18 MED-1`).
    pub x25519_key_share: Option<&'a [u8]>,
    /// Zero-copy `(offset, len)` of the offered `X25519MLKEM768` (`0x11EC`) `key_exchange`
    /// inside `ch_msg` (exact 1,216-byte length is validated only when `0x11EC` is selected,
    /// `Neon #18 MED-1`).
    pub x25519mlkem768_share_range: Option<(usize, usize)>,
    pub has_alpn: bool,
    pub alpn_proto_count: u8,
    pub alpn_http11: bool,
    pub alpn_acme_tls1: bool,
    pub early_data_offered: bool,
    pub has_psk_key_exchange_modes: bool,
    pub psk_dhe_ke: bool,
    /// First offered PSK identity + binder (index 0 only, matching BoringSSL `tls13_server.cc:532`).
    pub psk_offer_0: Option<PskOffer<'a>>,
    pub psk_offer_count: usize,
    /// Exact byte offset in `ch_msg` of the `binders` vector (for truncated transcript hash).
    pub psk_binders_offset: usize,
}

/// Zero-sized internal decode error so `Result<&'a [u8], DecodeErr>` fits in two RV32
/// registers with zero `sret`/`memcpy` (`Neon #34 Rank 3`).
struct DecodeErr;

impl From<DecodeErr> for TlsError {
    #[inline(always)]
    fn from(_: DecodeErr) -> Self {
        TlsError::DecodeError
    }
}

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    #[inline]
    const fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    #[inline]
    const fn remaining(&self) -> usize {
        self.buf.len() - self.pos
    }

    #[inline]
    const fn is_empty(&self) -> bool {
        self.pos == self.buf.len()
    }

    #[inline]
    fn take(&mut self, n: usize) -> Result<&'a [u8], DecodeErr> {
        let end = self.pos.checked_add(n).ok_or(DecodeErr)?;
        let s = self.buf.get(self.pos..end).ok_or(DecodeErr)?;
        self.pos = end;
        Ok(s)
    }

    #[inline]
    fn take_array<const N: usize>(&mut self) -> Result<&'a [u8; N], DecodeErr> {
        let (arr, _) = self
            .buf
            .get(self.pos..)
            .and_then(|s| s.split_first_chunk::<N>())
            .ok_or(DecodeErr)?;
        self.pos += N;
        Ok(arr)
    }

    #[inline]
    fn u8(&mut self) -> Result<u8, DecodeErr> {
        Ok(self.take_array::<1>()?[0])
    }

    #[inline]
    fn u16(&mut self) -> Result<u16, DecodeErr> {
        Ok(u16::from_be_bytes(*self.take_array::<2>()?))
    }

    #[inline]
    fn u24(&mut self) -> Result<usize, DecodeErr> {
        let [b0, b1, b2] = *self.take_array::<3>()?;
        Ok(((b0 as usize) << 16) | ((b1 as usize) << 8) | (b2 as usize))
    }

    #[inline]
    fn sub_u8(&mut self) -> Result<Reader<'a>, DecodeErr> {
        let len = self.u8()? as usize;
        Ok(Reader::new(self.take(len)?))
    }

    #[inline]
    fn sub_u16(&mut self) -> Result<Reader<'a>, DecodeErr> {
        let len = self.u16()? as usize;
        Ok(Reader::new(self.take(len)?))
    }
}

#[inline]
fn is_valid_ascii_hostname(host: &[u8]) -> bool {
    if host.is_empty() || host.len() > 255 {
        return false;
    }
    for &b in host {
        if !(b.is_ascii_alphanumeric() || b == b'-' || b == b'.' || b == b'_') {
            return false;
        }
    }
    true
}

/// Parse a complete `ClientHello` handshake message (starting with `0x01 || uint24(len)`).
#[inline(never)]
pub fn parse_client_hello<'a>(ch_msg: &'a [u8]) -> Result<ParsedClientHello<'a>, TlsError> {
    let mut r = Reader::new(ch_msg);
    let msg_type = r.u8()?;
    if msg_type != 0x01 {
        return Err(TlsError::UnexpectedMessage);
    }
    let body_len = r.u24()?;
    if body_len != r.remaining() {
        return Err(TlsError::DecodeError);
    }

    let _legacy_version = r.u16()?;
    let _random = r.take(32)?;

    let sid_len = r.u8()? as usize;
    if sid_len > 32 {
        return Err(TlsError::DecodeError);
    }
    let legacy_session_id = r.take(sid_len)?;

    let mut cs = r.sub_u16()?;
    if cs.remaining() < 2 || (cs.remaining() & 1) != 0 {
        return Err(TlsError::DecodeError);
    }
    let mut has_aes128_gcm_sha256 = false;
    while !cs.is_empty() {
        if cs.u16()? == TLS_AES_128_GCM_SHA256 {
            has_aes128_gcm_sha256 = true;
            break;
        }
    }

    // Structural check only here (`BSSL-DIFF-1-12`): empty compression list is a decode error;
    // TLS 1.3's strict `[0x00]` requirement runs AFTER `supported_versions` negotiation.
    let comp_len = r.u8()? as usize;
    if comp_len == 0 {
        return Err(TlsError::DecodeError);
    }
    let comp_slice = r.take(comp_len)?;

    // TLS 1.3 ClientHello MUST contain extensions.
    if r.is_empty() {
        return Err(TlsError::ProtocolVersion);
    }
    let ext_total_len = r.u16()? as usize;
    let ext_start_in_msg = r.pos;
    let ext_slice = r.take(ext_total_len)?;
    if !r.is_empty() {
        return Err(TlsError::DecodeError);
    }

    // Phase 1 (`BSSL-DIFF-1-04/10`, `DIFF-5-02`): upfront extension framing validation,
    // O(1) bitmask duplicate check for ext_type < 64 + bounded array for >= 64,
    // and single-pass capture of known Phase-5 extensions in exact wire order.
    let mut seen_low: u64 = 0;
    let mut seen_high = [0u16; MAX_CH_EXTENSIONS];
    let mut seen_high_count = 0usize;
    let mut total_exts = 0usize;
    let mut sni_ext: Option<&'a [u8]> = None;
    let mut sv_ext: Option<&'a [u8]> = None;
    // At most 8 distinct known Phase-5 extension types exist; duplicates are rejected above.
    let mut known_exts = [(0u16, 0u16, 0u16); 8];
    let mut known_count = 0usize;
    let mut psk_is_last = false;
    {
        let mut scan = Reader::new(ext_slice);
        while !scan.is_empty() {
            let ext_type = scan.u16()?;
            let ext_len = scan.u16()? as usize;
            let data_off = scan.pos;
            let ext_data = scan.take(ext_len)?;
            if total_exts >= MAX_CH_EXTENSIONS {
                return Err(TlsError::DecodeError);
            }
            total_exts += 1;
            if ext_type < 64 {
                let bit = 1u64 << ext_type;
                if (seen_low & bit) != 0 {
                    return Err(TlsError::DecodeError);
                }
                seen_low |= bit;
                match ext_type {
                    EXT_SERVER_NAME => sni_ext = Some(ext_data),
                    EXT_SUPPORTED_VERSIONS => sv_ext = Some(ext_data),
                    EXT_SUPPORTED_GROUPS
                    | EXT_KEY_SHARE
                    | EXT_SIGNATURE_ALGORITHMS
                    | EXT_ALPN
                    | EXT_PSK_KEY_EXCHANGE_MODES
                    | EXT_EARLY_DATA
                    | EXT_QUIC_TRANSPORT_PARAMETERS
                    | EXT_PRE_SHARED_KEY => {
                        if ext_type == EXT_PRE_SHARED_KEY {
                            psk_is_last = scan.is_empty();
                        }
                        if let Some(slot) = known_exts.get_mut(known_count) {
                            *slot = (ext_type, data_off as u16, ext_len as u16);
                            known_count += 1;
                        }
                    }
                    _ => {}
                }
            } else {
                if seen_high[..seen_high_count].contains(&ext_type) {
                    return Err(TlsError::DecodeError);
                }
                let Some(slot) = seen_high.get_mut(seen_high_count) else {
                    return Err(TlsError::DecodeError);
                };
                *slot = ext_type;
                seen_high_count += 1;
            }
        }
    }

    // Phase 2 (`BSSL-DIFF-1-06`, BoringSSL `handshake_server.cc:428-477`): strict SNI validation.
    if let Some(sni_data) = sni_ext {
        let mut er = Reader::new(sni_data);
        let mut list = er.sub_u16()?;
        if !er.is_empty() {
            return Err(TlsError::DecodeError);
        }
        let name_type = list.u8()?;
        let host_len = list.u16()? as usize;
        // RFC 6066 §3: `opaque HostName<1..2^16-1>` forbids 0-length hostnames (`LOW-5`).
        if host_len == 0 {
            return Err(TlsError::DecodeError);
        }
        let host_name = list.take(host_len)?;
        // Strictly one ServerName entry.
        if !list.is_empty() {
            return Err(TlsError::DecodeError);
        }
        // `is_valid_ascii_hostname` already rejects NUL (`0x00`) and non-hostname bytes.
        if name_type != 0x00 || !is_valid_ascii_hostname(host_name) {
            return Err(TlsError::UnrecognizedName);
        }
    }

    // Phase 3 (`BSSL-DIFF-1-12`): negotiate `supported_versions` BEFORE TLS 1.3-only checks so
    // legacy TLS <= 1.2 clients receive `ProtocolVersion` (70).
    let Some(sv_data) = sv_ext else {
        return Err(TlsError::ProtocolVersion);
    };
    let mut has_tls13 = false;
    {
        let mut er = Reader::new(sv_data);
        let mut vr = er.sub_u8()?;
        if vr.remaining() < 2 || (vr.remaining() & 1) != 0 || !er.is_empty() {
            return Err(TlsError::DecodeError);
        }
        while !vr.is_empty() {
            if vr.u16()? == TLS_VERSION_1_3 {
                has_tls13 = true;
                break;
            }
        }
    }
    if !has_tls13 {
        return Err(TlsError::ProtocolVersion);
    }

    // Phase 4 (`BSSL-DIFF-1-12`): TLS 1.3 requires `legacy_compression_methods` to be `[0x00]`.
    if comp_slice != [0x00] {
        return Err(TlsError::IllegalParameter);
    }

    let mut out = ParsedClientHello {
        legacy_session_id,
        has_aes128_gcm_sha256,
        has_ecdsa_p256_sha256: false,
        has_supported_groups: false,
        has_supported_x25519: false,
        supports_x25519mlkem768: false,
        has_key_share: false,
        key_share_count: 0,
        x25519_key_share: None,
        x25519mlkem768_share_range: None,
        has_alpn: false,
        alpn_proto_count: 0,
        alpn_http11: false,
        alpn_acme_tls1: false,
        early_data_offered: false,
        has_psk_key_exchange_modes: false,
        psk_dhe_ke: false,
        psk_offer_0: None,
        psk_offer_count: 0,
        psk_binders_offset: 0,
    };

    // Phase 5: Parse captured known TLS 1.3 extensions in exact wire order (no second full scan).
    for &(ext_type, data_off, ext_len) in &known_exts[..known_count] {
        let data_off = data_off as usize;
        let ext_len = ext_len as usize;
        let ext_data_offset_in_msg = ext_start_in_msg + data_off;
        let Some(ext_data) = ext_slice.get(data_off..data_off + ext_len) else {
            return Err(TlsError::DecodeError);
        };

        match ext_type {
            EXT_SUPPORTED_GROUPS => {
                out.has_supported_groups = true;
                let mut er = Reader::new(ext_data);
                let mut gr = er.sub_u16()?;
                if gr.remaining() < 2 || (gr.remaining() & 1) != 0 || !er.is_empty() {
                    return Err(TlsError::DecodeError);
                }
                while !gr.is_empty() {
                    match gr.u16()? {
                        GROUP_X25519 => out.has_supported_x25519 = true,
                        GROUP_X25519MLKEM768 => out.supports_x25519mlkem768 = true,
                        _ => {}
                    }
                }
            }
            EXT_KEY_SHARE => {
                parse_key_share_extension(ext_data, ext_data_offset_in_msg, &mut out)?;
            }
            EXT_SIGNATURE_ALGORITHMS => {
                let mut er = Reader::new(ext_data);
                let mut sr = er.sub_u16()?;
                if sr.remaining() < 2 || (sr.remaining() & 1) != 0 || !er.is_empty() {
                    return Err(TlsError::DecodeError);
                }
                while !sr.is_empty() {
                    if sr.u16()? == SIG_ECDSA_SECP256R1_SHA256 {
                        out.has_ecdsa_p256_sha256 = true;
                        break;
                    }
                }
            }
            EXT_ALPN => {
                out.has_alpn = true;
                let mut er = Reader::new(ext_data);
                let mut ar = er.sub_u16()?;
                if ar.is_empty() || !er.is_empty() {
                    return Err(TlsError::DecodeError);
                }
                while !ar.is_empty() {
                    let plen = ar.u8()? as usize;
                    if plen == 0 {
                        return Err(TlsError::DecodeError);
                    }
                    let proto = ar.take(plen)?;
                    out.alpn_proto_count = out.alpn_proto_count.saturating_add(1);
                    if proto == b"acme-tls/1" {
                        out.alpn_acme_tls1 = true;
                    } else if proto == b"http/1.1" {
                        out.alpn_http11 = true;
                    }
                }
            }
            EXT_PSK_KEY_EXCHANGE_MODES => {
                out.has_psk_key_exchange_modes = true;
                let mut er = Reader::new(ext_data);
                let mut mr = er.sub_u8()?;
                if mr.is_empty() || !er.is_empty() {
                    return Err(TlsError::DecodeError);
                }
                while !mr.is_empty() {
                    if mr.u8()? == 0x01 {
                        out.psk_dhe_ke = true;
                    }
                }
            }
            EXT_EARLY_DATA => {
                // `BSSL-DIFF-1-08`: RFC 8446 §4.2.10 requires empty early_data body in ClientHello.
                if !ext_data.is_empty() {
                    return Err(TlsError::DecodeError);
                }
                out.early_data_offered = true;
            }
            EXT_QUIC_TRANSPORT_PARAMETERS => {
                // `BSSL-DIFF-1-17`: RFC 9001 §8.2 forbids 0x0039 on non-QUIC TCP.
                return Err(TlsError::UnsupportedExtension);
            }
            EXT_PRE_SHARED_KEY => {
                parse_psk_extension(ext_data, ext_data_offset_in_msg, psk_is_last, &mut out)?;
            }
            _ => {}
        }
    }

    Ok(out)
}

#[inline(never)]
fn parse_key_share_extension<'a>(
    ext_data: &'a [u8],
    ext_data_offset_in_msg: usize,
    out: &mut ParsedClientHello<'a>,
) -> Result<(), TlsError> {
    out.has_key_share = true;
    let mut er = Reader::new(ext_data);
    let mut kr = er.sub_u16()?;
    if !er.is_empty() {
        return Err(TlsError::DecodeError);
    }
    let kr_base_in_msg = ext_data_offset_in_msg + 2;
    let mut x25519_slice: Option<&'a [u8]> = None;
    let mut pq_share_entry: Option<(usize, usize)> = None;
    let mut seen_groups = [0u16; 32];
    let mut seen_group_count = 0usize;
    while !kr.is_empty() {
        let group = kr.u16()?;
        let key_len = kr.u16()? as usize;
        // RFC 8446 §4.2.8 requires opaque key_exchange<1..2^16-1>.
        if key_len == 0 {
            return Err(TlsError::DecodeError);
        }
        let key_off_in_msg = kr_base_in_msg + kr.pos;
        let key_bytes = kr.take(key_len)?;
        // RFC 8446 §4.2.8: clients MUST NOT offer multiple KeyShareEntry values
        // for the same group.
        if seen_groups[..seen_group_count].contains(&group) {
            return Err(TlsError::IllegalParameter);
        }
        // `LOW-05`: reject >32 key share entries rather than silently skipping
        // RFC 8446 §4.2.8 duplicate-group detection beyond `seen_groups.len()`.
        let Some(slot) = seen_groups.get_mut(seen_group_count) else {
            return Err(TlsError::DecodeError);
        };
        *slot = group;
        seen_group_count += 1;
        if group == GROUP_X25519 {
            x25519_slice = Some(key_bytes);
        } else if group == GROUP_X25519MLKEM768 {
            pq_share_entry = Some((key_off_in_msg, key_len));
        }
    }
    // `Neon #19 MED-01`: record total entry count for post-HRR CH2 validation.
    out.key_share_count = seen_group_count as u8;
    // `Neon #18 MED-1`: preserve raw slices/ranges without rejecting unselected
    // groups for non-standard lengths; exact lengths (32 B / 1,216 B) are enforced
    // in `process_client_hello` strictly on the selected group.
    out.x25519_key_share = x25519_slice;
    out.x25519mlkem768_share_range = pq_share_entry;
    Ok(())
}

#[cold]
#[inline(never)]
fn parse_psk_extension<'a>(
    ext_data: &'a [u8],
    ext_data_offset_in_msg: usize,
    psk_is_last: bool,
    out: &mut ParsedClientHello<'a>,
) -> Result<(), TlsError> {
    // `BSSL-DIFF-1-13` / `BSSL-DIFF-4` DIFF-04: RFC 8446 §4.2.11 requires
    // `pre_shared_key` to be the LAST extension — check BEFORE `psk_key_exchange_modes`
    // and BEFORE body parsing.
    if !psk_is_last {
        return Err(TlsError::IllegalParameter);
    }
    let mut er = Reader::new(ext_data);
    let mut ids = er.sub_u16()?;
    if ids.is_empty() {
        return Err(TlsError::DecodeError);
    }
    // Offset right before the 2-byte binders vector length.
    out.psk_binders_offset = ext_data_offset_in_msg + er.pos;

    let mut binders = er.sub_u16()?;
    if binders.is_empty() || !er.is_empty() {
        return Err(TlsError::DecodeError);
    }

    // `BSSL-DIFF-4` DIFF-12: parse identities and binders in lockstep (matching
    // BoringSSL `SSLOfferedPSKs::Next()`), rejecting count mismatch with
    // `IllegalParameter` and zero-length binders with `DecodeError` (short non-zero
    // binders proceed to constant-time binder check -> `DecryptError` 51, `DIFF-09`).
    let mut count = 0usize;
    while !ids.is_empty() || !binders.is_empty() {
        if ids.is_empty() || binders.is_empty() {
            return Err(TlsError::IllegalParameter);
        }
        let ilen = ids.u16()? as usize;
        if ilen == 0 {
            return Err(TlsError::DecodeError);
        }
        let ident = ids.take(ilen)?;
        ids.take(4)?; // obfuscated_ticket_age

        let blen = binders.u8()? as usize;
        if blen == 0 {
            return Err(TlsError::DecodeError);
        }
        let binder = binders.take(blen)?;

        if count == 0 {
            out.psk_offer_0 = Some(PskOffer {
                identity: ident,
                binder,
            });
        }
        count += 1;
    }
    out.psk_offer_count = count;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_min_ch_with_sni(sni_body: &[u8]) -> [u8; 128] {
        let mut msg = [0u8; 128];
        // Handshake header: ClientHello (0x01) + 3-byte len filled at end.
        msg[0] = 0x01;
        let mut p = 4;
        // legacy_version = 0x0303
        msg[p..p + 2].copy_from_slice(&[0x03, 0x03]);
        p += 2;
        // random (32 B)
        p += 32;
        // legacy_session_id len = 0
        msg[p] = 0;
        p += 1;
        // cipher_suites = [0x1301]
        msg[p..p + 4].copy_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        p += 4;
        // compression = [0x00]
        msg[p..p + 2].copy_from_slice(&[0x01, 0x00]);
        p += 2;
        // extensions: supported_versions (7 B) + SNI (4 + sni_body.len())
        let exts_len = 7 + 4 + sni_body.len();
        msg[p..p + 2].copy_from_slice(&(exts_len as u16).to_be_bytes());
        p += 2;
        msg[p..p + 7].copy_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        p += 7;
        msg[p..p + 2].copy_from_slice(&EXT_SERVER_NAME.to_be_bytes());
        msg[p + 2..p + 4].copy_from_slice(&(sni_body.len() as u16).to_be_bytes());
        p += 4;
        msg[p..p + sni_body.len()].copy_from_slice(sni_body);
        p += sni_body.len();
        let body_len = p - 4;
        msg[1] = (body_len >> 16) as u8;
        msg[2] = (body_len >> 8) as u8;
        msg[3] = (body_len & 0xff) as u8;
        msg
    }

    #[test]
    fn sni_empty_hostname_returns_decode_error() {
        // ServerNameList(len=3) { name_type=0, host_len=0 }
        let sni = [0x00, 0x03, 0x00, 0x00, 0x00];
        let buf = build_min_ch_with_sni(&sni);
        let len = 4 + (((buf[1] as usize) << 16) | ((buf[2] as usize) << 8) | (buf[3] as usize));
        assert_eq!(
            parse_client_hello(&buf[..len]).err(),
            Some(TlsError::DecodeError)
        );
    }

    #[test]
    fn sni_invalid_char_returns_unrecognized_name() {
        // ServerNameList(len=6) { name_type=0, host_len=3, "a\0b" }
        let sni = [0x00, 0x06, 0x00, 0x00, 0x03, b'a', 0x00, b'b'];
        let buf = build_min_ch_with_sni(&sni);
        let len = 4 + (((buf[1] as usize) << 16) | ((buf[2] as usize) << 8) | (buf[3] as usize));
        assert_eq!(
            parse_client_hello(&buf[..len]).err(),
            Some(TlsError::UnrecognizedName)
        );
    }

    #[test]
    fn low05_key_share_over_32_entries_is_rejected() {
        // Build a minimal TLS 1.3 ClientHello carrying 33 distinct 1-byte key_share entries.
        let mut msg = [0u8; 512];
        msg[0] = 0x01;
        let mut p = 4;
        msg[p..p + 2].copy_from_slice(&[0x03, 0x03]);
        p += 34; // legacy_version + 32 B random
        msg[p] = 0;
        p += 1;
        msg[p..p + 4].copy_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        p += 4;
        msg[p..p + 2].copy_from_slice(&[0x01, 0x00]);
        p += 2;
        let ks_entries_len = 33 * 5; // 2B group + 2B len(1) + 1B key
        let ks_ext_body_len = 2 + ks_entries_len;
        let exts_len = 7 + 4 + ks_ext_body_len;
        msg[p..p + 2].copy_from_slice(&(exts_len as u16).to_be_bytes());
        p += 2;
        msg[p..p + 7].copy_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        p += 7;
        msg[p..p + 2].copy_from_slice(&EXT_KEY_SHARE.to_be_bytes());
        msg[p + 2..p + 4].copy_from_slice(&(ks_ext_body_len as u16).to_be_bytes());
        msg[p + 4..p + 6].copy_from_slice(&(ks_entries_len as u16).to_be_bytes());
        p += 6;
        for g in 0u16..33 {
            let group = 0x0100 + g;
            msg[p..p + 2].copy_from_slice(&group.to_be_bytes());
            msg[p + 2..p + 4].copy_from_slice(&1u16.to_be_bytes());
            msg[p + 4] = 0xAA;
            p += 5;
        }
        let body_len = p - 4;
        msg[1] = (body_len >> 16) as u8;
        msg[2] = (body_len >> 8) as u8;
        msg[3] = (body_len & 0xff) as u8;
        assert_eq!(
            parse_client_hello(&msg[..p]).err(),
            Some(TlsError::DecodeError)
        );
    }

    fn build_ch_with_groups_and_shares(
        groups: &[u16],
        shares: &[(u16, &[u8])],
        out: &mut [u8],
    ) -> usize {
        out[0] = 0x01;
        let mut p = 4;
        out[p..p + 2].copy_from_slice(&[0x03, 0x03]);
        p += 34; // legacy_version + 32 B random
        out[p] = 0; // session_id_len
        p += 1;
        out[p..p + 4].copy_from_slice(&[0x00, 0x02, 0x13, 0x01]);
        p += 4;
        out[p..p + 2].copy_from_slice(&[0x01, 0x00]);
        p += 2;
        let ext_len_pos = p;
        p += 2;
        let ext_start = p;
        // supported_versions
        out[p..p + 7].copy_from_slice(&[0x00, 0x2b, 0x00, 0x03, 0x02, 0x03, 0x04]);
        p += 7;
        // supported_groups
        let sg_list_len = groups.len() * 2;
        out[p..p + 2].copy_from_slice(&EXT_SUPPORTED_GROUPS.to_be_bytes());
        out[p + 2..p + 4].copy_from_slice(&((2 + sg_list_len) as u16).to_be_bytes());
        out[p + 4..p + 6].copy_from_slice(&(sg_list_len as u16).to_be_bytes());
        p += 6;
        for &g in groups {
            out[p..p + 2].copy_from_slice(&g.to_be_bytes());
            p += 2;
        }
        // key_share
        let ks_entries_len: usize = shares.iter().map(|(_, b)| 4 + b.len()).sum();
        out[p..p + 2].copy_from_slice(&EXT_KEY_SHARE.to_be_bytes());
        out[p + 2..p + 4].copy_from_slice(&((2 + ks_entries_len) as u16).to_be_bytes());
        out[p + 4..p + 6].copy_from_slice(&(ks_entries_len as u16).to_be_bytes());
        p += 6;
        for &(g, bytes) in shares {
            out[p..p + 2].copy_from_slice(&g.to_be_bytes());
            out[p + 2..p + 4].copy_from_slice(&(bytes.len() as u16).to_be_bytes());
            p += 4;
            out[p..p + bytes.len()].copy_from_slice(bytes);
            p += bytes.len();
        }
        let exts_len = p - ext_start;
        out[ext_len_pos..ext_len_pos + 2].copy_from_slice(&(exts_len as u16).to_be_bytes());
        let body_len = p - 4;
        out[1] = (body_len >> 16) as u8;
        out[2] = (body_len >> 8) as u8;
        out[3] = (body_len & 0xff) as u8;
        p
    }

    #[test]
    fn x25519mlkem768_share_range_and_validation() {
        let mut buf = [0u8; 3072];
        let mut share = [0u8; X25519MLKEM768_CLIENT_SHARE_LEN];
        share[0] = 0x11;
        share[1183] = 0x22;
        share[1184] = 0x33;
        share[1215] = 0x44;
        let x25519_pk = [0x77u8; 32];

        // 1. Valid X25519 + X25519MLKEM768 (X25519 listed FIRST in supported_groups).
        let n = build_ch_with_groups_and_shares(
            &[GROUP_X25519, GROUP_X25519MLKEM768],
            &[(GROUP_X25519MLKEM768, &share), (GROUP_X25519, &x25519_pk)],
            &mut buf,
        );
        let parsed = parse_client_hello(&buf[..n]).expect("valid PQ ClientHello");
        assert!(parsed.has_supported_x25519);
        assert!(parsed.supports_x25519mlkem768);
        assert_eq!(parsed.key_share_count, 2);
        assert_eq!(parsed.x25519_key_share, Some(x25519_pk.as_slice()));
        let (off, len) = parsed
            .x25519mlkem768_share_range
            .expect("PQ share range must be present");
        assert_eq!(len, X25519MLKEM768_CLIENT_SHARE_LEN);
        assert_eq!(&buf[off..off + len], &share[..]);

        // 2. Non-standard lengths (1215 B / 1217 B / 31 B) are preserved by the parser so
        //    unselected groups never cause spurious ClientHello rejection (Neon #18 MED-1);
        //    exact length is enforced only on the selected group in `process_client_hello`.
        let n_short = build_ch_with_groups_and_shares(
            &[GROUP_X25519MLKEM768],
            &[(GROUP_X25519MLKEM768, &share[..1215])],
            &mut buf,
        );
        let parsed_short = parse_client_hello(&buf[..n_short]).expect("parser defers length check");
        assert_eq!(parsed_short.key_share_count, 1);
        assert_eq!(parsed_short.x25519mlkem768_share_range.map(|(_, l)| l), Some(1215));

        let long_share = [0x55u8; 1217];
        let n_long = build_ch_with_groups_and_shares(
            &[GROUP_X25519MLKEM768],
            &[(GROUP_X25519MLKEM768, &long_share)],
            &mut buf,
        );
        let parsed_long = parse_client_hello(&buf[..n_long]).expect("parser defers length check");
        assert_eq!(parsed_long.key_share_count, 1);
        assert_eq!(parsed_long.x25519mlkem768_share_range.map(|(_, l)| l), Some(1217));

        // 3. Duplicate 0x11EC entry -> IllegalParameter.
        let n_dup = build_ch_with_groups_and_shares(
            &[GROUP_X25519MLKEM768],
            &[(GROUP_X25519MLKEM768, &share), (GROUP_X25519MLKEM768, &share)],
            &mut buf,
        );
        assert_eq!(
            parse_client_hello(&buf[..n_dup]).err(),
            Some(TlsError::IllegalParameter)
        );
    }
}
