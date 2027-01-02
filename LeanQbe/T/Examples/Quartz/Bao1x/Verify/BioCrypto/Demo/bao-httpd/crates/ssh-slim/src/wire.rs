//! SSH-2 Binary Packet Protocol (RFC 4251, RFC 4253, RFC 5647 `aes128-gcm@openssh.com`,
//! and OpenSSH `kex-strict` Terrapin CVE-2023-48795 defense).
//!
//! Zero-heap, zero-panic, `#![no_std]`, `#![forbid(unsafe_code)]`.

use bao_traits::SymCrypto;
use zeroize::Zeroize;

/// Maximum SSH packet length (`packet_length` field) accepted on RX.
///
/// Sized at `4_608` bytes so Phase 2 hybrid post-quantum `ssh-mldsa44-ed25519`
/// `SSH_MSG_USERAUTH_REQUEST` packets (`~4_000 + user.len()`) fit cleanly without resizing.
pub const MAX_SSH_PACKET: usize = 4_608;

/// Maximum RFC 4253 §4.2 version identification string length (including `\r\n`).
pub const MAX_BANNER_LEN: usize = 255;

/// Hard packet confidentiality limit per AES-128-GCM key (`2^28`, well below `2^32`).
pub const MAX_GCM_PACKETS_PER_KEY: u64 = 1u64 << 28;

// SSH-2 Transport / Auth / Connection message numbers (RFC 4250-4254, RFC 5656).
pub const SSH_MSG_DISCONNECT: u8 = 1;
pub const SSH_MSG_IGNORE: u8 = 2;
pub const SSH_MSG_UNIMPLEMENTED: u8 = 3;
pub const SSH_MSG_DEBUG: u8 = 4;
pub const SSH_MSG_SERVICE_REQUEST: u8 = 5;
pub const SSH_MSG_SERVICE_ACCEPT: u8 = 6;
pub const SSH_MSG_EXT_INFO: u8 = 7;
pub const SSH_MSG_KEXINIT: u8 = 20;
pub const SSH_MSG_NEWKEYS: u8 = 21;
pub const SSH_MSG_KEX_ECDH_INIT: u8 = 30;
pub const SSH_MSG_KEX_ECDH_REPLY: u8 = 31;
pub const SSH_MSG_USERAUTH_REQUEST: u8 = 50;
pub const SSH_MSG_USERAUTH_FAILURE: u8 = 51;
pub const SSH_MSG_USERAUTH_SUCCESS: u8 = 52;
pub const SSH_MSG_USERAUTH_BANNER: u8 = 53;
pub const SSH_MSG_USERAUTH_PK_OK: u8 = 60;
pub const SSH_MSG_GLOBAL_REQUEST: u8 = 80;
pub const SSH_MSG_REQUEST_SUCCESS: u8 = 81;
pub const SSH_MSG_REQUEST_FAILURE: u8 = 82;
pub const SSH_MSG_CHANNEL_OPEN: u8 = 90;
pub const SSH_MSG_CHANNEL_OPEN_CONFIRMATION: u8 = 91;
pub const SSH_MSG_CHANNEL_OPEN_FAILURE: u8 = 92;
pub const SSH_MSG_CHANNEL_WINDOW_ADJUST: u8 = 93;
pub const SSH_MSG_CHANNEL_DATA: u8 = 94;
pub const SSH_MSG_CHANNEL_EXTENDED_DATA: u8 = 95;
pub const SSH_MSG_CHANNEL_EOF: u8 = 96;
pub const SSH_MSG_CHANNEL_CLOSE: u8 = 97;
pub const SSH_MSG_CHANNEL_REQUEST: u8 = 98;
pub const SSH_MSG_CHANNEL_SUCCESS: u8 = 99;
pub const SSH_MSG_CHANNEL_FAILURE: u8 = 100;

// SSH_MSG_DISCONNECT reason codes (RFC 4253 §11.1).
pub const SSH_DISCONNECT_PROTOCOL_ERROR: u32 = 2;
pub const SSH_DISCONNECT_KEY_EXCHANGE_FAILED: u32 = 3;
pub const SSH_DISCONNECT_MAC_ERROR: u32 = 5;
pub const SSH_DISCONNECT_SERVICE_NOT_AVAILABLE: u32 = 7;
pub const SSH_DISCONNECT_PROTOCOL_VERSION_NOT_SUPPORTED: u32 = 8;
pub const SSH_DISCONNECT_BY_APPLICATION: u32 = 11;
pub const SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE: u32 = 14;

// SSH_MSG_CHANNEL_OPEN_FAILURE reason codes (RFC 4254 §5.1).
pub const SSH_OPEN_ADMINISTRATIVELY_PROHIBITED: u32 = 1;
pub const SSH_OPEN_UNKNOWN_CHANNEL_TYPE: u32 = 3;

/// Wire-level framing and serialization errors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WireError {
    Truncated,
    TrailingBytes,
    BufferTooSmall,
    PacketTooLarge,
    InvalidAlignment,
    InvalidPadding,
    BadMac,
    NonceExhausted,
    CryptoFault,
}

/// Zero-panic cursor for parsing SSH-2 binary wire payloads.
pub struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    #[inline]
    pub const fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    #[inline]
    pub const fn pos(&self) -> usize {
        self.pos
    }

    #[inline]
    pub const fn remaining(&self) -> usize {
        self.buf.len() - self.pos
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.pos == self.buf.len()
    }

    #[inline]
    pub fn read_u8(&mut self) -> Result<u8, WireError> {
        if self.pos >= self.buf.len() {
            return Err(WireError::Truncated);
        }
        let b = self.buf[self.pos];
        self.pos += 1;
        Ok(b)
    }

    #[inline]
    pub fn read_bool(&mut self) -> Result<bool, WireError> {
        Ok(self.read_u8()? != 0)
    }

    #[inline]
    pub fn read_u32(&mut self) -> Result<u32, WireError> {
        let s = self.read_bytes(4)?;
        Ok(u32::from_be_bytes([s[0], s[1], s[2], s[3]]))
    }

    #[inline]
    pub fn read_bytes(&mut self, len: usize) -> Result<&'a [u8], WireError> {
        let end = self.pos.checked_add(len).ok_or(WireError::Truncated)?;
        if end > self.buf.len() {
            return Err(WireError::Truncated);
        }
        let out = &self.buf[self.pos..end];
        self.pos = end;
        Ok(out)
    }

    #[inline]
    pub fn read_string(&mut self) -> Result<&'a [u8], WireError> {
        let len = self.read_u32()? as usize;
        self.read_bytes(len)
    }

    #[inline]
    pub fn expect_eof(&self) -> Result<(), WireError> {
        if self.pos == self.buf.len() {
            Ok(())
        } else {
            Err(WireError::TrailingBytes)
        }
    }
}

/// Zero-panic cursor for serializing SSH-2 binary wire payloads into a fixed buffer.
pub struct Writer<'a> {
    buf: &'a mut [u8],
    pos: usize,
}

impl<'a> Writer<'a> {
    #[inline]
    pub fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.pos
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.pos == 0
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.buf[..self.pos]
    }

    #[inline]
    pub fn write_u8(&mut self, v: u8) -> Result<(), WireError> {
        if self.pos >= self.buf.len() {
            return Err(WireError::BufferTooSmall);
        }
        self.buf[self.pos] = v;
        self.pos += 1;
        Ok(())
    }

    #[inline]
    pub fn write_bool(&mut self, v: bool) -> Result<(), WireError> {
        self.write_u8(u8::from(v))
    }

    #[inline]
    pub fn write_u32(&mut self, v: u32) -> Result<(), WireError> {
        self.write_raw(&v.to_be_bytes())
    }

    #[inline]
    pub fn write_raw(&mut self, data: &[u8]) -> Result<(), WireError> {
        let end = self
            .pos
            .checked_add(data.len())
            .ok_or(WireError::BufferTooSmall)?;
        if end > self.buf.len() {
            return Err(WireError::BufferTooSmall);
        }
        self.buf[self.pos..end].copy_from_slice(data);
        self.pos = end;
        Ok(())
    }

    #[inline]
    pub fn write_string(&mut self, data: &[u8]) -> Result<(), WireError> {
        let len = u32::try_from(data.len()).map_err(|_| WireError::BufferTooSmall)?;
        self.write_u32(len)?;
        self.write_raw(data)
    }

    /// Encode an unsigned big-endian integer as an RFC 4251 §5 SSH `mpint`.
    ///
    /// - Strips leading `0x00` bytes.
    /// - Zero encodes as a 0-length string (`00 00 00 00`).
    /// - Prepends `0x00` if the MSB (`0x80`) of the first non-zero byte is set.
    #[inline(never)]
    pub fn write_mpint(&mut self, be_unsigned: &[u8]) -> Result<(), WireError> {
        let mut start = 0usize;
        while start < be_unsigned.len() && be_unsigned[start] == 0 {
            start += 1;
        }
        let trimmed = &be_unsigned[start..];
        if trimmed.is_empty() {
            return self.write_u32(0);
        }
        let need_zero = (trimmed[0] & 0x80) != 0;
        let len = trimmed.len() + usize::from(need_zero);
        let len_u32 = u32::try_from(len).map_err(|_| WireError::BufferTooSmall)?;
        self.write_u32(len_u32)?;
        if need_zero {
            self.write_u8(0x00)?;
        }
        self.write_raw(trimmed)
    }
}

/// RFC 5647 / OpenSSH `aes128-gcm@openssh.com` per-direction AEAD state.
///
/// Zeroizes key, IV, and packet counter on `Drop`.
pub struct AesGcmCipher {
    pub(crate) key: [u8; 16],
    pub(crate) iv: [u8; 12],
    packets: u64,
}

impl AesGcmCipher {
    #[inline]
    pub const fn new(key: [u8; 16], iv: [u8; 12]) -> Self {
        Self {
            key,
            iv,
            packets: 0,
        }
    }

    /// Increment RFC 5647 §7.1 64-bit big-endian invocation counter in `iv[4..12]`.
    #[inline]
    fn increment_iv(&mut self) -> Result<(), WireError> {
        if self.packets >= MAX_GCM_PACKETS_PER_KEY {
            return Err(WireError::NonceExhausted);
        }
        self.packets += 1;
        let ctr = u64::from_be_bytes([
            self.iv[4], self.iv[5], self.iv[6], self.iv[7], self.iv[8], self.iv[9], self.iv[10],
            self.iv[11],
        ]);
        let next = ctr.wrapping_add(1).to_be_bytes();
        self.iv[4..12].copy_from_slice(&next);
        Ok(())
    }
}

impl Drop for AesGcmCipher {
    fn drop(&mut self) {
        self.key.zeroize();
        self.iv.zeroize();
        self.packets.zeroize();
    }
}

/// Compute the exact encoded wire length for `payload_len` bytes under cleartext or AES-128-GCM.
#[inline]
pub const fn encoded_packet_len(payload_len: usize, encrypted: bool) -> usize {
    if encrypted {
        // aes128-gcm@openssh.com: packet_length = 1 + payload_len + pad_len (multiple of 16, pad >= 4)
        // wire = 4 (unencrypted length / AAD) + packet_length + 16 (GCM tag)
        let rem = (1 + payload_len) % 16;
        let mut pad = if rem == 0 { 16 } else { 16 - rem };
        if pad < 4 {
            pad += 16;
        }
        4 + 1 + payload_len + pad + 16
    } else {
        // Cleartext (RFC 4253 §6): 4 + 1 + payload_len + pad_len (multiple of 8, pad >= 4)
        let rem = (4 + 1 + payload_len) % 8;
        let mut pad = if rem == 0 { 8 } else { 8 - rem };
        if pad < 4 {
            pad += 8;
        }
        4 + 1 + payload_len + pad
    }
}

/// Frame (and optionally encrypt with `aes128-gcm@openssh.com`) an SSH packet into `out`.
///
/// Returns total wire bytes written to `out`.
#[inline(never)]
pub fn encode_packet<C: SymCrypto + ?Sized>(
    payload: &[u8],
    cipher: Option<&mut AesGcmCipher>,
    sym: &mut C,
    out: &mut [u8],
) -> Result<usize, WireError> {
    if payload.is_empty() {
        return Err(WireError::InvalidPadding);
    }

    match cipher {
        None => {
            let rem = (4 + 1 + payload.len()) % 8;
            let mut pad_len = if rem == 0 { 8 } else { 8 - rem };
            if pad_len < 4 {
                pad_len += 8;
            }
            let packet_len = 1 + payload.len() + pad_len;
            if packet_len > MAX_SSH_PACKET {
                return Err(WireError::PacketTooLarge);
            }
            let total = 4 + packet_len;
            if out.len() < total {
                return Err(WireError::BufferTooSmall);
            }
            out[0..4].copy_from_slice(&(packet_len as u32).to_be_bytes());
            out[4] = pad_len as u8;
            let payload_end = 5 + payload.len();
            out[5..payload_end].copy_from_slice(payload);
            sym.fill_random(&mut out[payload_end..total])
                .map_err(|_| WireError::CryptoFault)?;
            Ok(total)
        }
        Some(c) => {
            if c.packets >= MAX_GCM_PACKETS_PER_KEY {
                return Err(WireError::NonceExhausted);
            }
            let rem = (1 + payload.len()) % 16;
            let mut pad_len = if rem == 0 { 16 } else { 16 - rem };
            if pad_len < 4 {
                pad_len += 16;
            }
            let packet_len = 1 + payload.len() + pad_len;
            if packet_len > MAX_SSH_PACKET {
                return Err(WireError::PacketTooLarge);
            }
            let body_end = 4 + packet_len;
            let total = body_end + 16;
            if out.len() < total {
                return Err(WireError::BufferTooSmall);
            }
            let aad = (packet_len as u32).to_be_bytes();
            out[0..4].copy_from_slice(&aad);
            out[4] = pad_len as u8;
            let payload_end = 5 + payload.len();
            out[5..payload_end].copy_from_slice(payload);
            sym.fill_random(&mut out[payload_end..body_end])
                .map_err(|_| WireError::CryptoFault)?;

            let tag = sym
                .aes128_gcm_encrypt_in_place(&c.key, &c.iv, &aad, &mut out[4..body_end])
                .map_err(|_| WireError::CryptoFault)?;
            c.increment_iv()?;
            out[body_end..total].copy_from_slice(&tag);
            Ok(total)
        }
    }
}

/// Decoded SSH packet slice coordinates within an RX buffer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedPacket {
    pub payload_start: usize,
    pub payload_end: usize,
    pub consumed: usize,
}

/// Attempt to decode (and decrypt in-place if `cipher` is `Some`) the next SSH packet in `buf[..filled]`.
///
/// Returns `Ok(None)` when more bytes are needed from the transport.
#[inline(never)]
pub fn decode_packet_in_place<C: SymCrypto + ?Sized>(
    buf: &mut [u8],
    filled: usize,
    cipher: Option<&mut AesGcmCipher>,
    sym: &C,
) -> Result<Option<DecodedPacket>, WireError> {
    if filled > buf.len() {
        return Err(WireError::BufferTooSmall);
    }
    if filled < 4 {
        return Ok(None);
    }
    let aad = [buf[0], buf[1], buf[2], buf[3]];
    let packet_len = u32::from_be_bytes(aad) as usize;
    if packet_len > MAX_SSH_PACKET {
        return Err(WireError::PacketTooLarge);
    }

    match cipher {
        None => {
            if packet_len < 12 || ((4 + packet_len) & 7) != 0 {
                return Err(WireError::InvalidAlignment);
            }
            let total = 4 + packet_len;
            if filled < total {
                return Ok(None);
            }
            let pad_len = buf[4] as usize;
            if pad_len < 4 || 1 + pad_len >= packet_len {
                return Err(WireError::InvalidPadding);
            }
            Ok(Some(DecodedPacket {
                payload_start: 5,
                payload_end: 4 + packet_len - pad_len,
                consumed: total,
            }))
        }
        Some(c) => {
            if packet_len < 16 || (packet_len & 15) != 0 {
                return Err(WireError::InvalidAlignment);
            }
            let body_end = 4 + packet_len;
            let total = body_end + 16;
            if filled < total {
                return Ok(None);
            }
            if c.packets >= MAX_GCM_PACKETS_PER_KEY {
                return Err(WireError::NonceExhausted);
            }
            let mut tag = [0u8; 16];
            tag.copy_from_slice(&buf[body_end..total]);
            sym.aes128_gcm_decrypt_in_place(&c.key, &c.iv, &aad, &mut buf[4..body_end], &tag)
                .map_err(|_| WireError::BadMac)?;
            c.increment_iv()?;
            let pad_len = buf[4] as usize;
            if pad_len < 4 || 1 + pad_len >= packet_len {
                return Err(WireError::InvalidPadding);
            }
            Ok(Some(DecodedPacket {
                payload_start: 5,
                payload_end: 4 + packet_len - pad_len,
                consumed: total,
            }))
        }
    }
}

/// Returns `true` iff `needle` appears as an exact comma-separated entry in an RFC 4251 `name-list`.
#[inline]
pub fn namelist_contains(list: &[u8], needle: &[u8]) -> bool {
    if list.is_empty() || needle.is_empty() {
        return false;
    }
    list.split(|&b| b == b',').any(|item| item == needle)
}

/// Returns the first comma-separated entry in an RFC 4251 `name-list` (or `b""` if empty).
#[inline]
pub fn namelist_first(list: &[u8]) -> &[u8] {
    list.split(|&b| b == b',').next().unwrap_or(b"")
}

/// Negotiate an algorithm using RFC 4253 §7.1 client-preference order:
/// returns the first algorithm in `client_list` that is present in `server_supported`.
pub fn namelist_negotiate<'a>(
    client_list: &[u8],
    server_supported: &[&'a [u8]],
) -> Option<&'a [u8]> {
    if client_list.is_empty() {
        return None;
    }
    for entry in client_list.split(|&b| b == b',') {
        for &srv in server_supported {
            if entry == srv {
                return Some(srv);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use bao1x_zkne_sym::{Aes128CtrDrbg, ZkneSymCrypto};

    fn test_sym() -> ZkneSymCrypto<Aes128CtrDrbg> {
        ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x42u8; 64]))
    }

    #[test]
    fn mpint_rfc4251_examples() {
        let mut buf = [0u8; 32];
        // 0 -> 00 00 00 00
        let mut w = Writer::new(&mut buf);
        w.write_mpint(&[0, 0, 0]).unwrap();
        assert_eq!(w.as_slice(), &[0, 0, 0, 0]);

        // 0x09a378f9... -> no leading zero needed
        let mut w = Writer::new(&mut buf);
        w.write_mpint(&[0x00, 0x09, 0xa3]).unwrap();
        assert_eq!(w.as_slice(), &[0, 0, 0, 2, 0x09, 0xa3]);

        // 0x80 -> prepend 0x00
        let mut w = Writer::new(&mut buf);
        w.write_mpint(&[0x00, 0x80]).unwrap();
        assert_eq!(w.as_slice(), &[0, 0, 0, 2, 0x00, 0x80]);
    }

    #[test]
    fn cleartext_and_gcm_roundtrip_and_iv_increment() {
        let mut sym = test_sym();
        let mut wire = [0u8; 256];

        // Cleartext roundtrip
        let n = encode_packet(b"\x15", None, &mut sym, &mut wire).unwrap();
        assert_eq!(n % 8, 0);
        assert_eq!(n, encoded_packet_len(1, false));
        let dec = decode_packet_in_place(&mut wire, n, None, &sym)
            .unwrap()
            .unwrap();
        assert_eq!(&wire[dec.payload_start..dec.payload_end], b"\x15");
        assert_eq!(dec.consumed, n);

        // AES-128-GCM roundtrip across multiple packets (verifying RFC 5647 IV increment)
        let key = [0x11u8; 16];
        let iv = [0x01, 0x02, 0x03, 0x04, 0, 0, 0, 0, 0, 0, 0, 0xFE];
        let mut tx = AesGcmCipher::new(key, iv);
        let mut rx = AesGcmCipher::new(key, iv);

        for msg in [b"hello world".as_slice(), b"second packet!", b"wrap counter"] {
            let n = encode_packet(msg, Some(&mut tx), &mut sym, &mut wire).unwrap();
            assert_eq!(n, encoded_packet_len(msg.len(), true));
            let pkt_len = u32::from_be_bytes([wire[0], wire[1], wire[2], wire[3]]) as usize;
            assert_eq!(pkt_len % 16, 0);
            let dec = decode_packet_in_place(&mut wire, n, Some(&mut rx), &sym)
                .unwrap()
                .unwrap();
            assert_eq!(&wire[dec.payload_start..dec.payload_end], msg);
            assert_eq!(dec.consumed, n);
        }
        // Check IV fixed prefix untouched and counter wrapped 0xFE -> 0x101
        assert_eq!(&tx.iv[0..4], &[0x01, 0x02, 0x03, 0x04]);
        assert_eq!(&tx.iv[4..12], &0x101u64.to_be_bytes());
        assert_eq!(tx.iv, rx.iv);

        // Tampering with AAD (packet_length) or ciphertext MUST fail with BadMac
        let n = encode_packet(b"secret", Some(&mut tx), &mut sym, &mut wire).unwrap();
        wire[4] ^= 0x01;
        assert_eq!(
            decode_packet_in_place(&mut wire, n, Some(&mut rx), &sym),
            Err(WireError::BadMac)
        );
    }

    #[test]
    fn namelist_negotiation_respects_client_order() {
        let client = b"curve25519-sha256@libssh.org,curve25519-sha256,kex-strict-c-v00@openssh.com";
        let server = [
            b"curve25519-sha256".as_slice(),
            b"curve25519-sha256@libssh.org".as_slice(),
        ];
        assert_eq!(
            namelist_negotiate(client, &server),
            Some(b"curve25519-sha256@libssh.org".as_slice())
        );
        assert!(namelist_contains(client, b"kex-strict-c-v00@openssh.com"));
        assert!(!namelist_contains(client, b"kex-strict"));
    }

    #[test]
    fn decode_rejects_filled_exceeding_buf_len() {
        let sym = test_sym();
        let mut buf = [0u8; 16];
        assert_eq!(
            decode_packet_in_place(&mut buf, 17, None, &sym),
            Err(WireError::BufferTooSmall)
        );
    }
}
