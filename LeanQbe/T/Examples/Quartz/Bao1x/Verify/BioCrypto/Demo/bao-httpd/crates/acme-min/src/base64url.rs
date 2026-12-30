//! Base64url and PEM standard Base64 codecs.
//!
//! **Security note (`PRO-14` INFO-1):** These helpers are **not constant-time**
//! (table lookup / value-dependent branches) and must only be used on public data
//! (JWK public coordinates, JWS headers/payloads, ECDSA signatures, public X.509
//! certificates), never on private keys or secrets.

use alloc::string::String;
use alloc::vec::Vec;

const URL_ALPHABET: &[u8; 64] =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Base64Error {
    InvalidLength,
    InvalidByte,
    NonZeroTrailingBits,
    InvalidPadding,
}

/// Encode bytes as RFC 4648 base64url without padding.
pub fn encode_url(input: &[u8]) -> String {
    let cap = (input.len() / 3).saturating_mul(4).saturating_add(4);
    let mut out = Vec::with_capacity(cap);
    encode_url_into(input, &mut out);
    // `URL_ALPHABET` contains strictly ASCII bytes, so `from_utf8` always succeeds
    // in-place with zero reallocation and zero `unsafe`.
    String::from_utf8(out).unwrap_or_default()
}

/// Append RFC 4648 base64url (no padding) encoding of `input` into `out`.
pub fn encode_url_into(input: &[u8], out: &mut Vec<u8>) {
    let mut i = 0;
    while i + 3 <= input.len() {
        let n = ((input[i] as u32) << 16) | ((input[i + 1] as u32) << 8) | (input[i + 2] as u32);
        out.push(URL_ALPHABET[((n >> 18) & 0x3f) as usize]);
        out.push(URL_ALPHABET[((n >> 12) & 0x3f) as usize]);
        out.push(URL_ALPHABET[((n >> 6) & 0x3f) as usize]);
        out.push(URL_ALPHABET[(n & 0x3f) as usize]);
        i += 3;
    }
    match input.len() - i {
        1 => {
            let n = (input[i] as u32) << 16;
            out.push(URL_ALPHABET[((n >> 18) & 0x3f) as usize]);
            out.push(URL_ALPHABET[((n >> 12) & 0x3f) as usize]);
        }
        2 => {
            let n = ((input[i] as u32) << 16) | ((input[i + 1] as u32) << 8);
            out.push(URL_ALPHABET[((n >> 18) & 0x3f) as usize]);
            out.push(URL_ALPHABET[((n >> 12) & 0x3f) as usize]);
            out.push(URL_ALPHABET[((n >> 6) & 0x3f) as usize]);
        }
        _ => {}
    }
}

#[inline]
fn decode_b64_val(b: u8, c62: u8, c63: u8) -> Option<u8> {
    match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        _ if b == c62 => Some(62),
        _ if b == c63 => Some(63),
        _ => None,
    }
}

#[inline]
fn decode_url_val(b: u8) -> Option<u8> {
    decode_b64_val(b, b'-', b'_')
}

#[inline]
fn decode_std_val(b: u8) -> Option<u8> {
    decode_b64_val(b, b'+', b'/')
}

/// Strict RFC 4648 base64url decode (no padding).
pub fn decode_url(input: &[u8]) -> Result<Vec<u8>, Base64Error> {
    if input.len() % 4 == 1 {
        return Err(Base64Error::InvalidLength);
    }
    let mut out = Vec::with_capacity((input.len() / 4).saturating_mul(3));
    let mut i = 0;
    while i + 4 <= input.len() {
        let a = decode_url_val(input[i]).ok_or(Base64Error::InvalidByte)?;
        let b = decode_url_val(input[i + 1]).ok_or(Base64Error::InvalidByte)?;
        let c = decode_url_val(input[i + 2]).ok_or(Base64Error::InvalidByte)?;
        let d = decode_url_val(input[i + 3]).ok_or(Base64Error::InvalidByte)?;
        let n = ((a as u32) << 18) | ((b as u32) << 12) | ((c as u32) << 6) | (d as u32);
        out.push((n >> 16) as u8);
        out.push((n >> 8) as u8);
        out.push(n as u8);
        i += 4;
    }
    match input.len() - i {
        0 => {}
        2 => {
            let a = decode_url_val(input[i]).ok_or(Base64Error::InvalidByte)?;
            let b = decode_url_val(input[i + 1]).ok_or(Base64Error::InvalidByte)?;
            if (b & 0x0f) != 0 {
                return Err(Base64Error::NonZeroTrailingBits);
            }
            out.push((a << 2) | (b >> 4));
        }
        3 => {
            let a = decode_url_val(input[i]).ok_or(Base64Error::InvalidByte)?;
            let b = decode_url_val(input[i + 1]).ok_or(Base64Error::InvalidByte)?;
            let c = decode_url_val(input[i + 2]).ok_or(Base64Error::InvalidByte)?;
            if (c & 0x03) != 0 {
                return Err(Base64Error::NonZeroTrailingBits);
            }
            out.push((a << 2) | (b >> 4));
            out.push((b << 4) | (c >> 2));
        }
        _ => return Err(Base64Error::InvalidLength),
    }
    Ok(out)
}

/// Decode standard base64 PEM body (ignoring ASCII whitespace, requiring canonical `=` padding
/// and zero trailing bits per RFC 7468 / BoringSSL `EVP_DecodeFinal`).
pub fn decode_std_pem(input: &[u8]) -> Result<Vec<u8>, Base64Error> {
    let mut out = Vec::new();
    out.try_reserve_exact((input.len() / 4).saturating_mul(3))
        .map_err(|_| Base64Error::InvalidLength)?;
    let mut quad = [0u8; 4];
    let mut qlen = 0usize;
    let mut saw_pad = false;

    for &b in input {
        if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
            continue;
        }
        if b == b'=' {
            saw_pad = true;
            if qlen < 4 {
                quad[qlen] = b'=';
                qlen += 1;
            } else {
                return Err(Base64Error::InvalidPadding);
            }
        } else {
            if saw_pad {
                return Err(Base64Error::InvalidPadding);
            }
            if decode_std_val(b).is_none() {
                return Err(Base64Error::InvalidByte);
            }
            quad[qlen] = b;
            qlen += 1;
        }

        if qlen == 4 {
            decode_std_quad(&quad, &mut out)?;
            qlen = 0;
        }
    }

    if qlen != 0 {
        return Err(Base64Error::InvalidLength);
    }

    Ok(out)
}

fn decode_std_quad(quad: &[u8; 4], out: &mut Vec<u8>) -> Result<(), Base64Error> {
    let a = decode_std_val(quad[0]).ok_or(Base64Error::InvalidPadding)?;
    let b = decode_std_val(quad[1]).ok_or(Base64Error::InvalidPadding)?;
    match (quad[2], quad[3]) {
        (b'=', b'=') => {
            if (b & 0x0f) != 0 {
                return Err(Base64Error::NonZeroTrailingBits);
            }
            out.push((a << 2) | (b >> 4));
            Ok(())
        }
        (b'=', _) => Err(Base64Error::InvalidPadding),
        (c_byte, b'=') => {
            let c = decode_std_val(c_byte).ok_or(Base64Error::InvalidByte)?;
            if (c & 0x03) != 0 {
                return Err(Base64Error::NonZeroTrailingBits);
            }
            out.push((a << 2) | (b >> 4));
            out.push((b << 4) | (c >> 2));
            Ok(())
        }
        (c_byte, d_byte) => {
            let c = decode_std_val(c_byte).ok_or(Base64Error::InvalidByte)?;
            let d = decode_std_val(d_byte).ok_or(Base64Error::InvalidByte)?;
            let n = ((a as u32) << 18) | ((b as u32) << 12) | ((c as u32) << 6) | (d as u32);
            out.push((n >> 16) as u8);
            out.push((n >> 8) as u8);
            out.push(n as u8);
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_base64url() {
        for len in 0..64 {
            let data: Vec<u8> = (0..len).map(|i| (i * 37 + 13) as u8).collect();
            let enc = encode_url(&data);
            assert!(!enc.contains('='));
            assert!(!enc.contains('+'));
            assert!(!enc.contains('/'));
            let dec = decode_url(enc.as_bytes()).unwrap();
            assert_eq!(dec, data);
        }
    }

    #[test]
    fn decode_pem_with_newlines() {
        let dec = decode_std_pem(b"SGVs\r\nbG8s\nIHdv\ncmxkIQ==\n").unwrap();
        assert_eq!(dec, b"Hello, world!");
    }
}
