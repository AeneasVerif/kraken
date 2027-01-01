use alloc::string::String;
use alloc::vec::Vec;

use crate::base64url::encode_url;
use crate::der::{DerError, validate_p256_pubkey_sec1};
use crate::json::push_json_string;

pub(crate) fn is_valid_b64url_token(s: &str, max_len: usize) -> bool {
    !s.is_empty()
        && s.len() <= max_len
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

fn validate_b64url_token(s: &str, max_len: usize) -> Result<(), DerError> {
    if is_valid_b64url_token(s, max_len) {
        Ok(())
    } else {
        Err(DerError::InvalidLength)
    }
}

/// Validate an ACME challenge token per RFC 8555 Section 8.3 (non-empty base64url, <= 128 bytes).
pub fn validate_acme_token(token: &str) -> Result<(), DerError> {
    validate_b64url_token(token, 128)
}

/// RFC 7638 canonical JSON JWK for an uncompressed SEC1 P-256 public key.
/// Keys are in exact lexicographical order with no whitespace.
pub fn canonical_jwk_p256(pubkey_sec1: &[u8; 65]) -> Result<String, DerError> {
    validate_p256_pubkey_sec1(pubkey_sec1)?;
    let x = encode_url(&pubkey_sec1[1..33]);
    let y = encode_url(&pubkey_sec1[33..65]);
    let mut out = String::with_capacity(140);
    out.push_str("{\"crv\":\"P-256\",\"kty\":\"EC\",\"x\":\"");
    out.push_str(&x);
    out.push_str("\",\"y\":\"");
    out.push_str(&y);
    out.push_str("\"}");
    Ok(out)
}

/// Compute RFC 7638 base64url(SHA-256(canonical_jwk)) thumbprint for a P-256 public key.
pub fn jwk_thumbprint_p256<H>(pubkey_sec1: &[u8; 65], sha256: H) -> Result<String, DerError>
where
    H: FnOnce(&[u8]) -> [u8; 32],
{
    let jwk = canonical_jwk_p256(pubkey_sec1)?;
    let digest = sha256(jwk.as_bytes());
    Ok(encode_url(&digest))
}

/// RFC 8555 Section 8.1 key authorization (`<token>.<thumbprint>`).
pub fn key_authorization(token: &str, thumbprint: &str) -> String {
    let mut out = String::with_capacity(token.len() + 1 + thumbprint.len());
    out.push_str(token);
    out.push('.');
    out.push_str(thumbprint);
    out
}

/// JWS header key selector (JWK for `/new-acct`, `kid` for all authenticated ACME calls).
#[derive(Debug, Clone, Copy)]
pub enum JwsAuth<'a> {
    Jwk(&'a [u8; 65]),
    Kid(&'a str),
}

/// Prepared ES256 JWS awaiting an asynchronous ECDSA P-256 signature over `digest`.
#[derive(Debug, Clone)]
pub struct PendingJws {
    protected_b64: String,
    payload_b64: String,
    digest: [u8; 32],
}

impl PendingJws {
    /// Prepare a Flattened JWS JSON payload (RFC 7515 / RFC 8555 Section 6.2) for signing.
    ///
    /// Pass `payload = b""` for RFC 8555 POST-as-GET requests.
    pub fn prepare<H>(
        auth: JwsAuth<'_>,
        nonce: &str,
        url: &str,
        payload: &[u8],
        sha256: H,
    ) -> Result<Self, DerError>
    where
        H: FnOnce(&[u8]) -> [u8; 32],
    {
        validate_b64url_token(nonce, 256)?;
        if url.is_empty() {
            return Err(DerError::InvalidLength);
        }
        let mut protected = String::with_capacity(256);
        protected.push_str("{\"alg\":\"ES256\",");
        match auth {
            JwsAuth::Jwk(pk) => {
                let jwk = canonical_jwk_p256(pk)?;
                protected.push_str("\"jwk\":");
                protected.push_str(&jwk);
            }
            JwsAuth::Kid(kid) => {
                if kid.is_empty() {
                    return Err(DerError::InvalidLength);
                }
                protected.push_str("\"kid\":");
                push_json_string(&mut protected, kid);
            }
        }
        protected.push_str(",\"nonce\":");
        push_json_string(&mut protected, nonce);
        protected.push_str(",\"url\":");
        push_json_string(&mut protected, url);
        protected.push('}');

        let protected_b64 = encode_url(protected.as_bytes());
        let payload_b64 = encode_url(payload);

        let mut signing_input = Vec::with_capacity(protected_b64.len() + 1 + payload_b64.len());
        signing_input.extend_from_slice(protected_b64.as_bytes());
        signing_input.push(b'.');
        signing_input.extend_from_slice(payload_b64.as_bytes());

        let digest = sha256(&signing_input);
        Ok(Self {
            protected_b64,
            payload_b64,
            digest,
        })
    }

    /// The 32-byte SHA-256 digest to submit to `AsyncP256Sign::submit_p256_sign`.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }

    /// Finalize the Flattened JWS JSON body using a fixed 64-byte big-endian `(r || s)` ES256 signature.
    pub fn finish(&self, sig_raw64: &[u8; 64]) -> Vec<u8> {
        let sig_b64 = encode_url(sig_raw64);
        let mut out = String::with_capacity(
            self.protected_b64.len() + self.payload_b64.len() + sig_b64.len() + 48,
        );
        out.push_str("{\"protected\":\"");
        out.push_str(&self.protected_b64);
        out.push_str("\",\"payload\":\"");
        out.push_str(&self.payload_b64);
        out.push_str("\",\"signature\":\"");
        out.push_str(&sig_b64);
        out.push_str("\"}");
        out.into_bytes()
    }
}
