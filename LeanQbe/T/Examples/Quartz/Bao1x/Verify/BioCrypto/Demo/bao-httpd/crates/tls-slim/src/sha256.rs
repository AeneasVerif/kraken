//! Canonical `#![no_std]` streaming SHA-256 (re-exported from [`bao_traits::sha256`])
//! + TLS 1.3 HKDF/HMAC helpers tuned for RV32IMAC.

use bao_traits::SymCrypto;
use subtle::ConstantTimeEq;
use zeroize::Zeroize;

pub use bao_traits::sha256::{EMPTY_SHA256, HmacSha256Key, Sha256};

/// Shared out-of-line HMAC-SHA256 helper writing directly into `out` and scrubbing
/// the temporary return buffer in one frame (`Neon #34 Rank 2`).
#[inline(never)]
pub(crate) fn hmac_sha256_slices_into(
    sym: &dyn SymCrypto,
    key: &[u8],
    parts: &[&[u8]],
    out: &mut [u8; 32],
) {
    let mut mac = sym.hmac_sha256_slices(key, parts);
    *out = mac;
    zeroize(&mut mac);
}

/// HMAC-SHA256 routed through [`SymCrypto::hmac_sha256_slices`] (2-kick SCE HW on
/// Baochip-1x silicon, canonical zeroizing SW fallback on host).
#[inline]
pub fn hmac_sha256(sym: &dyn SymCrypto, key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    hmac_sha256_slices_into(sym, key, &[msg], &mut out);
    out
}

#[inline]
pub fn hkdf_extract(sym: &dyn SymCrypto, salt: &[u8], ikm: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    hmac_sha256_slices_into(sym, salt, &[ikm], &mut out);
    out
}

enum PrkRef<'a> {
    Hw(&'a dyn SymCrypto, &'a [u8; 32]),
    Sw(&'a HmacSha256Key),
}

#[inline(never)]
fn expand_label_ref(prk: PrkRef<'_>, label: &[u8], context: &[u8], out: &mut [u8]) {
    // PRO-04-07: release-enforced output and info length guards.
    assert!(out.len() <= 32, "hkdf_expand_label len must be <= 32");
    assert!(
        label
            .len()
            .checked_add(context.len())
            .is_some_and(|n| n <= 85),
        "hkdf_expand_label info overflow"
    );
    let n = out.len();
    let hdr = [(n >> 8) as u8, (n & 0xff) as u8, (6 + label.len()) as u8];
    let ctx_len = [context.len() as u8];
    let parts: [&[u8]; 6] = [&hdr, b"tls13 ", label, &ctx_len, context, &[0x01]];
    let mut t1 = [0u8; 32];
    match prk {
        PrkRef::Hw(sym, secret) => hmac_sha256_slices_into(sym, secret, &parts, &mut t1),
        PrkRef::Sw(key) => t1 = key.mac_slices(&parts),
    }
    out.copy_from_slice(&t1[..n]);
    zeroize(&mut t1);
}

/// Non-generic RFC 8446 §7.1 `HKDF-Expand-Label` writing directly into `out` (`<= 32 B`),
/// eliminating `<const N>` monomorphization bloat and `[u8; N]` stack return copies.
#[inline]
pub fn hkdf_expand_label_into(
    sym: &dyn SymCrypto,
    secret: &[u8; 32],
    label: &[u8],
    context: &[u8],
    out: &mut [u8],
) {
    expand_label_ref(PrkRef::Hw(sym, secret), label, context, out);
}

/// RFC 8446 §7.1 `HKDF-Expand-Label(Secret, Label, Context, N)` for `N <= 32`,
/// routed zero-copy through [`SymCrypto::hmac_sha256_slices`].
#[inline]
pub fn hkdf_expand_label<const N: usize>(
    sym: &dyn SymCrypto,
    secret: &[u8; 32],
    label: &[u8],
    context: &[u8],
) -> [u8; N] {
    const {
        assert!(N <= 32, "hkdf_expand_label N must be <= 32");
    }
    let mut out = [0u8; N];
    hkdf_expand_label_into(sym, secret, label, context, &mut out);
    out
}

/// Pre-encoded RFC 8446 §7.1 `HkdfLabel || 0x01` buffers for empty-context traffic/finished labels.
const HKDF_INFO_KEY: [u8; 14] = [
    0, 16, 9, b't', b'l', b's', b'1', b'3', b' ', b'k', b'e', b'y', 0, 1,
];
const HKDF_INFO_IV: [u8; 13] = [
    0, 12, 8, b't', b'l', b's', b'1', b'3', b' ', b'i', b'v', 0, 1,
];
const HKDF_INFO_FINISHED: [u8; 19] = [
    0, 32, 14, b't', b'l', b's', b'1', b'3', b' ', b'f', b'i', b'n', b'i', b's', b'h', b'e', b'd',
    0, 1,
];

/// Adaptive HKDF-Expand-Label PRK handle (intentionally NOT `Copy`, SW key auto-zeroized on `Drop`).
///
/// Uses 2-kick hardware SCE HMAC-SHA256 (`sym.hmac_sha256_slices`) borrowing `secret` with zero
/// copies when `sym.has_hw_sha256()` is `true`, or caches pre-hashed `ipad`/`opad` states in
/// [`HmacSha256Key`] for optimal software execution (`OPT-3B` + Wave 5E + Neon #34 Rank 2).
pub enum HkdfPrk<'a> {
    Hw(&'a [u8; 32]),
    Sw(HmacSha256Key),
}

impl Drop for HkdfPrk<'_> {
    fn drop(&mut self) {
        if let Self::Sw(prk) = self {
            prk.zeroize();
        }
    }
}

impl<'a> HkdfPrk<'a> {
    #[inline]
    pub fn new(sym: &dyn SymCrypto, secret: &'a [u8; 32]) -> Self {
        if sym.has_hw_sha256() {
            Self::Hw(secret)
        } else {
            Self::Sw(HmacSha256Key::new(secret))
        }
    }

    /// Non-generic `HKDF-Expand-Label` writing directly into `out` (`<= 32 B`).
    #[inline(never)]
    pub fn expand_label_into(
        &self,
        sym: &dyn SymCrypto,
        label: &[u8],
        context: &[u8],
        out: &mut [u8],
    ) {
        let prk = match self {
            Self::Hw(secret) => PrkRef::Hw(sym, secret),
            Self::Sw(key) => PrkRef::Sw(key),
        };
        expand_label_ref(prk, label, context, out);
    }

    #[inline]
    pub fn expand_label<const N: usize>(
        &self,
        sym: &dyn SymCrypto,
        label: &[u8],
        context: &[u8],
    ) -> [u8; N] {
        const {
            assert!(N <= 32, "hkdf_expand_label N must be <= 32");
        }
        let mut out = [0u8; N];
        self.expand_label_into(sym, label, context, &mut out);
        out
    }

    #[inline]
    pub fn derive_secret(
        &self,
        sym: &dyn SymCrypto,
        label: &[u8],
        transcript_hash: &[u8; 32],
    ) -> [u8; 32] {
        self.expand_label::<32>(sym, label, transcript_hash)
    }

    /// Expand 0..=3 32-byte RFC 8446 §7.1 `Derive-Secret` outputs under the same PRK in a single
    /// hardware `SymCrypto::hmac_sha256_batch_same_key` call (`Neon #41 Q2 Rank 3`).
    #[inline(never)]
    pub fn derive_secrets_batch_into(
        &self,
        sym: &dyn SymCrypto,
        specs: &[(&[u8], &[u8; 32])],
        outputs: &mut [[u8; 32]],
    ) {
        assert!(
            specs.len() == outputs.len() && specs.len() <= 3,
            "derive_secrets_batch_into expects 0..=3 matching specs/outputs"
        );
        for &(label, _) in specs {
            assert!(
                label.len().checked_add(32).is_some_and(|n| n <= 85),
                "hkdf_expand_label info overflow"
            );
        }
        match self {
            Self::Hw(secret) => {
                let mut hdrs = [[0u8; 3]; 3];
                for (i, &(label, _)) in specs.iter().enumerate() {
                    hdrs[i] = [0x00, 0x20, (6 + label.len()) as u8];
                }
                let mut parts_arr: [[&[u8]; 6]; 3] = [[b""; 6]; 3];
                for (i, &(label, ctx)) in specs.iter().enumerate() {
                    parts_arr[i] = [&hdrs[i], b"tls13 ", label, &[32u8], ctx, &[0x01]];
                }
                let inputs: [&[&[u8]]; 3] = [&parts_arr[0], &parts_arr[1], &parts_arr[2]];
                sym.hmac_sha256_batch_same_key(*secret, &inputs[..specs.len()], outputs);
            }
            Self::Sw(key) => {
                for (&(label, ctx), out) in specs.iter().zip(outputs.iter_mut()) {
                    let hdr = [0x00, 0x20, (6 + label.len()) as u8];
                    let parts: [&[u8]; 6] = [&hdr, b"tls13 ", label, &[32u8], ctx, &[0x01]];
                    let mut mac = key.mac_slices(&parts);
                    *out = mac;
                    zeroize(&mut mac);
                }
            }
        }
    }

    /// Derive `(key, iv)` directly into caller-owned buffers (zero stack return copies),
    /// batching both expansions into one `SymCrypto::hmac_sha256_batch_same_key` call on HW
    /// (`Neon #41 Q2 Rank 3`).
    #[inline(never)]
    pub fn traffic_keys_into(
        &self,
        sym: &dyn SymCrypto,
        out_key: &mut [u8; 16],
        out_iv: &mut [u8; 12],
    ) {
        match self {
            Self::Hw(secret) => {
                let p0: [&[u8]; 1] = [&HKDF_INFO_KEY];
                let p1: [&[u8]; 1] = [&HKDF_INFO_IV];
                let inputs: [&[&[u8]]; 2] = [&p0, &p1];
                let mut out = [[0u8; 32]; 2];
                sym.hmac_sha256_batch_same_key(*secret, &inputs, &mut out);
                out_key.copy_from_slice(&out[0][..16]);
                out_iv.copy_from_slice(&out[1][..12]);
                zeroize(&mut out[0]);
                zeroize(&mut out[1]);
            }
            Self::Sw(key) => {
                let mut t0 = key.mac_slices(&[&HKDF_INFO_KEY]);
                out_key.copy_from_slice(&t0[..16]);
                zeroize(&mut t0);
                let mut t1 = key.mac_slices(&[&HKDF_INFO_IV]);
                out_iv.copy_from_slice(&t1[..12]);
                zeroize(&mut t1);
            }
        }
    }

    /// Derive `(key, iv, finished_key)` directly into caller-owned buffers in a single
    /// same-PRK batch (`Neon #41 Q2 Rank 3`).
    #[inline(never)]
    pub fn traffic_keys_and_finished_into(
        &self,
        sym: &dyn SymCrypto,
        out_key: &mut [u8; 16],
        out_iv: &mut [u8; 12],
        out_fin_key: &mut [u8; 32],
    ) {
        match self {
            Self::Hw(secret) => {
                let p0: [&[u8]; 1] = [&HKDF_INFO_KEY];
                let p1: [&[u8]; 1] = [&HKDF_INFO_IV];
                let p2: [&[u8]; 1] = [&HKDF_INFO_FINISHED];
                let inputs: [&[&[u8]]; 3] = [&p0, &p1, &p2];
                let mut out = [[0u8; 32]; 3];
                sym.hmac_sha256_batch_same_key(*secret, &inputs, &mut out);
                out_key.copy_from_slice(&out[0][..16]);
                out_iv.copy_from_slice(&out[1][..12]);
                *out_fin_key = out[2];
                for slot in &mut out {
                    zeroize(slot);
                }
            }
            Self::Sw(key) => {
                self.traffic_keys_into(sym, out_key, out_iv);
                let mut t2 = key.mac_slices(&[&HKDF_INFO_FINISHED]);
                *out_fin_key = t2;
                zeroize(&mut t2);
            }
        }
    }

    #[inline]
    pub fn traffic_keys(&self, sym: &dyn SymCrypto) -> ([u8; 16], [u8; 12]) {
        let mut key = [0u8; 16];
        let mut iv = [0u8; 12];
        self.traffic_keys_into(sym, &mut key, &mut iv);
        (key, iv)
    }
}

#[inline]
pub fn derive_secret(
    sym: &dyn SymCrypto,
    secret: &[u8; 32],
    label: &[u8],
    transcript_hash: &[u8; 32],
) -> [u8; 32] {
    hkdf_expand_label::<32>(sym, secret, label, transcript_hash)
}

/// Derive `(key, iv)` directly into caller-owned buffers (zero unzeroized stack temporaries).
#[inline(never)]
pub fn traffic_keys_into(
    sym: &dyn SymCrypto,
    secret: &[u8; 32],
    out_key: &mut [u8; 16],
    out_iv: &mut [u8; 12],
) {
    let prk = HkdfPrk::new(sym, secret);
    prk.traffic_keys_into(sym, out_key, out_iv);
}

#[inline]
pub fn traffic_keys(sym: &dyn SymCrypto, secret: &[u8; 32]) -> ([u8; 16], [u8; 12]) {
    let mut key = [0u8; 16];
    let mut iv = [0u8; 12];
    traffic_keys_into(sym, secret, &mut key, &mut iv);
    (key, iv)
}

#[inline]
pub fn make_nonce(iv: &[u8; 12], seq: u64) -> [u8; 12] {
    let mut nonce = *iv;
    let sb = seq.to_be_bytes();
    for i in 0..8 {
        nonce[4 + i] ^= sb[i];
    }
    nonce
}

/// Constant-time equality comparison via `subtle::ConstantTimeEq`.
#[inline]
pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    bool::from(a.ct_eq(b))
}

/// Volatile zeroization via `zeroize::Zeroize` (zero `unsafe` in `tls-slim`).
#[inline]
pub fn zeroize(buf: &mut [u8]) {
    buf.zeroize();
}

/// Volatile zeroization of a `u64` secret/seed in place via `zeroize::Zeroize`.
#[inline]
pub fn zeroize_u64(val: &mut u64) {
    val.zeroize();
}

#[cfg(test)]
mod tests {
    use super::*;
    use bao_traits::CryptoError;
    use core::cell::Cell;

    struct MockHwSym {
        hw: bool,
        hmac_calls: Cell<usize>,
        batch_calls: Cell<usize>,
    }

    impl SymCrypto for MockHwSym {
        fn fill_random(&mut self, _out: &mut [u8]) -> Result<(), CryptoError> {
            Ok(())
        }
        fn sha256(&self, data: &[u8]) -> [u8; 32] {
            bao_traits::sha256::sha256(data)
        }
        fn has_hw_sha256(&self) -> bool {
            self.hw
        }
        fn hmac_sha256_slices(&self, key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
            self.hmac_calls.set(self.hmac_calls.get() + 1);
            bao_traits::sha256::HmacSha256Key::new(key).mac_slices(parts)
        }
        fn hmac_sha256_batch_same_key(
            &self,
            key: &[u8],
            inputs: &[&[&[u8]]],
            outputs: &mut [[u8; 32]],
        ) {
            self.batch_calls.set(self.batch_calls.get() + 1);
            for (parts, out) in inputs.iter().zip(outputs.iter_mut()) {
                *out = self.hmac_sha256_slices(key, parts);
            }
        }
        fn aes128_gcm_encrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _buf: &mut [u8],
        ) -> Result<[u8; 16], CryptoError> {
            Err(CryptoError::HardwareFault)
        }
        fn aes128_gcm_decrypt_in_place(
            &self,
            _key: &[u8; 16],
            _nonce: &[u8; 12],
            _aad: &[u8],
            _buf: &mut [u8],
            _tag: &[u8; 16],
        ) -> Result<(), CryptoError> {
            Err(CryptoError::HardwareFault)
        }
    }

    #[test]
    fn hw_and_sw_hkdf_prk_paths_match_bit_for_bit() {
        let hw_sym = MockHwSym {
            hw: true,
            hmac_calls: Cell::new(0),
            batch_calls: Cell::new(0),
        };
        let sw_sym = MockHwSym {
            hw: false,
            hmac_calls: Cell::new(0),
            batch_calls: Cell::new(0),
        };
        let secret = [0x42u8; 32];
        let ctx = [0x99u8; 32];

        let hw_prk = HkdfPrk::new(&hw_sym, &secret);
        let sw_prk = HkdfPrk::new(&sw_sym, &secret);
        assert!(matches!(hw_prk, HkdfPrk::Hw(_)));
        assert!(matches!(sw_prk, HkdfPrk::Sw(_)));

        assert_eq!(
            hw_prk.derive_secret(&hw_sym, b"s hs traffic", &ctx),
            sw_prk.derive_secret(&sw_sym, b"s hs traffic", &ctx)
        );
        assert_eq!(
            hw_prk.expand_label::<32>(&hw_sym, b"finished", b""),
            sw_prk.expand_label::<32>(&sw_sym, b"finished", b"")
        );
        assert_eq!(hw_prk.traffic_keys(&hw_sym), sw_prk.traffic_keys(&sw_sym));
        assert_eq!(
            traffic_keys(&hw_sym, &secret),
            traffic_keys(&sw_sym, &secret)
        );
        assert_eq!(
            hkdf_extract(&hw_sym, &secret, &ctx),
            hkdf_extract(&sw_sym, &secret, &ctx)
        );
        // HW path routes every HKDF/HMAC call through `SymCrypto::hmac_sha256_slices`
        // (1 derive_secret + 1 expand_label + 2 traffic_keys + 2 traffic_keys + 1 hkdf_extract = 7),
        // with both `traffic_keys` calls batched into 2 `hmac_sha256_batch_same_key` calls!
        assert_eq!(hw_sym.hmac_calls.get(), 7);
        assert_eq!(hw_sym.batch_calls.get(), 2);
        // SW path uses cached `HmacSha256Key` for `HkdfPrk`/`traffic_keys` and only calls trait for `hkdf_extract`.
        assert_eq!(sw_sym.hmac_calls.get(), 1);
        assert_eq!(sw_sym.batch_calls.get(), 0);

        // Verify `traffic_keys_and_finished_into` & `derive_secrets_batch_into` bit-exact parity!
        let (mut hk, mut hi, mut hf) = ([0u8; 16], [0u8; 12], [0u8; 32]);
        let (mut sk, mut si, mut sf) = ([0u8; 16], [0u8; 12], [0u8; 32]);
        hw_prk.traffic_keys_and_finished_into(&hw_sym, &mut hk, &mut hi, &mut hf);
        sw_prk.traffic_keys_and_finished_into(&sw_sym, &mut sk, &mut si, &mut sf);
        assert_eq!((hk, hi, hf), (sk, si, sf));
        assert_eq!(hk, hkdf_expand_label::<16>(&sw_sym, &secret, b"key", b""));
        assert_eq!(hi, hkdf_expand_label::<12>(&sw_sym, &secret, b"iv", b""));
        assert_eq!(
            hf,
            hkdf_expand_label::<32>(&sw_sym, &secret, b"finished", b"")
        );

        let mut hw_hs = [[0u8; 32]; 3];
        let mut sw_hs = [[0u8; 32]; 3];
        let specs3: [(&[u8], &[u8; 32]); 3] = [
            (b"c hs traffic", &ctx),
            (b"s hs traffic", &ctx),
            (b"derived", &EMPTY_SHA256),
        ];
        hw_prk.derive_secrets_batch_into(&hw_sym, &specs3, &mut hw_hs);
        sw_prk.derive_secrets_batch_into(&sw_sym, &specs3, &mut sw_hs);
        assert_eq!(hw_hs, sw_hs);
        for (i, &(label, c)) in specs3.iter().enumerate() {
            assert_eq!(hw_hs[i], derive_secret(&sw_sym, &secret, label, c));
        }

        let mut hw_app = [[0u8; 32]; 2];
        let mut sw_app = [[0u8; 32]; 2];
        let specs2: [(&[u8], &[u8; 32]); 2] = [(b"c ap traffic", &ctx), (b"s ap traffic", &ctx)];
        hw_prk.derive_secrets_batch_into(&hw_sym, &specs2, &mut hw_app);
        sw_prk.derive_secrets_batch_into(&sw_sym, &specs2, &mut sw_app);
        assert_eq!(hw_app, sw_app);
        assert_eq!(hw_sym.batch_calls.get(), 5);
    }
}
