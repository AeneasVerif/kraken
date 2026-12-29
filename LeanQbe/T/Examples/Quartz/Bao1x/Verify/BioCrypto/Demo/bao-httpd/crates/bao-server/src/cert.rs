//! Owned hot-reloadable TLS certificate chain storage with `NvStore` persistence.

use alloc::vec::Vec;

use acme_min::{StoredCertBundle, parse_x509_validity};
use bao_traits::{NvError, NvStore, SlotId};

/// Maximum number of DER certificates supported in a server chain (leaf + intermediates).
pub const MAX_CERT_CHAIN: usize = 4;
/// Scratch buffer size for loading `SlotId::CertBundle` from `NvStore` (matches 6 KiB half-slot).
pub const MAX_CERT_BUNDLE_BYTES: usize = 6144;
/// Maximum serialized TLS 1.3 `Certificate` handshake message wire length (`5_840` B).
///
/// Fits inside the 6 KiB `NvStore` half-slot (`MAX_CERT_BUNDLE_BYTES`) and leaves >= 1,840 B
/// inside [`crate::IO_SCRATCH_LEN`] (`7_680` B) for single-flight `emit_server_flight` overhead
/// (including `Helium #52 MED-2` / `RA16-H01` and Wave 11 PQ hybrid ServerHello headroom) so an
/// oversized multi-certificate chain can never install and fail TLS 1.3 flights with `BufferTooSmall`.
pub const MAX_SERVER_CERT_MSG_BYTES: usize = 5_840;

const _: () = assert!(MAX_SERVER_CERT_MSG_BYTES <= crate::IO_SCRATCH_LEN - 304);
const _: () = assert!(MAX_SERVER_CERT_MSG_BYTES <= tls_slim::PrebakedCertMsg::MAX_WIRE_LEN);

/// Hot-reloadable DER certificate chain and X.509 validity window.
#[derive(Debug, Default, Clone)]
pub struct CertStore {
    chain_der: Vec<Vec<u8>>,
    prebaked: Option<tls_slim::ValidatedPrebakedCert<Vec<u8>>>,
    not_before_unix: u64,
    not_after_unix: u64,
}

impl CertStore {
    pub const fn new() -> Self {
        Self {
            chain_der: Vec::new(),
            prebaked: None,
            not_before_unix: 0,
            not_after_unix: 0,
        }
    }

    /// Install a DER certificate chain with explicit validity timestamps.
    ///
    /// Returns `false` (leaving any previously installed chain intact) if `chain_der` is empty
    /// (`RA62-M01`), exceeds [`MAX_CERT_CHAIN`] entries (`RA62-M02`), has inverted validity
    /// (`not_before_unix > not_after_unix`, `RA62-M02`), contains an empty/oversized DER entry,
    /// or its encoded TLS 1.3 `Certificate` handshake message would exceed
    /// [`MAX_SERVER_CERT_MSG_BYTES`] (`Helium #52 MED-2`).
    #[must_use]
    pub fn set_chain(
        &mut self,
        chain_der: Vec<Vec<u8>>,
        not_before_unix: u64,
        not_after_unix: u64,
    ) -> bool {
        if chain_der.is_empty()
            || chain_der.len() > MAX_CERT_CHAIN
            || not_before_unix > not_after_unix
        {
            return false;
        }
        if chain_der
            .iter()
            .any(|c| c.is_empty() || c.len() > 0x00ff_ffff)
        {
            return false;
        }
        let mut entries_len = 0usize;
        for cert in &chain_der {
            let Some(next) = entries_len
                .checked_add(3)
                .and_then(|v| v.checked_add(cert.len()))
                .and_then(|v| v.checked_add(2))
            else {
                return false;
            };
            entries_len = next;
        }
        let Some(body_len) = entries_len.checked_add(4) else {
            return false;
        };
        let Some(total) = body_len.checked_add(4) else {
            return false;
        };
        if total > MAX_SERVER_CERT_MSG_BYTES || total > tls_slim::PrebakedCertMsg::MAX_WIRE_LEN {
            return false;
        }

        // `XAUD-W3AB-H01` / `LOW-02` / `Neon #32 LOW-06`: drop prior prebaked buffer AND
        // commit `self.chain_der` (freeing the previous DER chain) BEFORE allocating the new
        // prebaked buffer so peak SRAM is halved during capped-SRAM ACME cert hot-reload.
        self.prebaked = None;
        self.chain_der = chain_der;
        self.not_before_unix = not_before_unix;
        self.not_after_unix = not_after_unix;

        let mut prebaked = Vec::new();
        if prebaked.try_reserve_exact(total).is_ok() {
            // `Neon #33 #10`: batch fixed framing slices instead of 13 separate `push()` calls.
            prebaked.extend_from_slice(&[
                0x0b,
                ((body_len >> 16) & 0xff) as u8,
                ((body_len >> 8) & 0xff) as u8,
                (body_len & 0xff) as u8,
                0x00,
                ((entries_len >> 16) & 0xff) as u8,
                ((entries_len >> 8) & 0xff) as u8,
                (entries_len & 0xff) as u8,
            ]);
            for cert in &self.chain_der {
                let clen = cert.len();
                prebaked.extend_from_slice(&[
                    ((clen >> 16) & 0xff) as u8,
                    ((clen >> 8) & 0xff) as u8,
                    (clen & 0xff) as u8,
                ]);
                prebaked.extend_from_slice(cert);
                prebaked.extend_from_slice(&[0u8, 0u8]);
            }
            let hash = bao_traits::sha256::sha256(&prebaked);
            self.prebaked = tls_slim::ValidatedPrebakedCert::try_new(prebaked, hash);
        }
        true
    }

    /// Borrow the pre-validated TLS 1.3 `Certificate` handshake message & SHA-256 digest in O(1).
    #[inline]
    pub fn prebaked_cert_msg(&self) -> Option<tls_slim::PrebakedCertMsg<'_>> {
        self.prebaked.as_ref().map(|c| c.as_msg())
    }

    /// Install a DER certificate chain, automatically parsing `notBefore`/`notAfter`
    /// from the leaf certificate when valid X.509 ASN.1 DER is present.
    #[must_use]
    pub fn set_chain_auto_validity(&mut self, chain_der: Vec<Vec<u8>>) -> bool {
        let (nb, na) = chain_der
            .first()
            .and_then(|leaf| parse_x509_validity(leaf).ok())
            .unwrap_or((0, 0));
        self.set_chain(chain_der, nb, na)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.chain_der.is_empty()
    }

    #[inline]
    pub fn not_after_unix(&self) -> u64 {
        self.not_after_unix
    }

    /// Return `Some((not_before, not_after))` when a certificate is loaded.
    #[inline]
    pub fn validity(&self) -> Option<(u64, u64)> {
        if self.chain_der.is_empty() {
            None
        } else {
            Some((self.not_before_unix, self.not_after_unix))
        }
    }

    pub fn chain(&self) -> &[Vec<u8>] {
        &self.chain_der
    }

    /// Fill a stack slice array with borrowed DER cert slices (zero heap allocation).
    pub fn fill_slices<'a>(&'a self, out: &mut [&'a [u8]; MAX_CERT_CHAIN]) -> usize {
        let count = self.chain_der.len().min(MAX_CERT_CHAIN);
        for (i, cert) in self.chain_der.iter().take(count).enumerate() {
            out[i] = cert.as_slice();
        }
        count
    }

    /// Persist the active certificate chain into `SlotId::CertBundle`.
    pub fn persist_to_nv(&self, nv: &mut dyn NvStore) -> Result<(), NvError> {
        if self.chain_der.is_empty() {
            return Ok(());
        }
        let encoded = StoredCertBundle::try_encode_parts(
            self.not_before_unix,
            self.not_after_unix,
            &self.chain_der,
        )?;
        nv.store(SlotId::CertBundle, &encoded)
    }

    /// Restore a previously persisted certificate chain from `SlotId::CertBundle`
    /// using caller-provided `scratch` (avoids large stack arrays on RV32).
    pub fn load_from_nv(
        &mut self,
        nv: &dyn NvStore,
        scratch: &mut [u8],
    ) -> Result<bool, NvError> {
        match nv.load(SlotId::CertBundle, scratch)? {
            None => Ok(false),
            Some(len) => {
                let bundle = StoredCertBundle::decode(&scratch[..len])?;
                if !self.set_chain(
                    bundle.chain_der,
                    bundle.not_before_unix,
                    bundle.not_after_unix,
                ) {
                    return Err(NvError::BufferTooSmall);
                }
                Ok(true)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::*;

    #[test]
    fn helium52_med2_rejects_oversized_cert_chain_preserving_previous_chain() {
        let mut store = CertStore::new();
        let valid_leaf = vec![0x30u8; 800];
        assert!(store.set_chain(vec![valid_leaf.clone()], 100, 200));
        assert_eq!(store.chain().len(), 1);
        assert!(store.prebaked_cert_msg().is_some());

        // 4 certs * (1500 + 5) + 8 = 6028 > MAX_SERVER_CERT_MSG_BYTES (5888) -> rejected!
        let oversized = vec![
            vec![0x30u8; 1500],
            vec![0x30u8; 1500],
            vec![0x30u8; 1500],
            vec![0x30u8; 1500],
        ];
        assert!(!store.set_chain(oversized, 300, 400));
        // Previous valid chain & prebaked message MUST remain untouched!
        assert_eq!(store.chain(), &[valid_leaf]);
        assert_eq!(store.validity(), Some((100, 200)));
        assert!(store.prebaked_cert_msg().is_some());

        // Exact boundary: 8 + (5 + 5875) = 5888 == MAX_SERVER_CERT_MSG_BYTES -> accepted!
        let exact = vec![vec![0x30u8; MAX_SERVER_CERT_MSG_BYTES - 13]];
        assert!(store.set_chain(exact, 500, 600));
        assert_eq!(
            store.prebaked_cert_msg().unwrap().wire().len(),
            MAX_SERVER_CERT_MSG_BYTES
        );
        // 1 byte over -> rejected!
        let over_one = vec![vec![0x30u8; MAX_SERVER_CERT_MSG_BYTES - 12]];
        assert!(!store.set_chain(over_one, 700, 800));
        assert_eq!(store.validity(), Some((500, 600)));
    }

    #[test]
    fn ra62_m01_m02_rejects_empty_overlong_and_inverted_validity_chains() {
        let mut store = CertStore::new();
        // RA62-M01: empty chain rejected on empty store.
        assert!(!store.set_chain(Vec::new(), 100, 200));
        assert!(store.is_empty());

        // Install a valid baseline chain.
        let leaf = vec![0x30u8; 400];
        assert!(store.set_chain(vec![leaf.clone()], 1_000, 2_000));
        assert_eq!(store.chain(), &[leaf.clone()]);
        assert_eq!(store.validity(), Some((1_000, 2_000)));

        // RA62-M01: empty chain rejected and MUST preserve previously installed chain & prebaked msg.
        assert!(!store.set_chain(Vec::new(), 3_000, 4_000));
        assert_eq!(store.chain(), &[leaf.clone()]);
        assert_eq!(store.validity(), Some((1_000, 2_000)));
        assert!(store.prebaked_cert_msg().is_some());

        // RA62-M02: chain longer than MAX_CERT_CHAIN rejected (NO silent truncation!).
        let too_many: Vec<Vec<u8>> = (0..=MAX_CERT_CHAIN).map(|i| vec![0x30 + i as u8; 100]).collect();
        assert_eq!(too_many.len(), MAX_CERT_CHAIN + 1);
        assert!(!store.set_chain(too_many, 3_000, 4_000));
        assert_eq!(store.chain(), &[leaf.clone()]);
        assert_eq!(store.validity(), Some((1_000, 2_000)));

        // RA62-M02: inverted validity (`not_before > not_after`) rejected!
        assert!(!store.set_chain(vec![vec![0x31u8; 200]], 5_000, 4_999));
        assert_eq!(store.chain(), &[leaf.clone()]);
        assert_eq!(store.validity(), Some((1_000, 2_000)));

        // Equal validity (`not_before == not_after`, e.g. `(0, 0)` auto-parse fallback or `(1, 1)` sentinel) accepted.
        let leaf2 = vec![0x32u8; 200];
        assert!(store.set_chain(vec![leaf2.clone()], 1, 1));
        assert_eq!(store.chain(), &[leaf2]);
        assert_eq!(store.validity(), Some((1, 1)));
    }
}
