//! `NoOpCountersNvStore`: persists ONLY `CertBundle` / `AcmeAccount` to RRAM,
//! keeping `AppCounters` 100% in SRAM (zero periodic RRAM wear).

use alloc::vec::Vec;
use core::ops::{Deref, DerefMut};
use bao_traits::{NvError, NvStore, SlotId};
use bao1x_rram_vault::BAO_ACME_LAYOUT_16K;
use zeroize::{Zeroize, Zeroizing};

/// `Vec<u8>` newtype implementing [`Zeroize`] even when `zeroize` is compiled with
/// `default-features = false` (without the `alloc` feature), so `Zeroizing<ZeroizeBytes>`
/// scrubs every staging buffer on all exit paths.
struct ZeroizeBytes(Vec<u8>);

impl Zeroize for ZeroizeBytes {
    #[inline]
    fn zeroize(&mut self) {
        self.0.as_mut_slice().zeroize();
        self.0.clear();
    }
}

impl Deref for ZeroizeBytes {
    type Target = Vec<u8>;
    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for ZeroizeBytes {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

/// 4-byte RRAM namespace tag for Let's Encrypt Production (`acme-prod`).
pub const NV_ENV_TAG_PROD: [u8; 4] = *b"PRD1";
/// 4-byte RRAM namespace tag for Let's Encrypt Staging (`acme-staging`).
pub const NV_ENV_TAG_STAGING: [u8; 4] = *b"STG1";
/// 4-byte RRAM namespace tag for local/self-signed demo builds.
pub const NV_ENV_TAG_DEMO: [u8; 4] = *b"DMO1";

/// Wrapper around any [`NvStore`] (such as `HardwareBaoNvStore`) that:
/// 1. Suppresses all non-volatile loads and writes for [`SlotId::AppCounters`], keeping
///    counters strictly in SRAM (zero periodic RRAM wear).
/// 2. Namespaces [`SlotId::CertBundle`] and [`SlotId::AcmeAccount`] with a 4-byte
///    environment tag (`PRD1` / `STG1` / `DMO1`), ensuring a Staging cert or Staging
///    ACME account URL persisted in RRAM is automatically ignored when switching to
///    Let's Encrypt Production (and vice versa).
pub struct NoOpCountersNvStore<S> {
    inner: S,
    env_tag: [u8; 4],
}

impl<S> NoOpCountersNvStore<S> {
    /// Wrap an active non-volatile store with a 4-byte ACME environment namespace tag
    /// (e.g., [`NV_ENV_TAG_PROD`], [`NV_ENV_TAG_STAGING`], or [`NV_ENV_TAG_DEMO`]).
    pub const fn new_namespaced(inner: S, env_tag: [u8; 4]) -> Self {
        Self { inner, env_tag }
    }
}

impl<S: NvStore> NvStore for NoOpCountersNvStore<S> {
    #[cold]
    #[inline(never)]
    fn load(&self, slot: SlotId, out: &mut [u8]) -> Result<Option<usize>, NvError> {
        let min_slot_cap = match slot {
            SlotId::AppCounters => return Ok(None),
            SlotId::CertBundle => BAO_ACME_LAYOUT_16K.cert_bundle.half_size,
            SlotId::AcmeAccount => BAO_ACME_LAYOUT_16K.acme_account.half_size,
        };
        let mut tmp = Zeroizing::new(ZeroizeBytes(Vec::new()));
        let need = out
            .len()
            .checked_add(4)
            .ok_or(NvError::BufferTooSmall)?
            .max(min_slot_cap);
        tmp.try_reserve_exact(need)
            .map_err(|_| NvError::BufferTooSmall)?;
        tmp.resize(need, 0);
        let Some(n) = self.inner.load(slot, tmp.as_mut_slice())? else {
            return Ok(None);
        };
        if n > tmp.len() {
            return Err(NvError::BufferTooSmall);
        }
        if n <= 4 || tmp[..4] != self.env_tag {
            // Different ACME environment (e.g., Staging cert under Prod build),
            // untagged legacy slot, or empty tagged payload (`n == 4`):
            // treat as empty so fresh cert/account is issued.
            return Ok(None);
        }
        let payload_len = n - 4;
        if payload_len > out.len() {
            return Err(NvError::BufferTooSmall);
        }
        out[..payload_len].copy_from_slice(&tmp[4..n]);
        Ok(Some(payload_len))
    }

    #[cold]
    #[inline(never)]
    fn store(&mut self, slot: SlotId, data: &[u8]) -> Result<(), NvError> {
        if matches!(slot, SlotId::AppCounters) {
            return Ok(());
        }
        let mut tagged = Zeroizing::new(ZeroizeBytes(Vec::new()));
        let need = data.len().checked_add(4).ok_or(NvError::BufferTooSmall)?;
        tagged
            .try_reserve_exact(need)
            .map_err(|_| NvError::BufferTooSmall)?;
        tagged.extend_from_slice(&self.env_tag);
        tagged.extend_from_slice(data);
        self.inner.store(slot, tagged.as_slice())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    #[derive(Default, Clone)]
    struct MockNv {
        cert: Option<Vec<u8>>,
        acct: Option<Vec<u8>>,
        counter_writes: usize,
    }

    impl NvStore for MockNv {
        fn load(&self, slot: SlotId, out: &mut [u8]) -> Result<Option<usize>, NvError> {
            let src = match slot {
                SlotId::CertBundle => self.cert.as_deref(),
                SlotId::AcmeAccount => self.acct.as_deref(),
                SlotId::AppCounters => panic!("AppCounters must never touch backing store"),
            };
            let Some(bytes) = src else {
                return Ok(None);
            };
            if bytes.len() > out.len() {
                return Err(NvError::BufferTooSmall);
            }
            out[..bytes.len()].copy_from_slice(bytes);
            Ok(Some(bytes.len()))
        }

        fn store(&mut self, slot: SlotId, data: &[u8]) -> Result<(), NvError> {
            match slot {
                SlotId::CertBundle => self.cert = Some(data.to_vec()),
                SlotId::AcmeAccount => self.acct = Some(data.to_vec()),
                SlotId::AppCounters => self.counter_writes += 1,
            }
            Ok(())
        }
    }

    #[test]
    fn counters_stay_in_sram_while_certs_and_acct_persist() {
        let mut nv = NoOpCountersNvStore::new_namespaced(MockNv::default(), NV_ENV_TAG_DEMO);
        let mut buf = [0u8; 64];

        // AppCounters are pure SRAM no-ops (0 backing writes, load returns None).
        nv.store(SlotId::AppCounters, b"counter-state").unwrap();
        assert_eq!(nv.load(SlotId::AppCounters, &mut buf).unwrap(), None);
        assert_eq!(nv.inner.counter_writes, 0);

        // CertBundle & AcmeAccount pass through normally.
        nv.store(SlotId::CertBundle, b"cert-der").unwrap();
        nv.store(SlotId::AcmeAccount, b"acct-json").unwrap();
        let n1 = nv.load(SlotId::CertBundle, &mut buf).unwrap().unwrap();
        assert_eq!(&buf[..n1], b"cert-der");
        let n2 = nv.load(SlotId::AcmeAccount, &mut buf).unwrap().unwrap();
        assert_eq!(&buf[..n2], b"acct-json");
    }

    #[test]
    fn staging_and_prod_namespaces_are_isolated() {
        let mut stg = NoOpCountersNvStore::new_namespaced(MockNv::default(), NV_ENV_TAG_STAGING);
        stg.store(SlotId::CertBundle, b"staging-cert").unwrap();
        stg.store(SlotId::AcmeAccount, b"https://acme-staging-v02/acct/1").unwrap();

        // Reloading under Staging succeeds (zero re-issuance across reboot).
        let raw_backing = stg.inner.clone();
        let stg_reboot = NoOpCountersNvStore::new_namespaced(raw_backing.clone(), NV_ENV_TAG_STAGING);
        let mut buf = [0u8; 64];
        let n = stg_reboot.load(SlotId::CertBundle, &mut buf).unwrap().unwrap();
        assert_eq!(&buf[..n], b"staging-cert");

        // Switching to Production ignores Staging cert AND Staging account URL,
        // even when probed with a tiny 8-byte buffer (like `is_nv_cert_bundle_empty`).
        let mut prod = NoOpCountersNvStore::new_namespaced(raw_backing, NV_ENV_TAG_PROD);
        let mut tiny_probe = [0u8; 8];
        assert_eq!(prod.load(SlotId::CertBundle, &mut tiny_probe).unwrap(), None);
        assert_eq!(prod.load(SlotId::CertBundle, &mut buf).unwrap(), None);
        assert_eq!(prod.load(SlotId::AcmeAccount, &mut buf).unwrap(), None);

        // Persisting Production cert & account reloads cleanly across Production reboots.
        prod.store(SlotId::CertBundle, b"prod-cert-longer-than-8-bytes").unwrap();
        prod.store(SlotId::AcmeAccount, b"https://acme-v02/acct/99").unwrap();
        let prod_reboot = NoOpCountersNvStore::new_namespaced(prod.inner, NV_ENV_TAG_PROD);
        assert_eq!(
            prod_reboot.load(SlotId::CertBundle, &mut tiny_probe),
            Err(NvError::BufferTooSmall)
        );
        let np = prod_reboot.load(SlotId::CertBundle, &mut buf).unwrap().unwrap();
        assert_eq!(&buf[..np], b"prod-cert-longer-than-8-bytes");
        let na = prod_reboot.load(SlotId::AcmeAccount, &mut buf).unwrap().unwrap();
        assert_eq!(&buf[..na], b"https://acme-v02/acct/99");
    }

    #[test]
    fn low7_guards_oversized_backing_len_and_empty_tagged_payload() {
        // 1. Buggy backing store returning `n > tmp.len()` must return BufferTooSmall, never panic.
        struct OversizedBackingNv;
        impl NvStore for OversizedBackingNv {
            fn load(&self, _slot: SlotId, out: &mut [u8]) -> Result<Option<usize>, NvError> {
                out[..4].copy_from_slice(&NV_ENV_TAG_PROD);
                Ok(Some(out.len() + 128))
            }
            fn store(&mut self, _slot: SlotId, _data: &[u8]) -> Result<(), NvError> {
                Ok(())
            }
        }

        let nv_over = NoOpCountersNvStore::new_namespaced(OversizedBackingNv, NV_ENV_TAG_PROD);
        let mut buf = [0u8; 64];
        assert_eq!(
            nv_over.load(SlotId::CertBundle, &mut buf),
            Err(NvError::BufferTooSmall)
        );
        assert_eq!(
            nv_over.load(SlotId::AcmeAccount, &mut buf),
            Err(NvError::BufferTooSmall)
        );

        // 2. Empty tagged payload (`n == 4`, tag only) must be treated as Ok(None).
        let mut nv_empty = NoOpCountersNvStore::new_namespaced(MockNv::default(), NV_ENV_TAG_PROD);
        nv_empty.store(SlotId::CertBundle, b"").unwrap();
        nv_empty.store(SlotId::AcmeAccount, b"").unwrap();
        assert_eq!(nv_empty.load(SlotId::CertBundle, &mut buf).unwrap(), None);
        assert_eq!(nv_empty.load(SlotId::AcmeAccount, &mut buf).unwrap(), None);
    }
}
