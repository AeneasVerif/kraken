//! Persistent P-256 TLS leaf secret loader/provisioner backed by `KeyVaultMMode`
//! (`0x603D_9000..0x603D_A000`, `"BKV1"` format with SHA-256 integrity check).
//!
//! Security invariants (`REV-1` / `REV-3` `F-01`, `F-02`, `F-11`):
//! - **Fail-closed RNG**: Zero hardcoded fallback scalar (`d = 1` deleted!). Returns
//!   `Err(CryptoError::HardwareFault)` if CSPRNG fails to yield a valid P-256 scalar.
//! - **Torn `"BKV1"` recovery (`F-11`)**: If `KeyVaultSlot::TlsLeaf` is `Corrupt` (e.g., power
//!   loss mid first-provision write) AND `cert_bundle_empty == true`, cleanly wipes via
//!   `KEYVAULT_DESTROY_MAGIC` and re-provisions once instead of stranding in ephemeral mode.
//!   If a valid `CertBundle` exists alongside a corrupt key slot, fails closed (`Err`).

use bao_traits::{CryptoError, SymCrypto};
use bao1x_p256_bio::is_valid_scalar_be;
use bao1x_rram_vault::{
    KEYVAULT_DESTROY_MAGIC, KeyVaultMMode, KeyVaultSlot, KeyVaultStatus, RramBackend,
};
use zeroize::{Zeroize, Zeroizing};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeafKeyOrigin {
    LoadedFromRram,
    ProvisionedToRram,
    RecoveredToRram,
}

#[inline]
pub fn wipe_bytes(buf: &mut [u8]) {
    buf.zeroize();
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Fail-closed random P-256 scalar generator (ZERO hardcoded fallback scalar!).
fn generate_random_p256_secret<S: SymCrypto>(
    sym: &mut S,
) -> Result<Zeroizing<[u8; 32]>, CryptoError> {
    for _ in 0..16 {
        let mut sk = Zeroizing::new([0u8; 32]);
        if sym.fill_random(&mut *sk).is_ok() && is_valid_scalar_be(&sk) {
            return Ok(sk);
        }
    }
    Err(CryptoError::HardwareFault)
}

/// Load a verified `"BKV1"` 32-byte P-256 secret from `kv` at `slot` if present, provision
/// a newly generated TRNG key when empty, or recover a torn `"BKV1"` write when
/// `allow_corrupt_recovery` is `true` (e.g., `CertBundle` is empty).
pub fn load_or_provision_key_slot<B: RramBackend, S: SymCrypto>(
    kv: &mut KeyVaultMMode<B>,
    slot: KeyVaultSlot,
    sym: &mut S,
    allow_corrupt_recovery: bool,
) -> Result<(Zeroizing<[u8; 32]>, LeafKeyOrigin), CryptoError> {
    // `NEON27-KV-01` / `LOW-4` / `MED-4`: Delegate single-read `"BKV1"` verification (magic,
    // curve, pure-SW zeroizing SHA-256 + `ct_eq`, scalar validity, and derived public-key check)
    // directly to `KeyVaultMMode::load_for_bio_signer` so raw record bytes are never exposed.
    let (status, maybe_sk) = kv
        .load_for_bio_signer(slot)
        .map_err(|_| CryptoError::HardwareFault)?;

    match (status, maybe_sk) {
        (KeyVaultStatus::Ready, Some(sk)) => {
            if !is_valid_scalar_be(&sk) {
                return Err(CryptoError::HardwareFault);
            }
            Ok((sk, LeafKeyOrigin::LoadedFromRram))
        }
        (KeyVaultStatus::Ready, None) => Err(CryptoError::HardwareFault),
        (KeyVaultStatus::Empty, _) => {
            let sk = generate_random_p256_secret(sym)?;
            if kv.provision(slot, &sk).is_err() {
                return Err(CryptoError::HardwareFault);
            }
            Ok((sk, LeafKeyOrigin::ProvisionedToRram))
        }
        (KeyVaultStatus::Corrupt, _) => {
            if !allow_corrupt_recovery {
                return Err(CryptoError::HardwareFault);
            }
            kv.destroy(slot, KEYVAULT_DESTROY_MAGIC)
                .map_err(|_| CryptoError::HardwareFault)?;
            let sk = generate_random_p256_secret(sym)?;
            if kv.provision(slot, &sk).is_err() {
                return Err(CryptoError::HardwareFault);
            }
            Ok((sk, LeafKeyOrigin::RecoveredToRram))
        }
    }
}

/// Convenience wrapper for [`KeyVaultSlot::TlsLeaf`].
pub fn load_or_provision_leaf_secret<B: RramBackend, S: SymCrypto>(
    kv: &mut KeyVaultMMode<B>,
    sym: &mut S,
    cert_bundle_empty: bool,
) -> Result<(Zeroizing<[u8; 32]>, LeafKeyOrigin), CryptoError> {
    load_or_provision_key_slot(kv, KeyVaultSlot::TlsLeaf, sym, cert_bundle_empty)
}

#[cfg(test)]
mod tests {
    use super::*;
    use bao1x_rram_vault::{KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, SimRram, SwP256Signer};
    use bao1x_zkne_sym::{Aes128CtrDrbg, ZkneSymCrypto};

    struct BrokenRngSym;
    impl SymCrypto for BrokenRngSym {
        fn fill_random(&mut self, _out: &mut [u8]) -> Result<(), CryptoError> {
            Err(CryptoError::HardwareFault)
        }
        fn sha256(&self, data: &[u8]) -> [u8; 32] {
            bao1x_zkne_sym::sha256(data)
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
    fn leaf_key_persists_identically_across_reboots_and_fails_closed_on_broken_rng() {
        let sim = SimRram::new_window(KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, 0xFF);
        let mut kv = KeyVaultMMode::new(sim);

        // Fail-closed on broken RNG (never returns hardcoded d=1!).
        let mut broken = BrokenRngSym;
        assert_eq!(
            load_or_provision_leaf_secret(&mut kv, &mut broken, true),
            Err(CryptoError::HardwareFault)
        );

        let mut sym1 = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0xAAu8; 64]));
        let (sk1, orig1) = load_or_provision_leaf_secret(&mut kv, &mut sym1, true).unwrap();
        assert_eq!(orig1, LeafKeyOrigin::ProvisionedToRram);
        let signer1 = SwP256Signer::<8>::from_secret_bytes(&sk1).unwrap();
        let pub1 = signer1.public_key_sec1();

        let mut sym2 = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x55u8; 64]));
        let (sk2, orig2) = load_or_provision_leaf_secret(&mut kv, &mut sym2, false).unwrap();
        assert_eq!(orig2, LeafKeyOrigin::LoadedFromRram);
        assert_eq!(*sk1, *sk2);
        let signer2 = SwP256Signer::<8>::from_secret_bytes(&sk2).unwrap();
        assert_eq!(signer2.public_key_sec1(), pub1);

        let digest = [0x33u8; 32];
        let sig = signer2.sign_prehash_sync(&digest).unwrap();
        assert!(SwP256Signer::<8>::verify_with_sec1(&pub1, &digest, &sig));

        drop(sk1);
        drop(sk2);
    }

    #[test]
    fn torn_bkv1_recovers_only_when_cert_bundle_is_empty() {
        let sim = SimRram::new_window(KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, 0xFF);
        let mut kv = KeyVaultMMode::new(sim);
        // Simulate torn write: write partial/corrupt BKV1 bytes into slot 0.
        kv.region_mut()
            .write_bytes(KeyVaultSlot::TlsLeaf.offset(), b"BKV1\x82\x00\x00\x00CORRUPT_TORN_WRITE")
            .unwrap();
        assert_eq!(kv.status(KeyVaultSlot::TlsLeaf).unwrap(), KeyVaultStatus::Corrupt);

        let mut sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x77u8; 64]));
        // If a CertBundle already exists, refuse to wipe (fail closed!).
        assert_eq!(
            load_or_provision_leaf_secret(&mut kv, &mut sym, false),
            Err(CryptoError::HardwareFault)
        );
        // If CertBundle is empty, recover cleanly and persist across subsequent reboot!
        let (sk_rec, orig_rec) = load_or_provision_leaf_secret(&mut kv, &mut sym, true).unwrap();
        assert_eq!(orig_rec, LeafKeyOrigin::RecoveredToRram);

        let (sk_next, orig_next) = load_or_provision_leaf_secret(&mut kv, &mut sym, false).unwrap();
        assert_eq!(orig_next, LeafKeyOrigin::LoadedFromRram);
        assert_eq!(*sk_rec, *sk_next);

        drop(sk_rec);
        drop(sk_next);
    }

    #[test]
    fn loaded_key_performs_single_rram_read_and_all_zero_slot_is_empty() {
        use bao1x_rram_vault::{RRAM_WORD_SIZE, RramError};
        use core::cell::Cell;

        struct CountingRram {
            inner: SimRram,
            reads: Cell<usize>,
        }
        impl RramBackend for CountingRram {
            fn read_raw(&self, addr: u32, dst: &mut [u8]) -> Result<(), RramError> {
                self.reads.set(self.reads.get() + 1);
                self.inner.read_raw(addr, dst)
            }
            fn write_word32_raw(
                &mut self,
                addr: u32,
                word: &[u8; RRAM_WORD_SIZE],
            ) -> Result<(), RramError> {
                self.inner.write_word32_raw(addr, word)
            }
        }

        // Verify all-0x00 slot is classified as Empty and provisioned cleanly.
        let sim_zero = CountingRram {
            inner: SimRram::new_window(KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, 0x00),
            reads: Cell::new(0),
        };
        let mut kv = KeyVaultMMode::new(sim_zero);
        let mut sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0xBBu8; 64]));
        let (sk1, orig1) = load_or_provision_leaf_secret(&mut kv, &mut sym, false).unwrap();
        assert_eq!(orig1, LeafKeyOrigin::ProvisionedToRram);

        // Reset read counter and verify `LoadedFromRram` reads RRAM strictly ONCE (`LOW-4`).
        kv.region().backend().reads.set(0);
        let (sk2, orig2) = load_or_provision_leaf_secret(&mut kv, &mut sym, false).unwrap();
        assert_eq!(orig2, LeafKeyOrigin::LoadedFromRram);
        assert_eq!(*sk1, *sk2);
        assert_eq!(kv.region().backend().reads.get(), 1);
    }
}
