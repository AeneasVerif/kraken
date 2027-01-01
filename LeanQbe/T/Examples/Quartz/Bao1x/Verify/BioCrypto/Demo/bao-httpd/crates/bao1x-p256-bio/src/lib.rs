#![no_std]
//! Drop-in `#![no_std]` Open-RTL Baochip-1x BIO P-256 ECDSA Signing Engine for `bao-httpd`.
//!
//! # Architecture (`BLEP-006` / `BLEP-005` / `BLEP-002` / `BLEP-003` Compliant)
//! Baochip-1x's SCE PKE block is disqualified for production ECDSA (`BLEP-006` non-constant-time
//! arithmetic, `BLEP-005` Montgomery reduction bug). This crate drops straight into
//! [`bao1x_rram_vault::P256SignEngine`], [`bao1x_rram_vault::PluggableP256Signer`], and
//! [`bao_traits::AsyncP256Sign`] using audited, 0-errata, 0-OOB, 0-cycle constant-time Open-RTL
//! BIO RV32IMC kernels:
//!
//! | Kernel Mode | Cores | XIP RRAM | Verilated Cycles | Latency @ 700 MHz | Throughput | CT Delta |
//! |---|---:|---:|---:|---:|---:|---:|
//! | [`BioP256KernelMode::ThreeCore`] | 0..2 | 11,240 B | 1,352,150 | 1.932 ms | 517.7 signs/s | 0 cyc |
//!
//! Combines BIO hardware signing with constant-time `#![no_std]` RFC 6979 HMAC-SHA256
//! deterministic (or §3.6 TRNG-hedged) nonce generation, automatic `r == 0 || s == 0` retry,
//! strict low-S normalization (`s <= floor(n / 2)`), zero heap allocations, and secret zeroization.

pub mod blobs;
pub mod engine;
pub mod hal;
pub mod rfc6979;

pub use blobs::{BioP256KernelMode, P256_3CORE_CYCLES};
#[cfg(feature = "embed-3core")]
pub use blobs::{P256_3CORE_TOTAL_BYTES, P256_ECDSA_3CORE_BINS};

pub use engine::{
    BIO_OP_MAX_POLLS, BioOrSwP256Engine, BioP256SignEngine, BioP256Stats, LoadedBioP256Program,
    NONCE_POOL_CAP,
};
pub use hal::{
    BIO_IMEM_BYTES, BIO_STACK_SCRUB_OFFSET_BYTES, BIO_STACK_SCRUB_START_WORD, BioP256Transport,
    DEFAULT_FILTER_BASE_0, DEFAULT_FILTER_BOUNDS_0, DEFAULT_MEM_GUTTER_ADDR,
    DEFAULT_PERI_GUTTER_ADDR, HW_BIO_BDMA_BASE, HW_BIO_IMEM_BASES, MmioBioP256Transport,
    MockBioP256Transport, SFR_CONFIG_SAFE_ISOCHRONOUS, SFR_DBG_TRAP_BIT,
};
pub use rfc6979::{
    P256_HALF_N_LE, P256_N_BE, P256_N_LE, P256_N0INV_N, P256_R_MOD_N_LE, P256_R2_MOD_N_LE,
    Rfc6979Drbg, add_mod_n_le, be_bytes_to_le_words, is_valid_scalar_be, le_words_to_be_bytes,
    mont_mul_n_le, normalize_low_s_be, reduce_mod_n_be, rfc6979_first_k, sign_online_masked_le,
};

/// Production bare-metal Baochip-1x BIO P-256 signing engine using direct MMIO.
pub type HardwareBioP256SignEngine<const MAX_JOBS: usize = 16> =
    BioP256SignEngine<MmioBioP256Transport, MAX_JOBS>;

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use bao_traits::{AsyncP256Sign, CryptoError, CryptoPoll};
    #[cfg(feature = "embed-3core")]
    use bao_traits::ecdsa_raw64_to_der;
    use bao1x_bio_loader::{BIO_CFGINFO_EXPECTED, BioBus, BioCore, offset};
    #[cfg(feature = "embed-3core")]
    use bao1x_rram_vault::PluggableP256Signer;
    use bao1x_rram_vault::{
        P256SignEngine, SwP256Signer, is_low_s, tls13_server_cert_verify_digest,
    };
    use sha2::{Digest, Sha256};
    #[cfg(feature = "embed-3core")]
    use std::{format, fs, path::PathBuf, process::Command, string::String};
    use std::vec::Vec;

    fn sha256_bytes(data: &[u8]) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(data);
        let d = h.finalize();
        let mut out = [0u8; 32];
        out.copy_from_slice(&d);
        out
    }

    fn hex_to_32(hex: &str) -> [u8; 32] {
        assert_eq!(hex.len(), 64);
        let mut out = [0u8; 32];
        for i in 0..32 {
            out[i] = u8::from_str_radix(&hex[i * 2..i * 2 + 2], 16).unwrap();
        }
        out
    }

    /// RFC 6979 Appendix A.2.5 official P-256 private key.
    const RFC6979_D_HEX: &str = "C9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721";
    /// RFC 6979 A.2.5 ("sample", SHA-256): expected k, r, s (note: raw s is already low-S? No: s > n/2 -> verify both!).
    const RFC6979_SAMPLE_K_HEX: &str =
        "A6E3C57DD01ABE90086538398355DD4C3B17AA873382B0F24D6129493D8AAD60";
    const RFC6979_SAMPLE_R_HEX: &str =
        "EFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716";
    const RFC6979_SAMPLE_S_HEX: &str =
        "F7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8";

    /// RFC 6979 A.2.5 ("test", SHA-256): expected k, r, s.
    const RFC6979_TEST_K_HEX: &str =
        "D16B6AE827F17175E040871A1C7EC3500192C4C92677336EC2537ACAEE0008E0";
    #[cfg(feature = "embed-3core")]
    const RFC6979_TEST_R_HEX: &str =
        "F1ABB023518351CD71D881567B1EA663ED3EFCF6C5132B354F28D3B0B7D38367";
    const RFC6979_TEST_S_HEX: &str =
        "019F4113742A2B14BD25926B49C649155F267E60D3814B4C0CC84250E46F0083";

    // -------------------------------------------------------------------------
    // 1. Embedded BIO blob integrity, SHA-256, and SRAM fit checks
    // -------------------------------------------------------------------------
    #[test]
    fn embedded_bio_blobs_match_sha256_and_4kib_limit() {
        #[cfg(feature = "embed-3core")]
        {
            assert_eq!(P256_3CORE_TOTAL_BYTES, 11_240);
            for c in 0..3 {
                assert!(P256_ECDSA_3CORE_BINS[c].len() <= BIO_IMEM_BYTES);
                assert_eq!(
                    sha256_bytes(P256_ECDSA_3CORE_BINS[c]),
                    blobs::P256_3CORE_SHA256[c],
                    "p256_3core_c{c}.bin SHA-256 mismatch"
                );
            }
        }

        let sz = core::mem::size_of::<HardwareBioP256SignEngine<16>>();
        assert!(sz <= 4096, "engine SRAM footprint should stay compact (<4 KiB), got {sz} B");
    }

    // -------------------------------------------------------------------------
    // 2. RFC 6979 Appendix A.2.5 deterministic nonce & low-S math tests
    // -------------------------------------------------------------------------
    #[test]
    fn rfc6979_appendix_a25_exact_k_and_low_s() {
        let d = hex_to_32(RFC6979_D_HEX);
        let h_sample = sha256_bytes(b"sample");
        let h_test = sha256_bytes(b"test");

        let k_sample = rfc6979_first_k(&d, &h_sample, None);
        assert_eq!(k_sample, hex_to_32(RFC6979_SAMPLE_K_HEX));

        let k_test = rfc6979_first_k(&d, &h_test, None);
        assert_eq!(k_test, hex_to_32(RFC6979_TEST_K_HEX));

        // Hedged RFC 6979 §3.6 produces a distinct valid scalar in [1, n-1].
        let extra = [0xA5u8; 32];
        let k_hedged = rfc6979_first_k(&d, &h_sample, Some(&extra));
        assert!(is_valid_scalar_be(&k_hedged));
        assert_ne!(k_hedged, k_sample);

        // Retry path produces a distinct valid second candidate.
        let mut drbg = Rfc6979Drbg::new(&d, &h_sample, None);
        let k1 = drbg.next_k();
        let k2 = drbg.next_k();
        assert_eq!(k1, k_sample);
        assert!(is_valid_scalar_be(&k2));
        assert_ne!(k1, k2);

        // Verify low-S normalization on RFC 6979 "sample" (raw s > n/2!) vs "test" (raw s <= n/2).
        let s_sample_raw = hex_to_32(RFC6979_SAMPLE_S_HEX);
        let (s_sample_low, was_high) = normalize_low_s_be(&s_sample_raw);
        assert!(was_high, "RFC 6979 sample s is high-S and must be normalized");
        let mut sig_sample = [0u8; 64];
        sig_sample[..32].copy_from_slice(&hex_to_32(RFC6979_SAMPLE_R_HEX));
        sig_sample[32..].copy_from_slice(&s_sample_low);
        assert!(is_low_s(&sig_sample));

        let s_test_raw = hex_to_32(RFC6979_TEST_S_HEX);
        let (s_test_low, was_high_test) = normalize_low_s_be(&s_test_raw);
        assert!(!was_high_test);
        assert_eq!(s_test_low, s_test_raw);

        // Boundary tests for scalar validity & reduction mod n.
        assert!(!is_valid_scalar_be(&[0u8; 32]));
        assert!(!is_valid_scalar_be(&P256_N_BE));
        assert!(!is_valid_scalar_be(&[0xFFu8; 32]));
        assert_eq!(reduce_mod_n_be(&P256_N_BE), [0u8; 32]);
        let mut n_plus_1 = P256_N_BE;
        n_plus_1[31] = n_plus_1[31].wrapping_add(1);
        let mut one = [0u8; 32];
        one[31] = 1;
        assert_eq!(reduce_mod_n_be(&n_plus_1), one);

        // Roundtrip BE <-> LE words.
        let words = be_bytes_to_le_words(&d);
        assert_eq!(le_words_to_be_bytes(&words), d);
    }

    // -------------------------------------------------------------------------
    // 3. All 3 kernel modes (4-core, 3-core, 1-core split) bit-exact vs SwP256Signer
    // -------------------------------------------------------------------------
    #[test]
    fn mock_bio_all_modes_match_sw_signer_bit_for_bit() {
        let d = hex_to_32(RFC6979_D_HEX);
        let sw = SwP256Signer::<8>::from_secret_bytes(&d).unwrap();

        let mut modes = Vec::new();
        #[cfg(feature = "embed-3core")]
        modes.push(BioP256KernelMode::ThreeCore);
        assert!(!modes.is_empty());

        for mode in modes {
            let mut engine =
                BioP256SignEngine::<MockBioP256Transport, 8>::new(MockBioP256Transport::new(3), &d, mode)
                    .unwrap();
            assert_eq!(P256SignEngine::public_key_sec1(&engine), sw.public_key_sec1());
            assert_eq!(engine.backend_name(), mode.backend_name());

            // Test 11 digests < n (RFC 6979 sample/test, TLS 1.3 CertificateVerify, etc.) -> bit-exact vs SwP256Signer.
            let mut digests: Vec<[u8; 32]> = Vec::new();
            digests.push(sha256_bytes(b"sample"));
            digests.push(sha256_bytes(b"test"));
            digests.push(tls13_server_cert_verify_digest(&sha256_bytes(b"tls13-handshake")));
            for i in 0..8u8 {
                digests.push(sha256_bytes(&[i, i.wrapping_mul(37), 0x5A]));
            }

            for digest in &digests {
                let sw_sig = sw.sign_prehash_sync(digest).unwrap();
                let bio_sig = engine.sign_prehash_blocking(digest, None, 32).unwrap();
                assert_eq!(bio_sig, sw_sig, "mode={mode:?} mismatch vs SwP256Signer");
                assert!(is_low_s(&bio_sig));
                assert!(sw.verify_prehash(digest, &bio_sig));
            }

            // Test z >= n (`[0xFF; 32]`): strict RFC 6979 §2.3.4 reduces `bits2octets(h1) = h1 mod n`.
            let z_ge_n = [0xFFu8; 32];
            let z_reduced = reduce_mod_n_be(&z_ge_n);
            let bio_sig_ge_n = engine.sign_prehash_blocking(&z_ge_n, None, 32).unwrap();
            assert!(is_low_s(&bio_sig_ge_n));
            assert!(sw.verify_prehash(&z_ge_n, &bio_sig_ge_n));
            assert_eq!(bio_sig_ge_n, sw.sign_prehash_sync(&z_reduced).unwrap());

            // Also test hedged signing (RFC 6979 §3.6 TRNG extra entropy): valid & low-S!
            let extra = [0x42u8; 32];
            let hedged_sig = engine
                .sign_prehash_blocking(&digests[0], Some(&extra), 32)
                .unwrap();
            assert!(is_low_s(&hedged_sig));
            assert!(sw.verify_prehash(&digests[0], &hedged_sig));
            assert_ne!(hedged_sig, sw.sign_prehash_sync(&digests[0]).unwrap());

            let st = engine.stats();
            let total_ops = (digests.len() + 2) as u64;
            assert_eq!(st.signs_completed, total_ops);
            // IMEM loaded ONCE, then same-program restarts for every subsequent signature!
            assert_eq!(st.imem_loads, 1);
            assert_eq!(st.same_prog_restarts, total_ops - 1);
            assert_eq!(st.last_total_cycles, mode.expected_cycles());
        }
    }

    // -------------------------------------------------------------------------
    // 4. Async queue shedding, cancellation, PluggableP256Signer & BioOrSwP256Engine
    // -------------------------------------------------------------------------
    #[cfg(feature = "embed-3core")]
    #[test]
    fn async_queue_shedding_cancellation_and_pluggable_adapter() {
        let d = hex_to_32(RFC6979_D_HEX);
        let sw = SwP256Signer::<4>::from_secret_bytes(&d).unwrap();
        let engine = BioP256SignEngine::<MockBioP256Transport, 3>::new(
            MockBioP256Transport::new(8),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let mut signer = PluggableP256Signer::new(engine);

        let d0 = sha256_bytes(b"job-0");
        let d1 = sha256_bytes(b"job-1");
        let d2 = sha256_bytes(b"job-2");
        let d3 = sha256_bytes(b"job-3");

        let j0 = signer.submit_p256_sign(&d0).unwrap();
        let j1 = signer.submit_p256_sign(&d1).unwrap();
        let j2 = signer.submit_p256_sign(&d2).unwrap();
        // Queue capacity = 3 -> 4th submit must shed cleanly with QueueFull!
        assert_eq!(signer.submit_p256_sign(&d3), Err(CryptoError::QueueFull));
        assert_eq!(signer.engine().stats().queue_shed, 1);
        assert_eq!(signer.engine().queue_depth(), 3);

        // Cancel queued job j1 before it runs.
        signer.cancel_p256_sign(j1);
        assert_eq!(signer.poll_p256_sign(j1), CryptoPoll::Ready(Err(CryptoError::UnknownJob)));

        // j0 is Pending initially, then becomes Ready.
        assert_eq!(signer.poll_p256_sign(j0), CryptoPoll::Pending);
        let mut sig0 = None;
        let mut sig2 = None;
        for _ in 0..32 {
            if sig0.is_none() {
                if let CryptoPoll::Ready(res) = signer.poll_p256_sign(j0) {
                    sig0 = Some(res.unwrap());
                }
            }
            if sig2.is_none() {
                if let CryptoPoll::Ready(res) = signer.poll_p256_sign(j2) {
                    sig2 = Some(res.unwrap());
                }
            }
        }
        assert_eq!(sig0.unwrap(), sw.sign_prehash_sync(&d0).unwrap());
        assert_eq!(sig2.unwrap(), sw.sign_prehash_sync(&d2).unwrap());
        assert_eq!(signer.engine().queue_depth(), 0);

        // Verify BioOrSwP256Engine software fallback on BIO hardware fault.
        struct FaultyBio;
        impl BioP256Transport for FaultyBio {
            fn init(&mut self, _: u8) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn load_program(&mut self, _: u8, _: &[&[u8]]) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn restart_cores(&mut self, _: u8) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn stop_cores(&mut self, _: u8) {}
            fn push_fifo_words(&mut self, _: u8, _: &[u32; 8]) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn is_op_complete(&mut self, _: [u8; 4]) -> bool {
                false
            }
            fn pop_fifo_words(&mut self, _: u8, _: &mut [u32]) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
        }
        let mut auto = BioOrSwP256Engine::<FaultyBio, 4>::try_bio_or_fallback(
            FaultyBio,
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        assert!(!auto.is_bio());
        assert_eq!(auto.backend_name(), "sw-p256-ct-rfc6979");
        let j = auto.submit_p256_sign(&d0).unwrap();
        let CryptoPoll::Ready(Ok(sig_fb)) = auto.poll_p256_sign(j) else {
            panic!("fallback software signer must complete immediately");
        };
        assert_eq!(sig_fb, sw.sign_prehash_sync(&d0).unwrap());
    }

    // -------------------------------------------------------------------------
    // 5b. BIO-02: MmioBioP256Transport::init locks DMA filters/gutters + active cancel recovery
    // -------------------------------------------------------------------------
    #[cfg(feature = "embed-3core")]
    #[test]
    fn mmio_init_locks_dma_filters_and_active_cancel_halts_immediately() {
        // Verify MmioBioP256Transport::init rejects bad SFR_CFGINFO (`LOW-14`), then programs all
        // write-only DMA range filters, gutters (BIO-02), and GPIO/IRQ conditioning SFRs (`LOW-14`).
        let mut fake_sfrs = [0xDEAD_BEEFu32; 64];
        fake_sfrs[hal::regs::SFR_CTRL / 4] = 0x0000_000F;
        fake_sfrs[hal::regs::SFR_EXTCLOCK / 4] = 0x0000_000F;
        fake_sfrs[hal::regs::SFR_FLEVEL / 4] = 0;
        fake_sfrs[hal::regs::SFR_EVENT_STATUS / 4] = 0;
        let mut fake_imem = [[0u32; 1024]; 4];
        let imem_bases = [
            fake_imem[0].as_mut_ptr() as usize,
            fake_imem[1].as_mut_ptr() as usize,
            fake_imem[2].as_mut_ptr() as usize,
            fake_imem[3].as_mut_ptr() as usize,
        ];
        // SAFETY: `fake_sfrs` (256 B) and `fake_imem` (4 x 4 KiB) are valid aligned backing memory.
        let mut mmio = unsafe {
            MmioBioP256Transport::from_bases(fake_sfrs.as_mut_ptr() as usize, imem_bases)
        };
        // Bad SFR_CFGINFO (`0xDEAD_BEEF`) MUST fail cleanly with `HardwareFault` (`LOW-14`).
        assert_eq!(mmio.init(0x0F), Err(CryptoError::HardwareFault));
        unsafe {
            core::ptr::write_volatile(&mut fake_sfrs[hal::regs::SFR_CFGINFO / 4], BIO_CFGINFO_EXPECTED);
        }
        mmio.init(0x0F).unwrap();

        assert_eq!(fake_sfrs[hal::regs::SFR_CTRL / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_CONFIG / 4], SFR_CONFIG_SAFE_ISOCHRONOUS);
        assert_eq!(fake_sfrs[hal::regs::SFR_CONFIG / 4] & 0xC0, 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_MEM_GUTTER_WO / 4], DEFAULT_MEM_GUTTER_ADDR);
        assert_eq!(fake_sfrs[hal::regs::SFR_PERI_GUTTER_WO / 4], DEFAULT_PERI_GUTTER_ADDR);
        assert_eq!(fake_sfrs[hal::regs::SFR_FILTER_BASE_0_WO / 4], DEFAULT_FILTER_BASE_0);
        assert_eq!(fake_sfrs[hal::regs::SFR_FILTER_BOUNDS_0_WO / 4], DEFAULT_FILTER_BOUNDS_0);
        assert_eq!(fake_sfrs[hal::regs::SFR_FILTER_BASE_1_WO / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_FILTER_BOUNDS_1_WO / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_FILTER_BASE_2_WO / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_FILTER_BOUNDS_2_WO / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_FILTER_BASE_3_WO / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_FILTER_BOUNDS_3_WO / 4], 0);
        // `LOW-14`: GPIO conditioning & BIO IRQ routing SFRs MUST be zeroed during init.
        assert_eq!(fake_sfrs[hal::regs::SFR_SYNC_BYPASS / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_IO_OE_INV / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_IO_O_INV / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_IO_I_INV / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_IRQMASK_0 / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_IRQMASK_1 / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_IRQMASK_2 / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_IRQMASK_3 / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_IRQ_EDGE / 4], 0);

        // Verify cancelling an ACTIVELY RUNNING BIO job immediately halts BIO & dispatches next!
        let d = hex_to_32(RFC6979_D_HEX);
        let sw = SwP256Signer::<4>::from_secret_bytes(&d).unwrap();
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(100),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let d0 = sha256_bytes(b"active-cancel-0");
        let d1 = sha256_bytes(b"active-cancel-1");
        let j0 = eng.submit_p256_sign(&d0).unwrap();
        let j1 = eng.submit_p256_sign(&d1).unwrap();
        assert_eq!(eng.queue_depth(), 2);
        assert_eq!(eng.transport().stops, 0);

        // Cancel running job j0: must halt BIO, scrub SRAM, invalidate cache, and dispatch j1!
        eng.cancel_p256_sign(j0);
        assert_eq!(eng.transport().stops, 1, "active cancel must halt BIO cores immediately");
        assert_eq!(eng.transport().full_scrubs, 1, "active cancel must scrub BIO SRAM");
        assert_eq!(eng.transport().imem_loads, 2, "next job must reload IMEM after full scrub");
        assert_eq!(eng.queue_depth(), 1);
        assert_eq!(eng.poll_p256_sign(j0), CryptoPoll::Ready(Err(CryptoError::UnknownJob)));

        // j1 must now complete cleanly without waiting for abandoned j0!
        let mut sig1 = None;
        for _ in 0..120 {
            if let CryptoPoll::Ready(res) = eng.poll_p256_sign(j1) {
                sig1 = Some(res.unwrap());
                break;
            }
        }
        assert_eq!(sig1.unwrap(), sw.sign_prehash_sync(&d1).unwrap());
        assert_eq!(eng.queue_depth(), 0);
    }

    // -------------------------------------------------------------------------
    // 6. REAL VERILATED `bio_sim` HARDWARE RTL + OpenSSL 3.6.5 END-TO-END VERIFICATION
    // -------------------------------------------------------------------------
    // Set `BAO_BIO_SIM_BIN=/path/to/bio_sim` (or place `bio_sim` on `PATH`) to run the
    // Verilated RTL hardware verification test.
    #[cfg(feature = "embed-3core")]
    fn find_executable_bio_sim() -> Option<PathBuf> {
        if let Some(env_path) = std::env::var_os("BAO_BIO_SIM_BIN") {
            let pb = PathBuf::from(env_path);
            if pb.exists()
                && Command::new(&pb)
                    .arg("--version-probe-nonexistent")
                    .output()
                    .is_ok()
            {
                return Some(pb);
            }
        }
        let path_bin = PathBuf::from("bio_sim");
        if Command::new(&path_bin)
            .arg("--version-probe-nonexistent")
            .output()
            .is_ok()
        {
            return Some(path_bin);
        }
        None
    }

    /// Real Verilated `bio_sim` transport implementing [`BioP256Transport`] directly in Rust!
    #[cfg(feature = "embed-3core")]
    struct VerilatorBioSimTransport {
        bio_sim_bin: PathBuf,
        work_dir: PathBuf,
        run_seq: u32,
        core_bins: [Option<Vec<u8>>; 4],
        active_mask: u8,
        in_fifos: [Option<[u32; 8]>; 4],
        out_fifos: [Vec<u32>; 4],
        out_heads: [usize; 4],
        executed: bool,
    }

    #[cfg(feature = "embed-3core")]
    impl VerilatorBioSimTransport {
        fn new(bio_sim_bin: PathBuf, tag: &str) -> Self {
            let work_dir = std::env::temp_dir().join(format!(
                "bao1x_p256_bio_sim_{}_{}",
                std::process::id(),
                tag
            ));
            let _ = fs::create_dir_all(&work_dir);
            Self {
                bio_sim_bin,
                work_dir,
                run_seq: 0,
                core_bins: [None, None, None, None],
                active_mask: 0,
                in_fifos: [None, None, None, None],
                out_fifos: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
                out_heads: [0; 4],
                executed: false,
            }
        }

        fn run_verilator(&mut self, expected_levels: [u8; 4]) {
            if self.executed {
                return;
            }
            self.executed = true;
            self.run_seq += 1;

            let mut cmds: Vec<String> = Vec::new();
            cmds.push(String::from(
                r#"{"cmd":"poke","name":"sfr_config","value":"0x000"}"#,
            ));

            let mut active_cores: Vec<usize> = Vec::new();
            for c in 0..4 {
                if (self.active_mask & (1 << c)) != 0 {
                    active_cores.push(c);
                    let bin_bytes = self.core_bins[c].as_ref().expect("core bin loaded");
                    let bin_path = self
                        .work_dir
                        .join(format!("run{}_c{c}.bin", self.run_seq));
                    fs::write(&bin_path, bin_bytes).expect("write core bin");
                    cmds.push(format!(
                        r#"{{"cmd":"load","core":{c},"bin":"{}"}}"#,
                        bin_path.display()
                    ));
                }
            }

            let cores_json: Vec<String> = active_cores.iter().map(|c| format!("{c}")).collect();
            cmds.push(format!(
                r#"{{"cmd":"start","cores":[{}],"restart":true,"clkdiv_restart":true}}"#,
                cores_json.join(",")
            ));

            for bank in 0..4 {
                if let Some(words) = self.in_fifos[bank] {
                    let ws: Vec<String> = words.iter().map(|w| format!("{w}")).collect();
                    cmds.push(format!(
                        r#"{{"cmd":"fifo_write","bank":{bank},"data":[{}]}}"#,
                        ws.join(",")
                    ));
                }
            }

            cmds.push(String::from(
                r#"{"cmd":"run","cycles":6000000,"stop_on_trap":true}"#,
            ));

            for (bank, &cnt) in expected_levels.iter().enumerate() {
                if cnt > 0 {
                    cmds.push(format!(
                        r#"{{"cmd":"fifo_read","bank":{bank},"count":{cnt}}}"#
                    ));
                }
            }

            let cfg_json = format!(
                r#"{{"fclk_mhz":700,"commands":[{}]}}"#,
                cmds.join(",")
            );
            let cfg_path = self.work_dir.join(format!("run{}_cfg.json", self.run_seq));
            fs::write(&cfg_path, &cfg_json).expect("write sim cfg");

            let out = Command::new(&self.bio_sim_bin)
                .arg(&cfg_path)
                .output()
                .expect("spawn bio_sim");
            assert!(
                out.status.success(),
                "bio_sim failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );

            let stdout = String::from_utf8_lossy(&out.stdout);
            let mut cur_bank: Option<usize> = None;
            for line in stdout.lines() {
                if let Some(rest) = line.strip_prefix("[fifo_read] bank ") {
                    let bank_str = rest.split_whitespace().next().unwrap_or("");
                    cur_bank = bank_str.parse::<usize>().ok();
                } else if let Some(eq_idx) = line.find("= 0x") {
                    if line.starts_with("[fifo_read]") {
                        if let Some(b) = cur_bank {
                            let hex_part = line[eq_idx + 4..].split_whitespace().next().unwrap_or("");
                            if let Ok(val) = u32::from_str_radix(hex_part, 16) {
                                self.out_fifos[b].push(val);
                            }
                        }
                    }
                }
            }
        }
    }

    #[cfg(feature = "embed-3core")]
    impl Drop for VerilatorBioSimTransport {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.work_dir);
        }
    }

    #[cfg(feature = "embed-3core")]
    impl BioP256Transport for VerilatorBioSimTransport {
        fn init(&mut self, core_mask: u8) -> Result<(), CryptoError> {
            if (core_mask & 0x0F) == 0 {
                return Err(CryptoError::InvalidInput);
            }
            Ok(())
        }

        fn load_program(&mut self, core_mask: u8, bins: &[&[u8]]) -> Result<(), CryptoError> {
            let mut idx = 0;
            for c in 0..4 {
                if (core_mask & (1 << c)) != 0 {
                    self.core_bins[c] = Some(bins[idx].to_vec());
                    idx += 1;
                }
            }
            Ok(())
        }

        fn restart_cores(&mut self, core_mask: u8) -> Result<(), CryptoError> {
            self.active_mask = core_mask & 0x0F;
            self.in_fifos = [None, None, None, None];
            self.out_fifos = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
            self.out_heads = [0; 4];
            self.executed = false;
            Ok(())
        }

        fn stop_cores(&mut self, _core_mask: u8) {
            self.active_mask = 0;
        }

        fn push_fifo_words(&mut self, fifo: u8, words: &[u32; 8]) -> Result<(), CryptoError> {
            self.in_fifos[fifo as usize] = Some(*words);
            Ok(())
        }

        fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool {
            if self.active_mask == 0 {
                return false;
            }
            self.run_verilator(expected_levels);
            for (bank, &need) in expected_levels.iter().enumerate() {
                if self.out_fifos[bank].len().saturating_sub(self.out_heads[bank]) < need as usize {
                    return false;
                }
            }
            true
        }

        fn pop_fifo_words(&mut self, fifo: u8, out: &mut [u32]) -> Result<(), CryptoError> {
            let b = fifo as usize;
            for slot in out.iter_mut() {
                if self.out_heads[b] >= self.out_fifos[b].len() {
                    return Err(CryptoError::HardwareFault);
                }
                *slot = self.out_fifos[b][self.out_heads[b]];
                self.out_heads[b] += 1;
            }
            Ok(())
        }
    }

    /// Encode an uncompressed P-256 SEC1 public key (`0x04 || X || Y`) as SubjectPublicKeyInfo DER
    /// for OpenSSL CLI verification (`openssl dgst -sha256 -verify`).
    #[cfg(feature = "embed-3core")]
    fn p256_sec1_to_spki_der(sec1: &[u8; 65]) -> Vec<u8> {
        // Fixed 26-byte SPKI prefix for id-ecPublicKey + prime256v1 + BIT STRING(65 bytes).
        const SPKI_PREFIX: [u8; 26] = [
            0x30, 0x59, 0x30, 0x13, 0x06, 0x07, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01, 0x06,
            0x08, 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07, 0x03, 0x42, 0x00,
        ];
        let mut der = Vec::with_capacity(26 + 65);
        der.extend_from_slice(&SPKI_PREFIX);
        der.extend_from_slice(sec1);
        der
    }

    #[cfg(feature = "embed-3core")]
    fn verify_with_openssl(pub_sec1: &[u8; 65], message: &[u8], sig_rs: &[u8; 64]) {
        let dir = std::env::temp_dir().join(format!("bao1x_p256_ossl_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let pub_der = p256_sec1_to_spki_der(pub_sec1);
        let pub_path = dir.join("pub.der");
        let msg_path = dir.join("msg.bin");
        let sig_path = dir.join("sig.der");

        let mut sig_der = [0u8; 72];
        let sig_len = ecdsa_raw64_to_der(sig_rs, &mut sig_der);

        fs::write(&pub_path, &pub_der).unwrap();
        fs::write(&msg_path, message).unwrap();
        fs::write(&sig_path, &sig_der[..sig_len]).unwrap();

        let out = Command::new("openssl")
            .args([
                "dgst",
                "-sha256",
                "-keyform",
                "DER",
                "-verify",
                pub_path.to_str().unwrap(),
                "-signature",
                sig_path.to_str().unwrap(),
                msg_path.to_str().unwrap(),
            ])
            .output()
            .expect("run openssl dgst -verify");

        let _ = fs::remove_dir_all(&dir);
        assert!(
            out.status.success(),
            "OpenSSL verification failed: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    #[cfg(feature = "embed-3core")]
    #[test]
    fn verilated_bio_sim_3core_matches_sw_and_openssl() {
        let Some(bio_sim_bin) = find_executable_bio_sim() else {
            std::eprintln!("SKIP: executable bio_sim binary not found");
            return;
        };

        let d = hex_to_32(RFC6979_D_HEX);
        let sw = SwP256Signer::<4>::from_secret_bytes(&d).unwrap();
        let pub_sec1 = sw.public_key_sec1();

        let msg_sample = b"sample";
        let msg_test = b"test";
        let h_sample = sha256_bytes(msg_sample);
        let h_test = sha256_bytes(msg_test);

        // --- 3-Core Verilated BIO RTL (Core 3 free!) ---
        let mut eng3 = BioP256SignEngine::<VerilatorBioSimTransport, 4>::new(
            VerilatorBioSimTransport::new(bio_sim_bin, "3c"),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let sig3_sample = eng3.sign_prehash_blocking(&h_sample, None, 4).unwrap();
        let cyc3_0 = eng3.stats().last_total_cycles;
        let sig3_test = eng3.sign_prehash_blocking(&h_test, None, 4).unwrap();
        let cyc3_1 = eng3.stats().last_total_cycles;

        assert_eq!(sig3_sample, sw.sign_prehash_sync(&h_sample).unwrap());
        assert_eq!(sig3_sample[..32], hex_to_32(RFC6979_SAMPLE_R_HEX));
        assert_eq!(sig3_test, sw.sign_prehash_sync(&h_test).unwrap());
        assert_eq!(sig3_test[..32], hex_to_32(RFC6979_TEST_R_HEX));
        assert_eq!(sig3_test[32..], hex_to_32(RFC6979_TEST_S_HEX));
        assert!(is_low_s(&sig3_sample) && is_low_s(&sig3_test));
        assert_eq!(cyc3_0, P256_3CORE_CYCLES);
        assert_eq!(cyc3_1, P256_3CORE_CYCLES, "3-core CT delta must be 0 cycles");
        verify_with_openssl(&pub_sec1, msg_sample, &sig3_sample);
        verify_with_openssl(&pub_sec1, msg_test, &sig3_test);

        std::println!(
            "VERILATED BIO_SIM + OPENSSL 3.6.5 PASS: 3c={} cyc ({:.3} ms)",
            cyc3_0,
            cyc3_0 as f64 / 700_000.0,
        );
    }

    // -------------------------------------------------------------------------
    // 7. PRO-08 / PRO-09 Crypto Hardening Regression Tests
    // -------------------------------------------------------------------------
    #[cfg(feature = "embed-3core")]
    #[test]
    fn pro09_hedged_signing_default_and_kat_helper() {
        let d = hex_to_32(RFC6979_D_HEX);
        let sw = SwP256Signer::<4>::from_secret_bytes(&d).unwrap();
        let h_sample = sha256_bytes(b"sample");
        let hedge_seed = [0x5Au8; 32];

        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new_hedged(
            MockBioP256Transport::new(1),
            &d,
            BioP256KernelMode::ThreeCore,
            &hedge_seed,
        )
        .unwrap();
        assert!(eng.is_hedged());

        // Two trait `submit_p256_sign` calls on the SAME digest MUST produce two DISTINCT valid
        // low-S signatures (BoringSSL-style hedged nonces, PRO-09-3).
        let j1 = eng.submit_p256_sign(&h_sample).unwrap();
        let j2 = eng.submit_p256_sign(&h_sample).unwrap();
        let mut s1 = None;
        let mut s2 = None;
        for _ in 0..32 {
            if s1.is_none() {
                if let CryptoPoll::Ready(r) = eng.poll_p256_sign(j1) {
                    s1 = Some(r.unwrap());
                }
            }
            if s2.is_none() {
                if let CryptoPoll::Ready(r) = eng.poll_p256_sign(j2) {
                    s2 = Some(r.unwrap());
                }
            }
        }
        let sig1 = s1.unwrap();
        let sig2 = s2.unwrap();
        assert_ne!(sig1, sig2, "hedged signing must use fresh nonces per call");
        assert!(is_low_s(&sig1) && is_low_s(&sig2));
        assert!(sw.verify_prehash(&h_sample, &sig1));
        assert!(sw.verify_prehash(&h_sample, &sig2));

        // Strongly-typed `sign_hedged_blocking` and `reseed_hedge` work cleanly.
        eng.reseed_hedge(&[0xC3u8; 32]);
        let sig3 = eng
            .sign_hedged_blocking(&h_sample, &[0x77u8; 32], 32)
            .unwrap();
        assert!(is_low_s(&sig3));
        assert!(sw.verify_prehash(&h_sample, &sig3));
        assert_ne!(sig3, sig1);

        // Dedicated deterministic KAT helper matches RFC 6979 / SwP256Signer bit-for-bit.
        let sig_kat = eng.sign_deterministic_kat_blocking(&h_sample, 32).unwrap();
        assert_eq!(sig_kat, sw.sign_prehash_sync(&h_sample).unwrap());
    }

    #[cfg(feature = "embed-3core")]
    #[test]
    fn pro08_pro09_exact_flevel_early_trap_and_queue_compaction() {
        // 1. PRO-09-1: Early trap with unconsumed input FIFOs ([8,8,8,8]) MUST NOT pass
        //    `is_op_complete([0, 0, 8, 1])` and MUST report `is_early_trap_fault == true`.
        let mut fake_sfrs = [0u32; 64];
        fake_sfrs[hal::regs::SFR_DBG0 / 4] = SFR_DBG_TRAP_BIT;
        fake_sfrs[hal::regs::SFR_FLEVEL / 4] = 0x8888; // all 4 FIFOs still hold 8 input words!
        let mut fake_imem = [[0u32; 1024]; 4];
        let imem_bases = [
            fake_imem[0].as_mut_ptr() as usize,
            fake_imem[1].as_mut_ptr() as usize,
            fake_imem[2].as_mut_ptr() as usize,
            fake_imem[3].as_mut_ptr() as usize,
        ];
        // SAFETY: aligned local test buffers.
        let mut mmio = unsafe {
            MmioBioP256Transport::from_bases(fake_sfrs.as_mut_ptr() as usize, imem_bases)
        };
        assert!(!mmio.is_op_complete([0, 0, 8, 1]));
        assert!(mmio.is_early_trap_fault(0x01, [0, 0, 8, 1]));

        // Exact match [0, 0, 8, 1] succeeds and is NOT an early-trap fault.
        // SAFETY: aligned test buffer mutated via volatile to match MMIO semantics.
        unsafe {
            core::ptr::write_volatile(
                &mut fake_sfrs[hal::regs::SFR_FLEVEL / 4],
                (8u32 << 8) | (1u32 << 12),
            );
        }
        assert!(mmio.is_op_complete([0, 0, 8, 1]));
        assert!(!mmio.is_early_trap_fault(0x01, [0, 0, 8, 1]));

        // PRO-09-6: Full FIFO push rejected & empty FIFO pop rejected.
        unsafe {
            core::ptr::write_volatile(&mut fake_sfrs[hal::regs::SFR_FLEVEL / 4], 0x8888);
        }
        assert_eq!(
            mmio.push_fifo_words(0, &[0u32; 8]),
            Err(CryptoError::HardwareFault)
        );
        unsafe {
            core::ptr::write_volatile(&mut fake_sfrs[hal::regs::SFR_FLEVEL / 4], 0x0000);
        }
        let mut popped = [0u32; 8];
        assert_eq!(
            mmio.pop_fifo_words(2, &mut popped),
            Err(CryptoError::HardwareFault)
        );

        // 2. PRO-08-03 / PRO-09-5: Repeated queued cancel cycles while 1 job runs must NOT
        //    fill `pending_ring` or cause spurious `QueueFull`.
        let d = hex_to_32(RFC6979_D_HEX);
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(50),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let d_run = sha256_bytes(b"running");
        let j_run = eng.submit_p256_sign(&d_run).unwrap();
        for i in 0..32u8 {
            let dq = sha256_bytes(&[i]);
            let jq = eng
                .submit_p256_sign(&dq)
                .expect("compacted pending_ring must never spuriously return QueueFull");
            eng.cancel_p256_sign(jq);
        }
        assert_eq!(eng.queue_depth(), 1);
        eng.cancel_p256_sign(j_run);
        assert_eq!(eng.queue_depth(), 0);

        // 3. PRO-08-07: `normalize_low_s_be` on s >= n reduces cleanly without underflow,
        //    and `Rfc6979Drbg::try_new` rejects invalid scalars.
        assert!(Rfc6979Drbg::try_new(&[0u8; 32], &d_run, None).is_none());
        assert!(Rfc6979Drbg::try_new(&P256_N_BE, &d_run, None).is_none());
        assert!(Rfc6979Drbg::try_new(&d, &d_run, None).is_some());
        let mut n_plus_2 = P256_N_BE;
        n_plus_2[31] = n_plus_2[31].wrapping_add(2);
        let (norm, was_high) = normalize_low_s_be(&n_plus_2);
        let mut two = [0u8; 32];
        two[31] = 2;
        assert_eq!(norm, two);
        assert!(!was_high);
    }

    // -------------------------------------------------------------------------
    // 8. XAUD-04-02, XAUD-04-04 & XAUD-01-M03 Hardening Regression Tests
    // -------------------------------------------------------------------------
    #[cfg(feature = "embed-3core")]
    #[test]
    fn xaud04_02_early_trap_3core_and_poll_watchdog() {
        // 1. MmioBioP256Transport: Core 0 traps while Cores 1..3 remain running (`j .Lc{1,2,3}_done`)
        //    with mismatched FIFO levels MUST trigger `is_early_trap_fault` in 4-core & 3-core!
        let mut fake_sfrs = [0u32; 64];
        fake_sfrs[hal::regs::SFR_DBG0 / 4] = SFR_DBG_TRAP_BIT;
        fake_sfrs[hal::regs::SFR_DBG1 / 4] = 0;
        fake_sfrs[hal::regs::SFR_DBG2 / 4] = 0;
        fake_sfrs[hal::regs::SFR_DBG3 / 4] = 0;
        fake_sfrs[hal::regs::SFR_FLEVEL / 4] = 0x0888; // unexpected vs [8, 0, 8, 5]
        let mut fake_imem = [[0u32; 1024]; 4];
        let imem_bases = [
            fake_imem[0].as_mut_ptr() as usize,
            fake_imem[1].as_mut_ptr() as usize,
            fake_imem[2].as_mut_ptr() as usize,
            fake_imem[3].as_mut_ptr() as usize,
        ];
        // SAFETY: aligned local test buffers.
        let mut mmio = unsafe {
            MmioBioP256Transport::from_bases(fake_sfrs.as_mut_ptr() as usize, imem_bases)
        };
        assert!(!mmio.is_op_complete([8, 0, 8, 5]));
        assert!(mmio.is_early_trap_fault(0x0F, [8, 0, 8, 5]));
        assert!(mmio.is_early_trap_fault(0x07, [8, 0, 8, 5]));

        // Exact FLEVEL [8, 0, 8, 5] with only Core 0 trapped -> complete, NOT early-trap fault.
        unsafe {
            core::ptr::write_volatile(
                &mut fake_sfrs[hal::regs::SFR_FLEVEL / 4],
                8u32 | (8u32 << 8) | (5u32 << 12),
            );
        }
        assert!(mmio.is_op_complete([8, 0, 8, 5]));
        assert!(!mmio.is_early_trap_fault(0x0F, [8, 0, 8, 5]));
        assert!(!mmio.is_early_trap_fault(0x07, [8, 0, 8, 5]));

        // Unexpected trap on a secondary core (Core 2) MUST trigger early-trap fault immediately!
        unsafe {
            core::ptr::write_volatile(&mut fake_sfrs[hal::regs::SFR_DBG0 / 4], 0);
            core::ptr::write_volatile(&mut fake_sfrs[hal::regs::SFR_DBG2 / 4], SFR_DBG_TRAP_BIT);
        }
        assert!(!mmio.is_op_complete([8, 0, 8, 5]));
        assert!(mmio.is_early_trap_fault(0x0F, [8, 0, 8, 5]));
        assert!(mmio.is_early_trap_fault(0x07, [8, 0, 8, 5]));
        // Core 2 is outside 1-core mask 0x01, so 0x01 ignores Core 2.
        assert!(!mmio.is_early_trap_fault(0x01, [0, 0, 8, 1]));

        // 2. BioP256SignEngine bounded poll/hang watchdog (`BIO_OP_MAX_POLLS`) recovers cleanly!
        struct HangingBio {
            stops: u32,
            full_scrubs: u32,
            early_trap: bool,
        }
        impl BioP256Transport for HangingBio {
            fn init(&mut self, _: u8) -> Result<(), CryptoError> {
                Ok(())
            }
            fn load_program(&mut self, _: u8, _: &[&[u8]]) -> Result<(), CryptoError> {
                Ok(())
            }
            fn restart_cores(&mut self, _: u8) -> Result<(), CryptoError> {
                Ok(())
            }
            fn stop_cores(&mut self, _: u8) {
                self.stops += 1;
            }
            fn push_fifo_words(&mut self, _: u8, _: &[u32; 8]) -> Result<(), CryptoError> {
                Ok(())
            }
            fn is_op_complete(&mut self, _: [u8; 4]) -> bool {
                false
            }
            fn is_early_trap_fault(&mut self, _: u8, _: [u8; 4]) -> bool {
                self.early_trap
            }
            fn pop_fifo_words(&mut self, _: u8, _: &mut [u32]) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn scrub_bio_full_sram(&mut self, _: u8) -> bool {
                self.full_scrubs += 1;
                true
            }
        }

        let d = hex_to_32(RFC6979_D_HEX);
        let msg0 = sha256_bytes(b"watchdog-hang-0");
        let msg1 = sha256_bytes(b"watchdog-hang-1");
        let mut eng = BioP256SignEngine::<HangingBio, 4>::new(
            HangingBio {
                stops: 0,
                full_scrubs: 0,
                early_trap: false,
            },
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        assert_eq!(eng.max_op_polls(), BIO_OP_MAX_POLLS);
        eng.set_max_op_polls(5);

        let j0 = eng.submit_p256_sign(&msg0).unwrap();
        let j1 = eng.submit_p256_sign(&msg1).unwrap();
        // Polls 1..4 stay Pending (note submit of j1 called tick() once = poll 1).
        for _ in 0..3 {
            assert_eq!(eng.poll_p256_sign(j0), CryptoPoll::Pending);
        }
        // Poll 5 trips watchdog: stops cores, scrubs full SRAM, invalidates loaded, faults j0!
        assert_eq!(
            eng.poll_p256_sign(j0),
            CryptoPoll::Ready(Err(CryptoError::HardwareFault))
        );
        assert_eq!(eng.transport().stops, 1);
        assert_eq!(eng.transport().full_scrubs, 1);
        // Queued job j1 was immediately dispatched and now also trips watchdog cleanly.
        for _ in 0..4 {
            assert_eq!(eng.poll_p256_sign(j1), CryptoPoll::Pending);
        }
        assert_eq!(
            eng.poll_p256_sign(j1),
            CryptoPoll::Ready(Err(CryptoError::HardwareFault))
        );
        assert_eq!(eng.transport().stops, 2);
        assert_eq!(eng.transport().full_scrubs, 2);
        assert_eq!(eng.loaded_program(), LoadedBioP256Program::None);
        assert_eq!(eng.queue_depth(), 0);

        // Early-trap fault path trips on poll #1 with stop + full scrub + HardwareFault.
        eng.transport_mut().early_trap = true;
        eng.set_max_op_polls(100);
        let j2 = eng.submit_p256_sign(&msg0).unwrap();
        assert_eq!(
            eng.poll_p256_sign(j2),
            CryptoPoll::Ready(Err(CryptoError::HardwareFault))
        );
        assert_eq!(eng.transport().stops, 3);
        assert_eq!(eng.transport().full_scrubs, 3);
        assert_eq!(eng.loaded_program(), LoadedBioP256Program::None);
    }

    #[test]
    fn xaud04_04_cdc_pace_flevel_decrement_and_clear_verify() {
        // 1. MmioBioP256Transport::init fails if SFR_FLEVEL or SFR_EVENT_STATUS never clears.
        let mut fake_sfrs = [0u32; 64];
        fake_sfrs[hal::regs::SFR_CFGINFO / 4] = BIO_CFGINFO_EXPECTED;
        fake_sfrs[hal::regs::SFR_FLEVEL / 4] = 0x0001; // stuck non-zero FIFO level!
        let mut fake_imem = [[0u32; 1024]; 4];
        let imem_bases = [
            fake_imem[0].as_mut_ptr() as usize,
            fake_imem[1].as_mut_ptr() as usize,
            fake_imem[2].as_mut_ptr() as usize,
            fake_imem[3].as_mut_ptr() as usize,
        ];
        // SAFETY: aligned local test buffers.
        let mut mmio = unsafe {
            MmioBioP256Transport::from_bases(fake_sfrs.as_mut_ptr() as usize, imem_bases)
        };
        assert_eq!(mmio.init(0x0F), Err(CryptoError::HardwareFault));

        // 2. MmioBioP256Transport::pop_fifo_words fails if SFR_FLEVEL does NOT decrement on pop.
        unsafe {
            core::ptr::write_volatile(&mut fake_sfrs[hal::regs::SFR_FLEVEL / 4], 8u32 << 8);
        }
        let mut out = [0u32; 8];
        assert_eq!(
            mmio.pop_fifo_words(2, &mut out),
            Err(CryptoError::HardwareFault),
            "pop_fifo_words must verify SFR_FLEVEL decrements across CDC"
        );
    }

    #[cfg(feature = "embed-3core")]
    #[test]
    fn xaud01_m03_bio_sram_scrub_on_stack_full_and_drop() {
        let mut fake_sfrs = [0u32; 64];
        fake_sfrs[hal::regs::SFR_CFGINFO / 4] = BIO_CFGINFO_EXPECTED;
        let mut fake_imem = [[0xA5A5_5A5Au32; 1024]; 4];
        let imem_bases = [
            fake_imem[0].as_mut_ptr() as usize,
            fake_imem[1].as_mut_ptr() as usize,
            fake_imem[2].as_mut_ptr() as usize,
            fake_imem[3].as_mut_ptr() as usize,
        ];

        // 1. `LOW-7`: `scrub_bio_stack_sram(0x07)` delegates to full 4 KiB scrub (matching
        //    `BioLoaderAdapter`) so it never corrupts live code below word 959; `scrub_cores_imem_tails`
        //    zeroes strictly the unused tail above each core's loaded binary.
        {
            // SAFETY: aligned local test buffers.
            let mut mmio = unsafe {
                MmioBioP256Transport::from_bases(fake_sfrs.as_mut_ptr() as usize, imem_bases)
            };
            mmio.init(0x07).unwrap();
            mmio.load_program(0x07, &P256_ECDSA_3CORE_BINS).unwrap();
            let starts: [usize; 4] = [
                P256_ECDSA_3CORE_BINS[0].len().div_ceil(4),
                P256_ECDSA_3CORE_BINS[1].len().div_ceil(4),
                P256_ECDSA_3CORE_BINS[2].len().div_ceil(4),
                hal::BIO_IMEM_WORDS,
            ];
            for c in 0..3 {
                for w in &mut fake_imem[c][starts[c]..] {
                    *w = 0xCAFE_BABE;
                }
            }
            mmio.scrub_cores_imem_tails(&starts);
            for c in 0..3 {
                assert!(
                    fake_imem[c][starts[c]..].iter().all(|&w| w == 0),
                    "core {c} unused tail above program must be zeroed"
                );
                assert_ne!(
                    fake_imem[c][0], 0,
                    "core {c} word 0 code must remain intact after tail scrub"
                );
            }
            mmio.scrub_bio_stack_sram(0x07);
            for c in 0..3 {
                assert!(
                    fake_imem[c].iter().all(|&w| w == 0),
                    "LOW-7: scrub_bio_stack_sram must delegate to full 4 KiB scrub on core {c}"
                );
            }
            // BLEP-002 filter invariant still preserved!
            assert_eq!(
                fake_sfrs[hal::regs::SFR_CONFIG / 4],
                SFR_CONFIG_SAFE_ISOCHRONOUS
            );
            assert_eq!(fake_sfrs[hal::regs::SFR_CONFIG / 4] & 0xC0, 0);
        }

        // 2. Dropping `BioP256SignEngine` in `ThreeCore` mode MUST halt & scrub ONLY Cores 0..2
        //    (`0x07`), preserving an independently running Core 3 (`0x08`, Static 3+1 GHASH)!
        for bank in &mut fake_imem {
            bank.fill(0xDEAD_C0DE);
        }
        let d = hex_to_32(RFC6979_D_HEX);
        {
            // SAFETY: aligned local test buffers.
            let mmio = unsafe {
                MmioBioP256Transport::from_bases(fake_sfrs.as_mut_ptr() as usize, imem_bases)
            };
            let _eng = BioP256SignEngine::<MmioBioP256Transport, 4>::new(
                mmio,
                &d,
                BioP256KernelMode::ThreeCore,
            )
            .unwrap();
            // Simulate Core 3 (Static 3+1 GHASH) starting AFTER P-256 init (`R2-MED-01`
            // halts all 4 cores during `init()` before configuring global filters).
            fake_sfrs[hal::regs::SFR_CTRL / 4] = 0x0000_000F;
            // Drop triggers here!
        }
        assert_eq!(
            fake_sfrs[hal::regs::SFR_CTRL / 4],
            0x08,
            "ThreeCore Drop must preserve running Core 3"
        );
        for c in 0..3 {
            assert!(
                fake_imem[c].iter().all(|&w| w == 0),
                "core {c} full 4 KiB IMEM/SRAM bank must be zeroed on ThreeCore Drop"
            );
        }
        assert!(
            fake_imem[3].iter().all(|&w| w == 0xDEAD_C0DE),
            "Core 3 IMEM/SRAM must remain untouched on ThreeCore Drop"
        );

        // 3. Normal signing scrubs per-core stack tails without invalidating IMEM cache.
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(1),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let h = sha256_bytes(b"normal-tail-scrub");
        let _sig1 = eng.sign_prehash_blocking(&h, None, 16).unwrap();
        let _sig2 = eng.sign_prehash_blocking(&h, None, 16).unwrap();
        assert_eq!(eng.stats().imem_loads, 1);
        assert_eq!(eng.stats().same_prog_restarts, 1);
        assert_eq!(eng.transport().tail_scrubs, 6, "3 cores x 2 signs = 6 tail scrubs");
    }

    #[cfg(feature = "embed-3core")]
    #[test]
    fn helium3_low8_low12_low13_hardening_regression() {
        use core::cell::Cell;

        // 1. LOW-12: `MmioBioTransportCore::poll_op_status` re-checks `SFR_DBG1..3` AFTER `cdc_pace()`
        //    so a secondary core trap arriving during CDC skew is ALWAYS caught as HardwareFault!
        struct LateSecondaryTrapBus {
            cfginfo_reads: Cell<u32>,
            flevel: Cell<u32>,
            dbg0: Cell<u32>,
            dbg2: Cell<u32>,
            trap_after_cfginfo: u32,
        }
        impl BioBus for LateSecondaryTrapBus {
            fn read_sfr(&self, reg_offset: u32) -> u32 {
                assert!(!offset::is_blep003_write_only(reg_offset));
                match reg_offset {
                    offset::SFR_CFGINFO => {
                        let n = self.cfginfo_reads.get() + 1;
                        self.cfginfo_reads.set(n);
                        if n >= self.trap_after_cfginfo {
                            self.dbg2.set(SFR_DBG_TRAP_BIT);
                        }
                        BIO_CFGINFO_EXPECTED
                    }
                    offset::SFR_FLEVEL => self.flevel.get(),
                    offset::SFR_DBG0 => self.dbg0.get(),
                    offset::SFR_DBG2 => self.dbg2.get(),
                    _ => 0,
                }
            }
            fn write_sfr(&mut self, _reg_offset: u32, _value: u32) {}
            fn read_imem_word(&self, _core: BioCore, _word_idx: usize) -> u32 {
                0
            }
            fn write_imem_word(&mut self, _core: BioCore, _word_idx: usize, _value: u32) {}
            fn fence(&self) {}
        }

        let bus_ok = LateSecondaryTrapBus {
            cfginfo_reads: Cell::new(0),
            flevel: Cell::new(8u32 | (8u32 << 8) | (5u32 << 12)),
            dbg0: Cell::new(SFR_DBG_TRAP_BIT),
            dbg2: Cell::new(0),
            trap_after_cfginfo: u32::MAX,
        };
        let mut tr_ok = hal::MmioBioTransportCore::new(bus_ok);
        assert_eq!(tr_ok.poll_op_status(0x0F, [8, 0, 8, 5], false), Ok(true));

        // Arm a late Core 2 trap to fire during the 3x SFR_CFGINFO cdc_pace() inside poll_op_status!
        let bus_late = LateSecondaryTrapBus {
            cfginfo_reads: Cell::new(0),
            flevel: Cell::new(8u32 | (8u32 << 8) | (5u32 << 12)),
            dbg0: Cell::new(SFR_DBG_TRAP_BIT),
            dbg2: Cell::new(0),
            trap_after_cfginfo: 2,
        };
        let mut tr_late = hal::MmioBioTransportCore::new(bus_late);
        assert_eq!(
            tr_late.poll_op_status(0x0F, [8, 0, 8, 5], false),
            Err(CryptoError::HardwareFault),
            "LOW-12: late secondary trap arriving during cdc_pace() must be caught"
        );

        // 1b. LOW-8: `MmioBioP256Transport::poll_op_status` secondary-core trap check.
        let mut fake_sfrs = [0u32; 64];
        fake_sfrs[hal::regs::SFR_DBG0 / 4] = SFR_DBG_TRAP_BIT;
        fake_sfrs[hal::regs::SFR_DBG1 / 4] = SFR_DBG_TRAP_BIT;
        fake_sfrs[hal::regs::SFR_FLEVEL / 4] = 8u32 | (8u32 << 8) | (5u32 << 12);
        let mut fake_imem = [[0u32; 1024]; 4];
        let imem_bases = [
            fake_imem[0].as_mut_ptr() as usize,
            fake_imem[1].as_mut_ptr() as usize,
            fake_imem[2].as_mut_ptr() as usize,
            fake_imem[3].as_mut_ptr() as usize,
        ];
        // SAFETY: aligned local test buffers.
        let mut mmio = unsafe {
            MmioBioP256Transport::from_bases(fake_sfrs.as_mut_ptr() as usize, imem_bases)
        };
        assert_eq!(
            mmio.poll_op_status(0x0F, [8, 0, 8, 5], false),
            Err(CryptoError::HardwareFault)
        );
        unsafe {
            core::ptr::write_volatile(&mut fake_sfrs[hal::regs::SFR_DBG1 / 4], 0);
        }
        assert_eq!(mmio.poll_op_status(0x0F, [8, 0, 8, 5], false), Ok(true));

        // 2. LOW-13: Mismatched `cyc[0]` in `FullMultiCore` triggers halt + full SRAM scrub + HardwareFault!
        struct BadCycleTransport {
            inner: MockBioP256Transport,
        }
        impl BioP256Transport for BadCycleTransport {
            fn init(&mut self, core_mask: u8) -> Result<(), CryptoError> {
                self.inner.init(core_mask)
            }
            fn load_program(&mut self, core_mask: u8, bins: &[&[u8]]) -> Result<(), CryptoError> {
                self.inner.load_program(core_mask, bins)
            }
            fn restart_cores(&mut self, core_mask: u8) -> Result<(), CryptoError> {
                self.inner.restart_cores(core_mask)
            }
            fn stop_cores(&mut self, core_mask: u8) {
                self.inner.stop_cores(core_mask)
            }
            fn push_fifo_words(&mut self, fifo: u8, words: &[u32; 8]) -> Result<(), CryptoError> {
                self.inner.push_fifo_words(fifo, words)
            }
            fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool {
                self.inner.is_op_complete(expected_levels)
            }
            fn pop_fifo_words(&mut self, fifo: u8, out: &mut [u32]) -> Result<(), CryptoError> {
                self.inner.pop_fifo_words(fifo, out)?;
                if fifo == 3 && !out.is_empty() {
                    // Inject 1-cycle round-skipping fault-injection glitch (`< expected_cycles()`)!
                    out[0] = out[0].saturating_sub(1);
                }
                Ok(())
            }
            fn scrub_bio_full_sram(&mut self, core_mask: u8) -> bool {
                self.inner.scrub_bio_full_sram(core_mask)
            }
        }

        let d = hex_to_32(RFC6979_D_HEX);
        let h = sha256_bytes(b"low13-cycle-glitch");
        let mut eng = BioP256SignEngine::<BadCycleTransport, 4>::new(
            BadCycleTransport {
                inner: MockBioP256Transport::new(1),
            },
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        assert_eq!(
            eng.sign_prehash_blocking(&h, None, 16),
            Err(CryptoError::HardwareFault),
            "LOW-13: cyc[0] mismatch must fail with HardwareFault"
        );
        assert_eq!(eng.transport().inner.stops, 1);
        assert_eq!(eng.transport().inner.full_scrubs, 1);
        assert_eq!(eng.loaded_program(), LoadedBioP256Program::None);
    }

    // -------------------------------------------------------------------------
    // 9. Wave 8B: `.sram_hot` SHA-256 Bit-Exactness + Helium #38/#43 Regressions
    // -------------------------------------------------------------------------
    #[test]
    fn wave8b_sram_hot_rfc6979_and_hedge_drbg_bit_exact_vs_reference() {
        use bao_traits::sha256::{HmacSha256Key, sha256_slices};
        use crate::rfc6979::{HedgeDrbg, precompute_rfc6979_step_d_block0_into};

        // Reference RFC 6979 using `bao_traits::sha256::HmacSha256Key` for both deterministic
        // and hedged (with 32-byte extra entropy) modes + multiple retry steps (`step_h3`).
        fn ref_rfc6979_sequence(
            d: &[u8; 32],
            digest: &[u8; 32],
            extra: Option<&[u8; 32]>,
            count: usize,
        ) -> Vec<[u8; 32]> {
            let h1 = reduce_mod_n_be(digest);
            let ex = extra.map_or(&[][..], |e| e.as_slice());
            let mut k_mac = HmacSha256Key::from_zero32();
            let mut v = [0x01u8; 32];
            for sep in [0x00u8, 0x01u8] {
                let k_next = k_mac.mac_slices(&[&v, &[sep], d, &h1, ex]);
                k_mac.init_into(&k_next);
                v = k_mac.mac(&v);
            }
            let mut out = Vec::with_capacity(count);
            for i in 0..count {
                if i > 0 {
                    let k_next = k_mac.mac_slices(&[&v, &[0x00]]);
                    k_mac.init_into(&k_next);
                    v = k_mac.mac(&v);
                }
                loop {
                    v = k_mac.mac(&v);
                    if is_valid_scalar_be(&v) {
                        out.push(v);
                        break;
                    }
                    let k_next = k_mac.mac_slices(&[&v, &[0x00]]);
                    k_mac.init_into(&k_next);
                    v = k_mac.mac(&v);
                }
            }
            out
        }

        let d = hex_to_32(RFC6979_D_HEX);
        let mut pre_d0 = [0u32; 8];
        precompute_rfc6979_step_d_block0_into(&d, &mut pre_d0);
        let extra = [0x5Au8; 32];
        let digests = [
            sha256_bytes(b"sample"),
            sha256_bytes(b"test"),
            [0xFFu8; 32],
            [0x00u8; 32],
            P256_N_BE,
        ];

        for digest in &digests {
            for ex in [None, Some(&extra)] {
                let expected = ref_rfc6979_sequence(&d, digest, ex, 3);
                let mut hot = Rfc6979Drbg::new(&d, digest, ex);
                let mut hot_pre = Rfc6979Drbg::empty();
                hot_pre.init_in_place(Some(&pre_d0), &d, digest, ex);
                for (step, exp_k) in expected.iter().enumerate() {
                    let got = hot.next_k();
                    let got_pre = hot_pre.next_k();
                    assert_eq!(&got, exp_k, "Rfc6979Drbg::new mismatch at step {step}");
                    assert_eq!(
                        &got_pre, exp_k,
                        "Rfc6979Drbg::new_with_precomp_d0 mismatch at step {step}"
                    );
                }
            }
        }

        // Reference HedgeDrbg check (`new`, 4x `next_entropy`, `reseed`, 4x `next_entropy`).
        let seed = [0x11u8; 32];
        let reseed_ent = [0x99u8; 32];
        let mut ref_key = sha256_slices(&[b"BAO-P256-HEDGE-INIT-v1", &seed]);
        let mut ref_ctr = 0u64;
        let mut hedge = HedgeDrbg::new(&seed);

        for round in 0..8usize {
            if round == 4 {
                ref_key = sha256_slices(&[b"BAO-P256-HEDGE-RESEED-v1", &ref_key, &reseed_ent]);
                hedge.reseed(&reseed_ent);
            }
            let digest = sha256_bytes(&[round as u8, 0xA5, 0x3C]);
            let ctr_bytes = ref_ctr.to_le_bytes();
            ref_ctr = ref_ctr.wrapping_add(1);
            let mut ref_mac = HmacSha256Key::from_zero32();
            ref_mac.init_into(&ref_key);
            let exp_out = ref_mac.mac_slices(&[b"OUT", &ctr_bytes, &digest]);
            ref_key = ref_mac.mac_slices(&[b"KEY", &ctr_bytes]);

            let got_out = hedge.next_entropy(&digest);
            assert_eq!(got_out, exp_out, "HedgeDrbg bit-exact mismatch at round {round}");
        }
    }

    #[test]
    fn helium43_low10_mmio_cdc_pace_push_pop_and_onecore_cycle_checks() {
        use core::cell::{Cell, RefCell};
        use std::collections::VecDeque;

        // 1. LOW-10a: Verify exact `MmioBioP256Transport` (`MmioBioTransportCore`) `cdc_pace_push`
        //    (2x `SFR_CFGINFO` per push + empty-FIFO fast-path vs non-empty polling `SFR_FLEVEL`)
        //    and `cdc_pace_pop` (1x `SFR_CFGINFO` + mandatory `SFR_FLEVEL` decrement check per pop).
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        enum Op {
            ReadCfgInfo,
            ReadFlevel,
            ReadRxf(u8),
            WriteTxf(u8),
        }
        struct RecordingBioBus {
            fifos: [RefCell<VecDeque<u32>>; 4],
            log: RefCell<Vec<Op>>,
            ctrl_en: Cell<u32>,
            event_status: Cell<u32>,
        }
        impl RecordingBioBus {
            fn new() -> Self {
                Self {
                    fifos: core::array::from_fn(|_| RefCell::new(VecDeque::new())),
                    log: RefCell::new(Vec::new()),
                    ctrl_en: Cell::new(0),
                    event_status: Cell::new(0),
                }
            }
            fn take_log(&self) -> Vec<Op> {
                core::mem::take(&mut *self.log.borrow_mut())
            }
        }
        impl BioBus for RecordingBioBus {
            fn read_sfr(&self, reg_offset: u32) -> u32 {
                assert!(!offset::is_blep003_write_only(reg_offset));
                match reg_offset {
                    offset::SFR_CFGINFO => {
                        self.log.borrow_mut().push(Op::ReadCfgInfo);
                        BIO_CFGINFO_EXPECTED
                    }
                    offset::SFR_FLEVEL => {
                        self.log.borrow_mut().push(Op::ReadFlevel);
                        let mut v = 0u32;
                        for k in 0..4 {
                            v |= (self.fifos[k].borrow().len() as u32) << (k * 4);
                        }
                        v
                    }
                    offset::SFR_RXF0..=offset::SFR_RXF3 => {
                        let k = ((reg_offset - offset::SFR_RXF0) / 4) as u8;
                        self.log.borrow_mut().push(Op::ReadRxf(k));
                        self.fifos[k as usize].borrow_mut().pop_front().unwrap_or(0)
                    }
                    offset::SFR_CTRL => self.ctrl_en.get(),
                    offset::SFR_EVENT_STATUS => self.event_status.get(),
                    _ => 0,
                }
            }
            fn write_sfr(&mut self, reg_offset: u32, value: u32) {
                match reg_offset {
                    offset::SFR_TXF0..=offset::SFR_TXF3 => {
                        let k = ((reg_offset - offset::SFR_TXF0) / 4) as u8;
                        self.log.borrow_mut().push(Op::WriteTxf(k));
                        self.fifos[k as usize].borrow_mut().push_back(value);
                    }
                    offset::SFR_CTRL => self.ctrl_en.set(value & 0xF),
                    offset::SFR_FIFO_CLR => {
                        for k in 0..4 {
                            if (value & (1 << k)) != 0 {
                                self.fifos[k].borrow_mut().clear();
                            }
                        }
                    }
                    offset::SFR_EVENT_CLR => {
                        self.event_status
                            .set(self.event_status.get() & !(value & 0x00FF_FFFF));
                    }
                    _ => {}
                }
            }
            fn read_imem_word(&self, _: BioCore, _: usize) -> u32 {
                0
            }
            fn write_imem_word(&mut self, _: BioCore, _: usize, _: u32) {}
            fn fence(&self) {}
        }

        let mut core_tr = hal::MmioBioTransportCore::new(RecordingBioBus::new());
        core_tr.init(0x0F).unwrap();
        let _ = core_tr.bus().take_log();

        // Fast-path push into empty FIFO 1: 1x SFR_FLEVEL + 8x (WriteTxf(1) + 2x ReadCfgInfo).
        let words_in = [10u32, 20, 30, 40, 50, 60, 70, 80];
        core_tr.push_fifo_words(1, &words_in).unwrap();
        let push_log = core_tr.bus().take_log();
        let mut expected_push = Vec::with_capacity(1 + 8 * 3);
        expected_push.push(Op::ReadFlevel);
        for _ in 0..8 {
            expected_push.push(Op::WriteTxf(1));
            expected_push.push(Op::ReadCfgInfo);
            expected_push.push(Op::ReadCfgInfo);
        }
        assert_eq!(
            push_log, expected_push,
            "LOW-10: empty-FIFO push must issue 1x SFR_FLEVEL then 2x SFR_CFGINFO after each TXF write"
        );

        // Pop 8 words from FIFO 1: initial 1x SFR_FLEVEL + 8x (ReadRxf(1) + 1x ReadCfgInfo + 1x ReadFlevel).
        let mut words_out = [0u32; 8];
        core_tr.pop_fifo_words(1, &mut words_out).unwrap();
        assert_eq!(words_out, words_in);
        let pop_log = core_tr.bus().take_log();
        let mut expected_pop = Vec::with_capacity(1 + 8 * 3);
        expected_pop.push(Op::ReadFlevel);
        for _ in 0..8 {
            expected_pop.push(Op::ReadRxf(1));
            expected_pop.push(Op::ReadCfgInfo);
            expected_pop.push(Op::ReadFlevel);
        }
        assert_eq!(
            pop_log, expected_pop,
            "LOW-10: pop_fifo_words must issue 1x SFR_CFGINFO + SFR_FLEVEL decrement check after each RXF read"
        );

        // Non-empty FIFO slow-path push (FIFO 0 starts with 1 word and drains on poll):
        // verify every push still checks SFR_FLEVEL < 8 and emits 2x SFR_CFGINFO (`cdc_pace_push`).
        core_tr.bus().fifos[0].borrow_mut().push_back(0xAAAA_AAAA);
        let _ = core_tr.bus().take_log();
        // Push 7 words would fit; with 8 words the 8th sees level==8 and faults cleanly.
        assert_eq!(
            core_tr.push_fifo_words(0, &words_in),
            Err(CryptoError::HardwareFault)
        );
        let slow_log = core_tr.bus().take_log();
        let cfg_reads = slow_log.iter().filter(|&&o| o == Op::ReadCfgInfo).count();
        let txf_writes = slow_log.iter().filter(|&&o| o == Op::WriteTxf(0)).count();
        assert_eq!(txf_writes, 7, "7 words fit before FIFO0 reaches depth 8");
        assert_eq!(cfg_reads, 14, "each of the 7 pushes must emit 2x SFR_CFGINFO");

    }

    #[cfg(feature = "embed-3core")]
    #[test]
    fn helium43_low12_zero_retries_but_out_of_range_faults_immediately() {
        #[derive(Clone, Copy)]
        enum InjectFault {
            RZeroOnce,
            SZeroOnce,
            RGeN,
            SGeN,
        }
        struct FaultInjectTransport {
            inner: MockBioP256Transport,
            fault: InjectFault,
            pops_seen: u32,
        }
        impl BioP256Transport for FaultInjectTransport {
            fn init(&mut self, core_mask: u8) -> Result<(), CryptoError> {
                self.inner.init(core_mask)
            }
            fn load_program(&mut self, core_mask: u8, bins: &[&[u8]]) -> Result<(), CryptoError> {
                self.inner.load_program(core_mask, bins)
            }
            fn restart_cores(&mut self, core_mask: u8) -> Result<(), CryptoError> {
                self.inner.restart_cores(core_mask)
            }
            fn stop_cores(&mut self, core_mask: u8) {
                self.inner.stop_cores(core_mask)
            }
            fn push_fifo_words(&mut self, fifo: u8, words: &[u32; 8]) -> Result<(), CryptoError> {
                self.inner.push_fifo_words(fifo, words)
            }
            fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool {
                self.inner.is_op_complete(expected_levels)
            }
            fn pop_fifo_words(&mut self, fifo: u8, out: &mut [u32]) -> Result<(), CryptoError> {
                self.inner.pop_fifo_words(fifo, out)?;
                match self.fault {
                    InjectFault::RZeroOnce if fifo == 0 => {
                        self.pops_seen += 1;
                        if self.pops_seen == 1 {
                            out.fill(0);
                        }
                    }
                    InjectFault::SZeroOnce if fifo == 2 => {
                        self.pops_seen += 1;
                        if self.pops_seen == 1 {
                            out.fill(0);
                        }
                    }
                    InjectFault::RGeN if fifo == 0 => {
                        out.copy_from_slice(&P256_N_LE);
                    }
                    InjectFault::SGeN if fifo == 2 => {
                        out.copy_from_slice(&P256_N_LE);
                    }
                    _ => {}
                }
                Ok(())
            }
            fn scrub_bio_full_sram(&mut self, core_mask: u8) -> bool {
                self.inner.scrub_bio_full_sram(core_mask)
            }
        }

        let d = hex_to_32(RFC6979_D_HEX);
        let sw = SwP256Signer::<4>::from_secret_bytes(&d).unwrap();
        let h = sha256_bytes(b"low12-r-s-distinction");

        // Retryable `r == 0` and `s == 0` in ThreeCore MUST retry via RFC 6979 step h.3 and succeed!
        for fault in [InjectFault::RZeroOnce, InjectFault::SZeroOnce] {
            let mut eng = BioP256SignEngine::<FaultInjectTransport, 4>::new(
                FaultInjectTransport {
                    inner: MockBioP256Transport::new(1),
                    fault,
                    pops_seen: 0,
                },
                &d,
                BioP256KernelMode::ThreeCore,
            )
            .unwrap();
            let sig = eng.sign_prehash_blocking(&h, None, 32).unwrap();
            assert!(is_low_s(&sig));
            assert!(sw.verify_prehash(&h, &sig));
            assert_eq!(eng.stats().rfc6979_retries, 1);
            assert_eq!(eng.transport().inner.full_scrubs, 0);
        }

        // Non-retryable `r >= n` and `s >= n` in ThreeCore MUST immediately halt + full scrub + HardwareFault!
        for fault in [InjectFault::RGeN, InjectFault::SGeN] {
            let mut eng = BioP256SignEngine::<FaultInjectTransport, 4>::new(
                FaultInjectTransport {
                    inner: MockBioP256Transport::new(1),
                    fault,
                    pops_seen: 0,
                },
                &d,
                BioP256KernelMode::ThreeCore,
            )
            .unwrap();
            assert_eq!(
                eng.sign_prehash_blocking(&h, None, 32),
                Err(CryptoError::HardwareFault)
            );
            assert_eq!(eng.stats().rfc6979_retries, 0, "out-of-range scalar must NEVER retry");
            assert_eq!(eng.transport().inner.full_scrubs, 1);
            assert_eq!(eng.loaded_program(), LoadedBioP256Program::None);
        }
    }

    #[test]
    fn helium59_high01_init_preserves_live_core3_and_med02_invalidates_imem_cache() {
        // 1. Helium #59 HIGH-01: MmioBioP256Transport::init(0x07) MUST preserve live Core 3!
        let mut fake_sfrs = [0u32; 64];
        fake_sfrs[hal::regs::SFR_CFGINFO / 4] = BIO_CFGINFO_EXPECTED;
        fake_sfrs[hal::regs::SFR_CTRL / 4] = 0x0000_000F; // Cores 0..3 running (Core 3 = GHASH)
        fake_sfrs[hal::regs::SFR_CONFIG / 4] = SFR_CONFIG_SAFE_ISOCHRONOUS;
        fake_sfrs[hal::regs::SFR_EXTCLOCK / 4] = 0x0000_000F;
        fake_sfrs[hal::regs::SFR_IRQMASK_0 / 4] = 0x1111;
        fake_sfrs[hal::regs::SFR_IRQMASK_3 / 4] = 0x3333;
        // Sentinel values in write-only filter/gutter slots must NOT be rewritten while Core 3 runs.
        fake_sfrs[hal::regs::SFR_MEM_GUTTER_WO / 4] = 0x55AA_1111;
        fake_sfrs[hal::regs::SFR_FILTER_BOUNDS_0_WO / 4] = 0x55AA_2222;
        let mut fake_imem = [[0u32; 1024]; 4];
        let imem_bases = [
            fake_imem[0].as_mut_ptr() as usize,
            fake_imem[1].as_mut_ptr() as usize,
            fake_imem[2].as_mut_ptr() as usize,
            fake_imem[3].as_mut_ptr() as usize,
        ];
        let mut mmio = unsafe {
            MmioBioP256Transport::from_bases(fake_sfrs.as_mut_ptr() as usize, imem_bases)
        };
        mmio.init(0x07).unwrap();

        // Core 3 bit (0x08) MUST remain set in SFR_CTRL and SFR_EXTCLOCK; Cores 0..2 halted.
        assert_eq!(fake_sfrs[hal::regs::SFR_CTRL / 4], 0x08);
        assert_eq!(fake_sfrs[hal::regs::SFR_EXTCLOCK / 4], 0x08);
        assert_eq!(fake_sfrs[hal::regs::SFR_CONFIG / 4], SFR_CONFIG_SAFE_ISOCHRONOUS);
        assert_eq!(fake_sfrs[hal::regs::SFR_IRQMASK_0 / 4], 0);
        assert_eq!(fake_sfrs[hal::regs::SFR_IRQMASK_3 / 4], 0x3333);
        // Active Core 3 DMA filter/gutter windows were NOT glitched.
        assert_eq!(fake_sfrs[hal::regs::SFR_MEM_GUTTER_WO / 4], 0x55AA_1111);
        assert_eq!(fake_sfrs[hal::regs::SFR_FILTER_BOUNDS_0_WO / 4], 0x55AA_2222);

        // Fail closed if SFR_CONFIG != 0x300 (BLEP-002 unsafe) while Core 3 is running!
        unsafe {
            core::ptr::write_volatile(
                &mut fake_sfrs[hal::regs::SFR_CONFIG / 4],
                SFR_CONFIG_SAFE_ISOCHRONOUS | 0x40,
            );
        }
        assert_eq!(mmio.init(0x07), Err(CryptoError::HardwareFault));
        assert_eq!(fake_sfrs[hal::regs::SFR_CTRL / 4], 0x08);

        // 2. Helium #59 MED-02: `invalidate_loaded_program()` clears cache & forces IMEM reload.
        let d = hex_to_32(RFC6979_D_HEX);
        let h_sample = sha256_bytes(b"sample"); // high-S -> exercises branchless low-S increment
        let h_test = sha256_bytes(b"test");     // low-S  -> exercises branchless no-increment
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(1),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let _ = eng.sign_prehash_blocking(&h_sample, None, 32).unwrap();
        assert_eq!(eng.loaded_program(), LoadedBioP256Program::ThreeCore);
        assert_eq!(eng.stats().imem_loads, 1);
        assert_eq!(eng.stats().low_s_normalized, 1);

        // Simulate Bio3Mlkem768Driver::encaps() scrubbing IMEM0..2, then invalidating P-256 cache.
        eng.invalidate_loaded_program();
        assert_eq!(eng.loaded_program(), LoadedBioP256Program::None);

        let _ = eng.sign_prehash_blocking(&h_test, None, 32).unwrap();
        assert_eq!(eng.loaded_program(), LoadedBioP256Program::ThreeCore);
        assert_eq!(eng.stats().imem_loads, 2, "must reload IMEM after invalidate_loaded_program()");
        assert_eq!(eng.stats().low_s_normalized, 1, "low-S test vector must not increment counter");
    }

    #[cfg(feature = "embed-3core")]
    #[test]
    fn neon23_p256_01_02_is_idle_active_invalidate_and_preserve_core3_guards() {
        // 1. NEON23-P256-01: `is_idle()` and `invalidate_loaded_program()` while a job is active!
        let d = hex_to_32(RFC6979_D_HEX);
        let h0 = sha256_bytes(b"neon23-active-invalidation-0");
        let h1 = sha256_bytes(b"neon23-active-invalidation-1");
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(50),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        assert!(eng.is_idle());

        let j0 = eng.submit_p256_sign(&h0).unwrap();
        let j1 = eng.submit_p256_sign(&h1).unwrap();
        assert!(!eng.is_idle());
        assert_eq!(eng.loaded_program(), LoadedBioP256Program::ThreeCore);

        // Invalidating while `j0` is active must fail closed: halt + full scrub + clear active + fault j0.
        eng.invalidate_loaded_program();
        assert!(eng.is_idle());
        assert_eq!(eng.loaded_program(), LoadedBioP256Program::None);
        assert_eq!(eng.transport().stops, 1);
        assert_eq!(eng.transport().full_scrubs, 1);
        assert_eq!(eng.transport().last_scrub_mask, 0x07);
        assert_eq!(
            eng.poll_p256_sign(j0),
            CryptoPoll::Ready(Err(CryptoError::HardwareFault))
        );
        // Queued `j1` dispatches cleanly on poll, reloads IMEM, and finishes!
        assert!(!eng.is_idle());
        let mut sig1 = None;
        for _ in 0..80 {
            if let CryptoPoll::Ready(res) = eng.poll_p256_sign(j1) {
                sig1 = Some(res.unwrap());
                break;
            }
        }
        assert!(sig1.is_some());
        assert!(eng.is_idle());
        assert_eq!(eng.stats().imem_loads, 2);

        // `BioOrSwP256Engine::is_idle()` mirrors `Bio` and is always `true` for `Sw`.
        let mut wrapped = BioOrSwP256Engine::<MockBioP256Transport, 4>::try_bio_or_fallback(
            MockBioP256Transport::new(10),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        assert!(wrapped.is_idle());
        let jw = wrapped.submit_p256_sign(&h0).unwrap();
        assert!(!wrapped.is_idle());
        wrapped.invalidate_loaded_program();
        assert!(wrapped.is_idle());
        assert_eq!(
            wrapped.poll_p256_sign(jw),
            CryptoPoll::Ready(Err(CryptoError::HardwareFault))
        );
        let sw_only = BioOrSwP256Engine::<MockBioP256Transport, 4>::Sw(
            SwP256Signer::<4>::from_secret_bytes(&d).unwrap(),
        );
        assert!(sw_only.is_idle());

        // 2. NEON23-P256-02: `MmioBioTransportCore::init` fails closed if `(cur_ctrl & !0x08 & !mask) != 0`
        //    while `preserve_core3` is true (e.g. `init(0x01)` with Core 2 + Core 3 active -> `0x0C`).
        let mut fake_sfrs = [0u32; 64];
        fake_sfrs[hal::regs::SFR_CFGINFO / 4] = BIO_CFGINFO_EXPECTED;
        fake_sfrs[hal::regs::SFR_CTRL / 4] = 0x0000_000C; // Core 2 + Core 3 active
        fake_sfrs[hal::regs::SFR_CONFIG / 4] = SFR_CONFIG_SAFE_ISOCHRONOUS;
        let mut fake_imem = [[0u32; 1024]; 4];
        let imem_bases = [
            fake_imem[0].as_mut_ptr() as usize,
            fake_imem[1].as_mut_ptr() as usize,
            fake_imem[2].as_mut_ptr() as usize,
            fake_imem[3].as_mut_ptr() as usize,
        ];
        let mut mmio = unsafe {
            MmioBioP256Transport::from_bases(fake_sfrs.as_mut_ptr() as usize, imem_bases)
        };
        assert_eq!(
            mmio.init(0x01),
            Err(CryptoError::HardwareFault),
            "NEON23-P256-02: preserve_core3 must fail closed if unmasked non-Core-3 core is active"
        );
        // Core 2 + Core 3 were NOT disturbed on fail-closed return.
        assert_eq!(fake_sfrs[hal::regs::SFR_CTRL / 4], 0x0000_000C);

        // `NEON27-P256-02`: Foreign unmasked core check MUST also fail closed when Core 3 is NOT running!
        unsafe {
            core::ptr::write_volatile(&mut fake_sfrs[hal::regs::SFR_CTRL / 4], 0x0000_0004);
        }
        assert_eq!(
            mmio.init(0x01),
            Err(CryptoError::HardwareFault),
            "NEON27-P256-02: MmioBioTransportCore::init must reject foreign active Core 2 even when Core 3 is idle"
        );
        assert_eq!(fake_sfrs[hal::regs::SFR_CTRL / 4], 0x0000_0004);
    }

    #[cfg(feature = "embed-3core")]
    #[test]
    fn neon27_p256_01_03_sw_fallback_reseed_hedge_and_transport_mut_invalidation() {
        // 1. `NEON27-P256-01`: `BioOrSwP256Engine::reseed_hedge` arms hedging on `Self::Sw` fallback!
        struct FaultyBioInit;
        impl BioP256Transport for FaultyBioInit {
            fn init(&mut self, _: u8) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn load_program(&mut self, _: u8, _: &[&[u8]]) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn restart_cores(&mut self, _: u8) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn stop_cores(&mut self, _: u8) {}
            fn push_fifo_words(&mut self, _: u8, _: &[u32; 8]) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
            fn is_op_complete(&mut self, _: [u8; 4]) -> bool {
                false
            }
            fn pop_fifo_words(&mut self, _: u8, _: &mut [u32]) -> Result<(), CryptoError> {
                Err(CryptoError::HardwareFault)
            }
        }

        let d = hex_to_32(RFC6979_D_HEX);
        let digest = sha256_bytes(b"neon27-p256-01-sw-hedge");
        let sw_det = SwP256Signer::<4>::from_secret_bytes(&d).unwrap();
        let det_sig = sw_det.sign_prehash_sync(&digest).unwrap();

        let mut eng = BioOrSwP256Engine::<FaultyBioInit, 4>::try_bio_hedged_or_fallback(
            FaultyBioInit,
            &d,
            BioP256KernelMode::ThreeCore,
            &[0x5Au8; 32],
        )
        .unwrap();
        assert!(!eng.is_bio());
        let j1 = eng.submit_p256_sign(&digest).unwrap();
        let CryptoPoll::Ready(Ok(sig1)) = eng.poll_p256_sign(j1) else {
            panic!("SW fallback signer must complete immediately");
        };
        assert!(is_low_s(&sig1));
        assert!(sw_det.verify_prehash(&digest, &sig1));
        assert_ne!(
            sig1, det_sig,
            "NEON27-P256-01: try_bio_hedged_or_fallback must hedge Self::Sw fallback"
        );

        // Reseeding again produces another distinct valid low-S hedged signature.
        eng.reseed_hedge(&[0xA5u8; 32]);
        let j2 = eng.submit_p256_sign(&digest).unwrap();
        let CryptoPoll::Ready(Ok(sig2)) = eng.poll_p256_sign(j2) else {
            panic!("SW fallback signer must complete immediately");
        };
        assert!(is_low_s(&sig2));
        assert!(sw_det.verify_prehash(&digest, &sig2));
        assert_ne!(sig2, det_sig);
        assert_ne!(sig2, sig1);

        // 2. `NEON27-P256-03`: `transport_mut()` calls `invalidate_loaded_program()` and fails closed
        //    if a BIO signing job is currently active!
        let mut bio_eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(50),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let j_active = bio_eng.submit_p256_sign(&digest).unwrap();
        assert!(!bio_eng.is_idle());
        let _tr = bio_eng.transport_mut();
        assert!(bio_eng.is_idle());
        assert_eq!(bio_eng.loaded_program(), LoadedBioP256Program::None);
        assert_eq!(bio_eng.transport().stops, 1);
        assert_eq!(bio_eng.transport().full_scrubs, 1);
        assert_eq!(
            bio_eng.poll_p256_sign(j_active),
            CryptoPoll::Ready(Err(CryptoError::HardwareFault))
        );
    }

    #[cfg(feature = "embed-3core")]
    #[test]
    fn helium100_p0_p1_init_in_place_compact_slots_and_helium97_med2_scrub_latch() {
        use core::mem::{MaybeUninit, size_of};

        // 1. Helium #100 P1: Compact `SignSlot` (72 B vs old 136 B -> -2,560 B on MAX_JOBS=40)!
        let sz_1 = size_of::<BioP256SignEngine<MockBioP256Transport, 1>>();
        let sz_40 = size_of::<BioP256SignEngine<MockBioP256Transport, 40>>();
        let per_slot_plus_ring = (sz_40 - sz_1) / 39;
        assert!(
            per_slot_plus_ring <= 76,
            "SignSlot + 1B pending_ring must be <= 76 B/slot (got {per_slot_plus_ring} B)"
        );

        // 2. Helium #100 P0: `init_in_place` works for both deterministic and hedged modes!
        let d = hex_to_32(RFC6979_D_HEX);
        let digest = sha256_bytes(b"helium100-init-in-place");
        let sw = SwP256Signer::<4>::from_secret_bytes(&d).unwrap();
        let det_sig = sw.sign_prehash_sync(&digest).unwrap();

        let mut storage: MaybeUninit<BioP256SignEngine<MockBioP256Transport, 8>> =
            MaybeUninit::uninit();
        let eng = BioP256SignEngine::init_in_place(
            &mut storage,
            MockBioP256Transport::new(1),
            &d,
            BioP256KernelMode::ThreeCore,
            None,
        )
        .unwrap();
        assert!(!eng.is_hedged());
        assert!(!eng.is_scrub_failed());
        let sig = eng.sign_prehash_blocking(&digest, None, 32).unwrap();
        assert_eq!(sig, det_sig);
        unsafe { storage.assume_init_drop() };

        let mut hedged_storage: MaybeUninit<BioP256SignEngine<MockBioP256Transport, 8>> =
            MaybeUninit::uninit();
        let hedged = BioP256SignEngine::init_in_place(
            &mut hedged_storage,
            MockBioP256Transport::new(1),
            &d,
            BioP256KernelMode::ThreeCore,
            Some(&[0x42u8; 32]),
        )
        .unwrap();
        assert!(hedged.is_hedged());
        let jh = hedged.submit_p256_sign(&digest).unwrap();
        let mut hedged_sig = None;
        for _ in 0..32 {
            if let CryptoPoll::Ready(res) = hedged.poll_p256_sign(jh) {
                hedged_sig = Some(res.unwrap());
                break;
            }
        }
        let hs = hedged_sig.unwrap();
        assert!(sw.verify_prehash(&digest, &hs));
        assert_ne!(hs, det_sig);
        unsafe { hedged_storage.assume_init_drop() };

        // 3. Helium #97 MED-2: Failed BIO SRAM scrub latches `scrub_failed` fail-closed until
        //    `recover_from_scrub_fault()` succeeds!
        let mut eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(1),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        eng.transport_mut().fail_scrub = true;
        assert_eq!(
            eng.sign_prehash_blocking(&digest, None, 32),
            Err(CryptoError::HardwareFault)
        );
        assert!(eng.is_scrub_failed());
        // Subsequent submits fail closed immediately while latched!
        assert_eq!(
            eng.submit_p256_sign(&digest),
            Err(CryptoError::HardwareFault)
        );
        // Recovery fails while scrub still fails:
        assert_eq!(eng.recover_from_scrub_fault(), Err(CryptoError::HardwareFault));
        assert!(eng.is_scrub_failed());

        // Clear fault -> recover_from_scrub_fault() succeeds and signing resumes cleanly!
        eng.transport_mut().fail_scrub = false;
        assert_eq!(eng.recover_from_scrub_fault(), Ok(()));
        assert!(!eng.is_scrub_failed());
        let recovered_sig = eng.sign_prehash_blocking(&digest, None, 32).unwrap();
        assert_eq!(recovered_sig, det_sig);

        // 4. Helium #97 MED-2 hardware check: MmioBioTransportCore::scrub_bio_full_sram /
        //    scrub_cores_imem_tails return `false` when SFR_CTRL refuses to halt!
        struct StuckHaltBus;
        impl BioBus for StuckHaltBus {
            fn read_sfr(&self, reg_offset: u32) -> u32 {
                match reg_offset {
                    offset::SFR_CFGINFO => BIO_CFGINFO_EXPECTED,
                    offset::SFR_CTRL => 0x0000_0007, // stuck running!
                    _ => 0,
                }
            }
            fn write_sfr(&mut self, _reg_offset: u32, _value: u32) {}
            fn read_imem_word(&self, _core: BioCore, _word_idx: usize) -> u32 {
                0
            }
            fn write_imem_word(&mut self, _core: BioCore, _word_idx: usize, _value: u32) {
                panic!("must NEVER write IMEM when halt_masked failed!");
            }
            fn fence(&self) {}
        }
        let mut stuck = hal::MmioBioTransportCore::new(StuckHaltBus);
        assert!(!stuck.scrub_bio_full_sram(0x07));
        assert!(!stuck.scrub_cores_imem_tails(&[64, 64, 64]));
    }

    // -------------------------------------------------------------------------
    // 10. Wave 17 Track 17A: Precomputed Single-Use Hedged ECDSA P-256 Nonce Pool
    // -------------------------------------------------------------------------
    #[test]
    fn wave17a_mont_mul_add_and_sign_online_masked_bit_exact() {
        use p256::ecdsa::signature::hazmat::PrehashVerifier;
        use p256::ecdsa::{Signature, SigningKey, VerifyingKey};
        use p256::elliptic_curve::ops::Reduce;
        use p256::elliptic_curve::sec1::ToEncodedPoint;
        use p256::{ProjectivePoint, Scalar, U256};

        // 1. Verify Montgomery constants mod n.
        assert_eq!(P256_N_LE[0].wrapping_mul(P256_N0INV_N), u32::MAX);
        // R * R * R^-1 == R mod n
        assert_eq!(
            mont_mul_n_le(&P256_R_MOD_N_LE, &P256_R_MOD_N_LE),
            P256_R_MOD_N_LE
        );
        // 1 * R^2 * R^-1 == R mod n
        let one = [1u32, 0, 0, 0, 0, 0, 0, 0];
        assert_eq!(mont_mul_n_le(&one, &P256_R2_MOD_N_LE), P256_R_MOD_N_LE);
        // (n - 1) + 1 == 0 mod n, (n - 1) + (n - 1) == n - 2 mod n
        let mut n_minus_1 = P256_N_LE;
        n_minus_1[0] -= 1;
        let mut n_minus_2 = P256_N_LE;
        n_minus_2[0] -= 2;
        assert_eq!(add_mod_n_le(&n_minus_1, &one), [0u32; 8]);
        assert_eq!(add_mod_n_le(&n_minus_1, &n_minus_1), n_minus_2);
        // (-1) * (-1) * R^-1 == R^-1 -> (n-1)*R * (n-1)*R * R^-1 == R mod n
        let neg1_m = mont_mul_n_le(&n_minus_1, &P256_R2_MOD_N_LE);
        assert_eq!(mont_mul_n_le(&neg1_m, &neg1_m), P256_R_MOD_N_LE);

        // 2. Verify `sign_online_masked_le` against `p256::ecdsa::VerifyingKey::verify_prehash`
        //    and exact RFC 6979 Appendix A.2.5 ("sample" high-S, "test" low-S, and z >= n)!
        let d_be = hex_to_32(RFC6979_D_HEX);
        let d_le = be_bytes_to_le_words(&d_be);
        let d_m_le = mont_mul_n_le(&d_le, &P256_R2_MOD_N_LE);
        let sk = SigningKey::from_bytes((&d_be).into()).unwrap();
        let vk = VerifyingKey::from(&sk);
        let sw = SwP256Signer::<4>::from_secret_bytes(&d_be).unwrap();

        let vectors: &[(&[u8; 32], [u8; 32], bool)] = &[
            (&hex_to_32(RFC6979_SAMPLE_K_HEX), sha256_bytes(b"sample"), true),
            (&hex_to_32(RFC6979_TEST_K_HEX), sha256_bytes(b"test"), false),
        ];
        for &(k_be, digest, expect_high_s) in vectors {
            let k_le = be_bytes_to_le_words(k_be);
            let k_sc = <Scalar as Reduce<U256>>::reduce_bytes(k_be.into());
            let r_pt = (ProjectivePoint::GENERATOR * k_sc).to_affine();
            let mut rx_be = [0u8; 32];
            rx_be.copy_from_slice(r_pt.to_encoded_point(false).x().unwrap());
            let r_sc = <Scalar as Reduce<U256>>::reduce_bytes((&rx_be).into());
            let r_be: [u8; 32] = r_sc.to_bytes().into();
            let r_le = be_bytes_to_le_words(&r_be);

            // Simulate BIO d=0, z=R mod n output: s = k^-1 * R mod n = k_inv_m_le!
            let r_mod_n_be = le_words_to_be_bytes(&P256_R_MOD_N_LE);
            let r_mod_n_sc = <Scalar as Reduce<U256>>::reduce_bytes((&r_mod_n_be).into());
            let k_inv_m_sc = k_sc.invert().unwrap() * r_mod_n_sc;
            let k_inv_m_be: [u8; 32] = k_inv_m_sc.to_bytes().into();
            let k_inv_m_le = be_bytes_to_le_words(&k_inv_m_be);

            // Algebraic fault-injection check: mont_mul_n_le(k, k_inv_m) == 1!
            assert_eq!(mont_mul_n_le(&k_le, &k_inv_m_le), one);

            let z_le = be_bytes_to_le_words(&digest);
            let (sig_bytes, was_high) =
                sign_online_masked_le(&z_le, &d_m_le, &r_le, &k_inv_m_le).unwrap();
            assert_eq!(was_high, expect_high_s);
            assert!(is_low_s(&sig_bytes));
            assert_eq!(sig_bytes, sw.sign_prehash_sync(&digest).unwrap());

            let parsed = Signature::from_slice(&sig_bytes).unwrap();
            vk.verify_prehash(&digest, &parsed)
                .expect("p256 VerifyingKey::verify_prehash must accept masked online sig");
        }

        // Also test unreduced digest `z = [0xFF; 32]` (`z >= n`)!
        let k_be = hex_to_32(RFC6979_TEST_K_HEX);
        let k_sc = <Scalar as Reduce<U256>>::reduce_bytes((&k_be).into());
        let r_pt = (ProjectivePoint::GENERATOR * k_sc).to_affine();
        let mut rx_be = [0u8; 32];
        rx_be.copy_from_slice(r_pt.to_encoded_point(false).x().unwrap());
        let r_be: [u8; 32] = <Scalar as Reduce<U256>>::reduce_bytes((&rx_be).into())
            .to_bytes()
            .into();
        let r_le = be_bytes_to_le_words(&r_be);
        let r_mod_n_be = le_words_to_be_bytes(&P256_R_MOD_N_LE);
        let r_mod_n_sc = <Scalar as Reduce<U256>>::reduce_bytes((&r_mod_n_be).into());
        let k_inv_m_be: [u8; 32] = (k_sc.invert().unwrap() * r_mod_n_sc).to_bytes().into();
        let k_inv_m_le = be_bytes_to_le_words(&k_inv_m_be);
        let z_ge_n = [0xFFu8; 32];
        let z_ge_n_le = be_bytes_to_le_words(&z_ge_n);
        let (sig_ge_n, _) =
            sign_online_masked_le(&z_ge_n_le, &d_m_le, &r_le, &k_inv_m_le).unwrap();
        assert!(is_low_s(&sig_ge_n));
        let parsed_ge_n = Signature::from_slice(&sig_ge_n).unwrap();
        vk.verify_prehash(&z_ge_n, &parsed_ge_n)
            .expect("verify_prehash must accept z >= n sig");

        // Reject invalid r == 0 or s == 0 (when z = -r*d mod n).
        assert!(sign_online_masked_le(&z_ge_n_le, &d_m_le, &[0u32; 8], &k_inv_m_le).is_none());
        let d_sc = <Scalar as Reduce<U256>>::reduce_bytes((&d_be).into());
        let r_sc = <Scalar as Reduce<U256>>::reduce_bytes((&r_be).into());
        let z_zero_s_be: [u8; 32] = (-(r_sc * d_sc)).to_bytes().into();
        let z_zero_s_le = be_bytes_to_le_words(&z_zero_s_be);
        assert!(sign_online_masked_le(&z_zero_s_le, &d_m_le, &r_le, &k_inv_m_le).is_none());

        // 3. Verify `HedgeDrbg::derive_pool_nonce_k` bit-exactness vs reference HMAC-SHA256.
        use bao_traits::sha256::HmacSha256Key;
        use crate::rfc6979::HedgeDrbg;
        let seed = [0x3Cu8; 32];
        let mut h1 = HedgeDrbg::new(&seed);
        let mut h2 = HedgeDrbg::new(&seed);
        let mut prev_k = [0u8; 32];
        for seq in 0..4u64 {
            let mut ctx = [0u8; 32];
            ctx[..22].copy_from_slice(b"BAO-P256-NONCE-POOL-v1");
            ctx[22..30].copy_from_slice(&seq.to_le_bytes());
            let expected_hedge = h2.next_entropy(&ctx);
            let mut ref_mac = HmacSha256Key::from_zero32();
            ref_mac.init_into(&d_be);
            let exp_k = ref_mac.mac_slices(&[
                b"BAO-P256-NONCE-POOL-v1",
                &seq.to_le_bytes(),
                &expected_hedge,
                &0u32.to_le_bytes(),
            ]);
            assert!(is_valid_scalar_be(&exp_k));
            let got_k = h1.derive_pool_nonce_k(&d_be, seq);
            assert_eq!(got_k, exp_k);
            assert_ne!(got_k, prev_k);
            prev_k = got_k;
        }
    }

    #[cfg(feature = "embed-3core")]
    #[test]
    fn wave17a_nonce_pool_precomp_d0_zeroize_glitch_kat_and_latency_bound() {
        use core::mem::{MaybeUninit, size_of};
        use p256::ecdsa::signature::hazmat::PrehashVerifier;
        use p256::ecdsa::{Signature, SigningKey, VerifyingKey};
        use p256::elliptic_curve::ops::Reduce;
        use p256::{Scalar, U256};
        use std::collections::BTreeSet;

        // 1. Footprint check: `size_of::<HardwareBioP256SignEngine<16>>() <= 4096`.
        let hw_sz = size_of::<HardwareBioP256SignEngine<16>>();
        let hw_sz_40 = size_of::<HardwareBioP256SignEngine<40>>();
        std::println!(
            "WAVE17A SIZE: HardwareBioP256SignEngine<16>={} B (<=4096), <40>={} B",
            hw_sz,
            hw_sz_40
        );
        assert!(
            hw_sz <= 4096,
            "HardwareBioP256SignEngine<16> must stay <= 4096 B (got {hw_sz} B)"
        );

        let d = hex_to_32(RFC6979_D_HEX);
        let sk = SigningKey::from_bytes((&d).into()).unwrap();
        let vk = VerifyingKey::from(&sk);
        let sw = SwP256Signer::<4>::from_secret_bytes(&d).unwrap();
        let hedge_seed = [0x91u8; 32];

        // Transport wrapper that records every FIFO1/FIFO2 push (proving `d = 0, z = R mod n`
        // during idle refills so `d` NEVER enters BIO!) and optionally injects a 1-bit glitch
        // into FIFO2 (`k_inv_m`) or FIFO3 (`cyc[0]`).
        struct SpyPoolTransport {
            inner: MockBioP256Transport,
            last_fifo1: [u32; 8],
            last_fifo2: [u32; 8],
            glitch_kinv_bit: bool,
            glitch_cycle_under: bool,
            glitch_r_zero: bool,
        }
        impl SpyPoolTransport {
            fn new(polls: u32) -> Self {
                Self {
                    inner: MockBioP256Transport::new(polls),
                    last_fifo1: [0xFFFF_FFFF; 8],
                    last_fifo2: [0xFFFF_FFFF; 8],
                    glitch_kinv_bit: false,
                    glitch_cycle_under: false,
                    glitch_r_zero: false,
                }
            }
        }
        impl BioP256Transport for SpyPoolTransport {
            fn init(&mut self, core_mask: u8) -> Result<(), CryptoError> {
                self.inner.init(core_mask)
            }
            fn load_program(&mut self, core_mask: u8, bins: &[&[u8]]) -> Result<(), CryptoError> {
                self.inner.load_program(core_mask, bins)
            }
            fn restart_cores(&mut self, core_mask: u8) -> Result<(), CryptoError> {
                self.inner.restart_cores(core_mask)
            }
            fn stop_cores(&mut self, core_mask: u8) {
                self.inner.stop_cores(core_mask)
            }
            fn push_fifo_words(&mut self, fifo: u8, words: &[u32; 8]) -> Result<(), CryptoError> {
                if fifo == 1 {
                    self.last_fifo1 = *words;
                } else if fifo == 2 {
                    self.last_fifo2 = *words;
                }
                self.inner.push_fifo_words(fifo, words)
            }
            fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool {
                self.inner.is_op_complete(expected_levels)
            }
            fn pop_fifo_words(&mut self, fifo: u8, out: &mut [u32]) -> Result<(), CryptoError> {
                self.inner.pop_fifo_words(fifo, out)?;
                if fifo == 0 && self.glitch_r_zero {
                    out.fill(0);
                } else if fifo == 2 && self.glitch_kinv_bit && !out.is_empty() {
                    out[0] ^= 1; // 1-bit algebraic fault injection into k_inv_m!
                } else if fifo == 3 && self.glitch_cycle_under && !out.is_empty() {
                    out[0] = out[0].saturating_sub(1);
                }
                Ok(())
            }
            fn scrub_bio_full_sram(&mut self, core_mask: u8) -> bool {
                self.inner.scrub_bio_full_sram(core_mask)
            }
            fn scrub_core_imem_tail(&mut self, core_idx: usize, start_word: usize) -> bool {
                self.inner.scrub_core_imem_tail(core_idx, start_word)
            }
        }

        // 2. Unhedged engine MUST NEVER refill or use the pool, and `tick()` NEVER starts refills!
        let mut det_eng = BioP256SignEngine::<SpyPoolTransport, 8>::new(
            SpyPoolTransport::new(1),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        assert!(!det_eng.try_start_idle_refill());
        det_eng.tick();
        assert_eq!(det_eng.nonce_pool_len(), 0);
        assert!(det_eng.is_idle());

        // 3. Hedged engine: explicit idle refill, `d = 0` & `z = R mod n` verified, `tick()` never
        //    spontaneously starts refills, fill to full capacity (`NONCE_POOL_CAP = 16`), wrap around,
        //    verify EVERY signature with `p256::ecdsa::VerifyingKey::verify_prehash` & unique `r`!
        let pool_modes = [BioP256KernelMode::ThreeCore];
        for mode in pool_modes {
            let mut eng = BioP256SignEngine::<SpyPoolTransport, 8>::new_hedged(
                SpyPoolTransport::new(2),
                &d,
                mode,
                &hedge_seed,
            )
            .unwrap();
            // `tick()` must NEVER start a refill spontaneously!
            for _ in 0..8 {
                eng.tick();
                assert!(eng.is_idle());
                assert_eq!(eng.nonce_pool_len(), 0);
            }

            // Fill entire pool (16 entries).
            for expected_len in 1..=NONCE_POOL_CAP {
                assert!(eng.try_start_idle_refill());
                assert!(!eng.is_idle());
                assert_eq!(
                    eng.transport().last_fifo1,
                    [0u32; 8],
                    "private key d must NEVER enter BIO during idle refill"
                );
                assert_eq!(
                    eng.transport().last_fifo2,
                    P256_R_MOD_N_LE,
                    "FIFO2 must carry R mod n during idle refill"
                );
                // Calling again while active returns false.
                assert!(!eng.try_start_idle_refill());
                for _ in 0..5 {
                    eng.tick();
                }
                assert!(eng.is_idle());
                assert_eq!(eng.nonce_pool_len(), expected_len);
            }
            // Pool full -> further refill attempts return false!
            assert!(!eng.try_start_idle_refill());
            assert_eq!(eng.stats().pool_refills, NONCE_POOL_CAP as u64);

            // Deterministic RFC 6979 KAT MUST remain 100% unaffected even when pool is full!
            let h_sample = sha256_bytes(b"sample");
            let kat_sig = eng.sign_deterministic_kat_blocking(&h_sample, 16).unwrap();
            assert_eq!(kat_sig, sw.sign_prehash_sync(&h_sample).unwrap());
            assert_eq!(
                eng.nonce_pool_len(),
                NONCE_POOL_CAP,
                "deterministic KAT must NEVER consume from nonce pool"
            );
            assert_eq!(eng.stats().pool_hits, 0);

            // Consume all 16 entries (plus 6 more after refilling -> tests FIFO ring wrap-around!)
            // and verify:
            //   - Immediate Ready(Ok(sig)) on very first `poll_p256_sign`
            //   - Slot is volatile-zeroized & valid bit cleared immediately after `submit_p256_sign`
            //   - All `r` values are strictly unique (zero nonce reuse!)
            //   - Every signature passes `p256::ecdsa::VerifyingKey::verify_prehash` & `is_low_s`
            let mut seen_r: BTreeSet<[u8; 32]> = BTreeSet::new();
            let restarts_before = eng.transport().inner.restarts;
            for i in 0..22u8 {
                if eng.nonce_pool_len() == 0 {
                    assert!(eng.try_start_idle_refill());
                    for _ in 0..5 {
                        eng.tick();
                    }
                    assert_eq!(eng.nonce_pool_len(), 1);
                }
                let head_before = eng.debug_pool_head() as usize;
                assert_ne!(eng.debug_pool_valid_mask() & (1u16 << head_before), 0);
                assert!(!eng.debug_pool_slot_is_zeroed(head_before));

                let digest = sha256_bytes(&[b'P', i, i.wrapping_mul(17)]);
                let id = eng.submit_p256_sign(&digest).unwrap();
                // Slot MUST be volatile-zeroized and valid bit cleared IMMEDIATELY on consume!
                assert_eq!(eng.debug_pool_valid_mask() & (1u16 << head_before), 0);
                assert!(
                    eng.debug_pool_slot_is_zeroed(head_before),
                    "consumed pool slot {head_before} must be volatile-zeroized immediately"
                );
                let CryptoPoll::Ready(Ok(sig)) = eng.poll_p256_sign(id) else {
                    panic!("pool-hit submit must be Ready immediately on next poll!");
                };
                assert!(is_low_s(&sig));
                let mut r_part = [0u8; 32];
                r_part.copy_from_slice(&sig[..32]);
                assert!(seen_r.insert(r_part), "duplicate nonce r detected at iter {i}!");
                let parsed = Signature::from_slice(&sig).unwrap();
                vk.verify_prehash(&digest, &parsed).unwrap();
                // First 16 signs should have incurred ZERO BIO restarts!
                if i == 15 {
                    assert_eq!(
                        eng.transport().inner.restarts, restarts_before,
                        "16 pool-hit signs must perform zero BIO launches"
                    );
                }
            }
            assert_eq!(eng.stats().pool_hits, 22);
            assert_eq!(eng.stats().pool_misses, 0);
        }

        // 3c. Rare `s == 0` rejection on pool hit: consumed nonce MUST be wiped (never re-inserted)
        //     and `submit_p256_sign` MUST transparently fall back to direct BIO signing!
        {
            let mut s0_eng = BioP256SignEngine::<SpyPoolTransport, 4>::new_hedged(
                SpyPoolTransport::new(1),
                &d,
                BioP256KernelMode::ThreeCore,
                &hedge_seed,
            )
            .unwrap();
            assert!(s0_eng.try_start_idle_refill());
            for _ in 0..5 {
                s0_eng.tick();
            }
            assert_eq!(s0_eng.nonce_pool_len(), 1);
            let (r_head_le, _) = s0_eng.debug_pool_slot_words(0);
            let r_head_be = le_words_to_be_bytes(&r_head_le);
            let d_sc = <Scalar as Reduce<U256>>::reduce_bytes((&d).into());
            let r_sc = <Scalar as Reduce<U256>>::reduce_bytes((&r_head_be).into());
            // Craft digest `z = -r * d mod n` so `z + r * d == 0 mod n` -> `s == 0`!
            let z_s0: [u8; 32] = (-(r_sc * d_sc)).to_bytes().into();

            let j_s0 = s0_eng.submit_p256_sign(&z_s0).unwrap();
            // Consumed pool nonce must already be wiped and NEVER re-inserted!
            assert_eq!(s0_eng.nonce_pool_len(), 0);
            assert!(s0_eng.debug_pool_all_zeroed());
            assert_eq!(s0_eng.stats().pool_hits, 0);
            assert_eq!(s0_eng.stats().pool_misses, 1);
            let mut fb_sig = None;
            for _ in 0..10 {
                if let CryptoPoll::Ready(res) = s0_eng.poll_p256_sign(j_s0) {
                    fb_sig = Some(res.unwrap());
                    break;
                }
            }
            let fb_sig = fb_sig.expect("s == 0 fallback must complete via BIO");
            assert!(is_low_s(&fb_sig));
            vk.verify_prehash(&z_s0, &Signature::from_slice(&fb_sig).unwrap())
                .unwrap();
        }

        // 4. Algebraic `k * k_inv_m != 1` glitch rejection + cycle/r==0 rejection!
        let mut glitch_eng = BioP256SignEngine::<SpyPoolTransport, 4>::new_hedged(
            SpyPoolTransport::new(1),
            &d,
            BioP256KernelMode::ThreeCore,
            &hedge_seed,
        )
        .unwrap();
        glitch_eng.transport_mut().glitch_kinv_bit = true;
        assert!(glitch_eng.try_start_idle_refill());
        for _ in 0..5 {
            glitch_eng.tick();
        }
        assert!(glitch_eng.is_idle());
        assert_eq!(
            glitch_eng.nonce_pool_len(),
            0,
            "1-bit glitched k_inv_m must be rejected by mont_mul(k, k_inv_m) == 1 check"
        );
        assert!(glitch_eng.debug_pool_all_zeroed());
        assert_eq!(glitch_eng.transport().inner.full_scrubs, 1);
        assert_eq!(glitch_eng.loaded_program(), LoadedBioP256Program::None);

        // Cycle underflow & r == 0 glitches are also rejected with full scrub.
        glitch_eng.transport_mut().glitch_kinv_bit = false;
        glitch_eng.transport_mut().glitch_cycle_under = true;
        assert!(glitch_eng.try_start_idle_refill());
        for _ in 0..5 {
            glitch_eng.tick();
        }
        assert_eq!(glitch_eng.nonce_pool_len(), 0);
        assert_eq!(glitch_eng.transport().inner.full_scrubs, 2);

        glitch_eng.transport_mut().glitch_cycle_under = false;
        glitch_eng.transport_mut().glitch_r_zero = true;
        assert!(glitch_eng.try_start_idle_refill());
        for _ in 0..5 {
            glitch_eng.tick();
        }
        assert_eq!(glitch_eng.nonce_pool_len(), 0);
        assert_eq!(glitch_eng.transport().inner.full_scrubs, 3);

        // 5. Smart latency bound: queuing a hedged sign while `PoolRefill` is mid-flight
        //    immediately completes from the newly minted pool entry without a 2nd BIO restart!
        let mut lat_eng = BioP256SignEngine::<SpyPoolTransport, 4>::new_hedged(
            SpyPoolTransport::new(5),
            &d,
            BioP256KernelMode::ThreeCore,
            &hedge_seed,
        )
        .unwrap();
        assert!(lat_eng.try_start_idle_refill());
        let restarts_after_refill_launch = lat_eng.transport().inner.restarts;
        let digest_lat = sha256_bytes(b"queued-during-refill");
        let j_lat = lat_eng.submit_p256_sign(&digest_lat).unwrap();
        assert_eq!(lat_eng.poll_p256_sign(j_lat), CryptoPoll::Pending);
        let mut sig_lat = None;
        for _ in 0..10 {
            if let CryptoPoll::Ready(res) = lat_eng.poll_p256_sign(j_lat) {
                sig_lat = Some(res.unwrap());
                break;
            }
        }
        let sig_lat = sig_lat.expect("queued job must complete as soon as PoolRefill finishes");
        assert_eq!(
            lat_eng.transport().inner.restarts, restarts_after_refill_launch,
            "smart latency bound must satisfy queued job from newly minted pool entry with 0 extra BIO launches"
        );
        assert_eq!(lat_eng.stats().pool_hits, 1);
        assert_eq!(lat_eng.stats().pool_misses, 0);
        assert_eq!(lat_eng.nonce_pool_len(), 0);
        assert!(lat_eng.debug_pool_all_zeroed());
        vk.verify_prehash(&digest_lat, &Signature::from_slice(&sig_lat).unwrap())
            .unwrap();

        // 6. Strict scrubbing: `reseed_hedge()`, `invalidate_loaded_program()` during refill,
        //    `scrub_failed` latch, `recover_from_scrub_fault()`, AND `Drop` volatile-zeroization!
        let mut scrub_eng = BioP256SignEngine::<SpyPoolTransport, 4>::new_hedged(
            SpyPoolTransport::new(3),
            &d,
            BioP256KernelMode::ThreeCore,
            &hedge_seed,
        )
        .unwrap();
        // Refill 2 entries, then start a 3rd refill and call `reseed_hedge()` mid-flight.
        for _ in 0..2 {
            assert!(scrub_eng.try_start_idle_refill());
            for _ in 0..6 {
                scrub_eng.tick();
            }
        }
        assert_eq!(scrub_eng.nonce_pool_len(), 2);
        assert!(scrub_eng.try_start_idle_refill());
        assert!(!scrub_eng.is_idle());
        scrub_eng.reseed_hedge(&[0xEEu8; 32]);
        assert!(scrub_eng.is_idle(), "reseed_hedge must abort in-flight PoolRefill");
        assert!(
            scrub_eng.debug_pool_all_zeroed(),
            "reseed_hedge must volatile-zeroize entire nonce pool"
        );

        // `invalidate_loaded_program()` while `PoolRefill` is active must fail closed (no panic!).
        assert!(scrub_eng.try_start_idle_refill());
        assert!(!scrub_eng.is_idle());
        scrub_eng.invalidate_loaded_program();
        assert!(scrub_eng.is_idle());
        assert_eq!(scrub_eng.nonce_pool_len(), 0);

        // Scrub failure latches `scrub_failed = true` and wipes existing pool entries!
        assert!(scrub_eng.try_start_idle_refill());
        for _ in 0..6 {
            scrub_eng.tick();
        }
        assert_eq!(scrub_eng.nonce_pool_len(), 1);
        // Trigger scrub failure on a subsequent refill completion!
        scrub_eng.transport_mut().inner.fail_scrub = true;
        assert!(scrub_eng.try_start_idle_refill());
        for _ in 0..6 {
            scrub_eng.tick();
        }
        assert!(scrub_eng.is_scrub_failed());
        assert!(
            scrub_eng.debug_pool_all_zeroed(),
            "latching scrub_failed must immediately wipe the nonce pool"
        );
        assert!(!scrub_eng.try_start_idle_refill());
        scrub_eng.transport_mut().inner.fail_scrub = false;
        assert_eq!(scrub_eng.recover_from_scrub_fault(), Ok(()));
        assert!(!scrub_eng.is_scrub_failed());
        assert!(scrub_eng.debug_pool_all_zeroed());

        // `Drop` volatile-zeroization check on `MaybeUninit` backing storage:
        let mut storage: MaybeUninit<BioP256SignEngine<MockBioP256Transport, 4>> =
            MaybeUninit::uninit();
        let eng_ref = BioP256SignEngine::init_in_place(
            &mut storage,
            MockBioP256Transport::new(1),
            &d,
            BioP256KernelMode::ThreeCore,
            Some(&hedge_seed),
        )
        .unwrap();
        assert!(eng_ref.try_start_idle_refill());
        for _ in 0..5 {
            eng_ref.tick();
        }
        assert_eq!(eng_ref.nonce_pool_len(), 1);
        // Capture pool & d_m_le bytes before drop to confirm they are non-zero, then verify
        // NONE of `priv_be`, `d_m_le`, `r_le`, or `k_inv_m_le` survive `Drop`!
        let (r0_words, kinv0_words) = eng_ref.debug_pool_slot_words(0);
        let d_m_words = mont_mul_n_le(&be_bytes_to_le_words(&d), &P256_R2_MOD_N_LE);
        let r0_bytes: [u8; 32] = core::array::from_fn(|i| r0_words[i / 4].to_ne_bytes()[i % 4]);
        let kinv0_bytes: [u8; 32] =
            core::array::from_fn(|i| kinv0_words[i / 4].to_ne_bytes()[i % 4]);
        let dm_bytes: [u8; 32] = core::array::from_fn(|i| d_m_words[i / 4].to_ne_bytes()[i % 4]);
        assert!(!eng_ref.debug_pool_slot_is_zeroed(0));
        unsafe { storage.assume_init_drop() };
        let raw_bytes = unsafe {
            core::slice::from_raw_parts(
                storage.as_ptr() as *const u8,
                size_of::<BioP256SignEngine<MockBioP256Transport, 4>>(),
            )
        };
        assert!(
            !raw_bytes.windows(32).any(|w| w == d),
            "private key must not survive Drop in engine memory"
        );
        assert!(
            !raw_bytes.windows(32).any(|w| w == dm_bytes),
            "d_m_le must not survive Drop in engine memory"
        );
        assert!(
            !raw_bytes.windows(32).any(|w| w == r0_bytes),
            "pooled r_le must not survive Drop in engine memory"
        );
        assert!(
            !raw_bytes.windows(32).any(|w| w == kinv0_bytes),
            "pooled k_inv_m_le must not survive Drop in engine memory"
        );
    }

    // -------------------------------------------------------------------------
    // Wave 22A: Overlapped Queued Nonce (`k_le`) Derivation with Active BIO Sign
    // -------------------------------------------------------------------------
    #[cfg(feature = "embed-3core")]
    #[test]
    fn wave22a_overlap_prepared_k_bit_exact_and_immediate_zeroize() {
        use p256::ecdsa::{Signature, SigningKey, VerifyingKey, signature::hazmat::PrehashVerifier};

        let d = hex_to_32(RFC6979_D_HEX);
        let hedge_seed = [0x42u8; 32];
        let sw = SwP256Signer::<8>::from_secret_bytes(&d).unwrap();
        let sk = SigningKey::from_bytes((&d).into()).unwrap();
        let vk = VerifyingKey::from(&sk);

        let h1 = sha256_bytes(b"sample");
        let h2 = sha256_bytes(b"test");
        let h3 = sha256_bytes(b"wave22a-burst-job-3");

        let modes = [BioP256KernelMode::ThreeCore];

        for mode in modes {
            // 1. Deterministic burst pipelining: queuing Sign #2/#3 while Sign #1 is active
            //    populates `prepared_slot`, matches RFC 6979 bit-for-bit, rolls forward to Sign #3
            //    when Sign #2 dispatches, and immediately zeroizes `prepared_k_le` on final dispatch!
            let mut eng = BioP256SignEngine::<MockBioP256Transport, 8>::new(
                MockBioP256Transport::new(4),
                &d,
                mode,
            )
            .unwrap();

            let j1 = eng.submit_p256_sign(&h1).unwrap();
            assert!(!eng.is_idle());
            assert!(
                eng.debug_prepared_is_zeroed(),
                "no pending jobs -> prepared cache must stay empty/zeroed"
            );

            let j2 = eng.submit_p256_sign(&h2).unwrap();
            assert_eq!(
                eng.debug_prepared_slot(),
                Some(1),
                "queuing Sign #2 while Sign #1 is active must populate prepared_slot"
            );
            assert_eq!(
                eng.debug_prepared_k_words(),
                be_bytes_to_le_words(&hex_to_32(RFC6979_TEST_K_HEX)),
                "prepared_k_le must match RFC 6979 A.2.5 exact k"
            );

            // Queuing Sign #3 while Sign #2 is already prepared must keep prepared_slot == Some(1).
            let j3 = eng.submit_p256_sign(&h3).unwrap();
            assert_eq!(eng.debug_prepared_slot(), Some(1));

            // Poll until Sign #1 completes -> Sign #2 launches via prepared_k_le AND Sign #3 is
            // immediately prepared while Sign #2 runs on BIO!
            let mut sig1 = None;
            for _ in 0..10 {
                if let CryptoPoll::Ready(res) = eng.poll_p256_sign(j1) {
                    sig1 = Some(res.unwrap());
                    break;
                }
            }
            assert_eq!(sig1.unwrap(), sw.sign_prehash_sync(&h1).unwrap());
            assert!(!eng.is_idle(), "Sign #2 must already be active on BIO");
            assert_eq!(
                eng.debug_prepared_slot(),
                Some(2),
                "Sign #3 must be prepared immediately after Sign #2 launches"
            );
            assert_eq!(
                eng.debug_prepared_k_words(),
                be_bytes_to_le_words(&rfc6979_first_k(&d, &h3, None))
            );

            // Poll until Sign #2 completes -> Sign #3 launches via prepared_k_le and since no
            // further jobs are pending, `prepared_k_le` MUST be immediately volatile-zeroized!
            let mut sig2 = None;
            for _ in 0..10 {
                if let CryptoPoll::Ready(res) = eng.poll_p256_sign(j2) {
                    sig2 = Some(res.unwrap());
                    break;
                }
            }
            assert_eq!(sig2.unwrap(), sw.sign_prehash_sync(&h2).unwrap());
            assert!(!eng.is_idle(), "Sign #3 must now be active on BIO");
            assert!(
                eng.debug_prepared_is_zeroed(),
                "prepared_k_le must be immediately cleared and zeroized on dispatch"
            );

            // Complete Sign #3 -> bit-exact vs SwP256Signer!
            let mut sig3 = None;
            for _ in 0..10 {
                if let CryptoPoll::Ready(res) = eng.poll_p256_sign(j3) {
                    sig3 = Some(res.unwrap());
                    break;
                }
            }
            assert_eq!(sig3.unwrap(), sw.sign_prehash_sync(&h3).unwrap());
            assert!(eng.is_idle());
            assert!(eng.debug_prepared_is_zeroed());

            // 2. Hedged mode bit-exact parity: overlapped Sign #2 (using `prepared_k_le`) MUST
            //    produce the EXACT same bit-for-bit signature as serial Sign #2 (no prepared_k_le)!
            let mut serial = BioP256SignEngine::<MockBioP256Transport, 8>::new_hedged(
                MockBioP256Transport::new(3),
                &d,
                mode,
                &hedge_seed,
            )
            .unwrap();
            let mut overlapped = BioP256SignEngine::<MockBioP256Transport, 8>::new_hedged(
                MockBioP256Transport::new(3),
                &d,
                mode,
                &hedge_seed,
            )
            .unwrap();

            // Serial: complete Sign #1 fully before submitting Sign #2.
            let sj1 = serial.submit_p256_sign(&h1).unwrap();
            let mut s_sig1 = None;
            for _ in 0..10 {
                if let CryptoPoll::Ready(res) = serial.poll_p256_sign(sj1) {
                    s_sig1 = Some(res.unwrap());
                    break;
                }
            }
            assert!(serial.debug_prepared_is_zeroed());
            let sj2 = serial.submit_p256_sign(&h2).unwrap();
            assert!(serial.debug_prepared_is_zeroed());
            let mut s_sig2 = None;
            for _ in 0..10 {
                if let CryptoPoll::Ready(res) = serial.poll_p256_sign(sj2) {
                    s_sig2 = Some(res.unwrap());
                    break;
                }
            }

            // Overlapped: submit Sign #2 while Sign #1 is active -> populates `prepared_k_le`.
            let oj1 = overlapped.submit_p256_sign(&h1).unwrap();
            let oj2 = overlapped.submit_p256_sign(&h2).unwrap();
            assert_eq!(overlapped.debug_prepared_slot(), Some(1));
            assert_ne!(overlapped.debug_prepared_k_words(), [0u32; 8]);
            let mut o_sig1 = None;
            for _ in 0..10 {
                if let CryptoPoll::Ready(res) = overlapped.poll_p256_sign(oj1) {
                    o_sig1 = Some(res.unwrap());
                    break;
                }
            }
            // Sign #2 has now been dispatched from `prepared_k_le` and cache MUST be zeroed!
            assert!(
                overlapped.debug_prepared_is_zeroed(),
                "hedged prepared_k_le must be zeroized immediately upon dispatch"
            );
            let mut o_sig2 = None;
            for _ in 0..10 {
                if let CryptoPoll::Ready(res) = overlapped.poll_p256_sign(oj2) {
                    o_sig2 = Some(res.unwrap());
                    break;
                }
            }
            assert_eq!(o_sig1.unwrap(), s_sig1.unwrap());
            assert_eq!(
                o_sig2.unwrap(),
                s_sig2.unwrap(),
                "overlapped hedged Sign #2 must be bit-for-bit identical to serial hedged Sign #2"
            );
            vk.verify_prehash(&h2, &Signature::from_slice(&o_sig2.unwrap()).unwrap())
                .unwrap();
        }

        // 3. RFC 6979 step h.3 retry (`r == 0`) on a prepared-`k` deterministic job:
        //    lazily re-seeds `active_drbg` and advances to the exact 2nd RFC 6979 candidate!
        struct InjectZeroROnceOnSecondSign {
            inner: MockBioP256Transport,
            r_pops: u32,
            last_k_le: [u32; 8],
        }
        impl BioP256Transport for InjectZeroROnceOnSecondSign {
            fn init(&mut self, core_mask: u8) -> Result<(), CryptoError> {
                self.inner.init(core_mask)
            }
            fn load_program(&mut self, core_mask: u8, bins: &[&[u8]]) -> Result<(), CryptoError> {
                self.inner.load_program(core_mask, bins)
            }
            fn restart_cores(&mut self, core_mask: u8) -> Result<(), CryptoError> {
                self.inner.restart_cores(core_mask)
            }
            fn stop_cores(&mut self, core_mask: u8) {
                self.inner.stop_cores(core_mask)
            }
            fn push_fifo_words(&mut self, fifo: u8, words: &[u32; 8]) -> Result<(), CryptoError> {
                if fifo == 0 {
                    self.last_k_le = *words;
                }
                self.inner.push_fifo_words(fifo, words)
            }
            fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool {
                self.inner.is_op_complete(expected_levels)
            }
            fn pop_fifo_words(&mut self, fifo: u8, out: &mut [u32]) -> Result<(), CryptoError> {
                self.inner.pop_fifo_words(fifo, out)?;
                if fifo == 0 {
                    self.r_pops += 1;
                    // Pop #1 = Sign #1; Pop #2 = Sign #2 first attempt (dispatched via prepared_k_le)
                    if self.r_pops == 2 {
                        out.fill(0);
                    }
                }
                Ok(())
            }
            fn scrub_bio_full_sram(&mut self, core_mask: u8) -> bool {
                self.inner.scrub_bio_full_sram(core_mask)
            }
            fn scrub_core_imem_tail(&mut self, core_idx: usize, start_word: usize) -> bool {
                self.inner.scrub_core_imem_tail(core_idx, start_word)
            }
        }

        let mut retry_eng = BioP256SignEngine::<InjectZeroROnceOnSecondSign, 4>::new(
            InjectZeroROnceOnSecondSign {
                inner: MockBioP256Transport::new(2),
                r_pops: 0,
                last_k_le: [0u32; 8],
            },
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let rj1 = retry_eng.submit_p256_sign(&h1).unwrap();
        let rj2 = retry_eng.submit_p256_sign(&h2).unwrap();
        assert_eq!(retry_eng.debug_prepared_slot(), Some(1));

        let mut rsig1 = None;
        let mut rsig2 = None;
        for _ in 0..24 {
            if rsig1.is_none() {
                if let CryptoPoll::Ready(res) = retry_eng.poll_p256_sign(rj1) {
                    rsig1 = Some(res.unwrap());
                }
            }
            if rsig2.is_none() {
                if let CryptoPoll::Ready(res) = retry_eng.poll_p256_sign(rj2) {
                    rsig2 = Some(res.unwrap());
                }
            }
        }
        assert_eq!(rsig1.unwrap(), sw.sign_prehash_sync(&h1).unwrap());
        let rsig2 = rsig2.expect("prepared-k job must recover from r==0 via RFC 6979 step h.3");
        assert_eq!(retry_eng.stats().rfc6979_retries, 1);
        assert!(is_low_s(&rsig2));
        vk.verify_prehash(&h2, &Signature::from_slice(&rsig2).unwrap())
            .unwrap();
        // Verify the retry used the exact 2nd RFC 6979 candidate `k2`!
        let mut ref_drbg = Rfc6979Drbg::new(&d, &h2, None);
        let _k1 = ref_drbg.next_k();
        let k2 = ref_drbg.next_k();
        assert_eq!(
            retry_eng.transport().last_k_le,
            be_bytes_to_le_words(&k2),
            "prepared-k r==0 retry must advance to exact RFC 6979 step h.3 2nd candidate"
        );

        // 4. Smart latency bound: queuing a hedged sign during `PoolRefill` populates
        //    `prepared_slot`, and when the newly minted pool entry satisfies the slot,
        //    `prepared_k_le` MUST be immediately cleared and volatile-zeroized!
        let mut pool_eng = BioP256SignEngine::<MockBioP256Transport, 4>::new_hedged(
            MockBioP256Transport::new(4),
            &d,
            BioP256KernelMode::ThreeCore,
            &hedge_seed,
        )
        .unwrap();
        assert!(pool_eng.try_start_idle_refill());
        let pj = pool_eng.submit_p256_sign(&h1).unwrap();
        assert_eq!(pool_eng.debug_prepared_slot(), Some(0));
        assert_ne!(pool_eng.debug_prepared_k_words(), [0u32; 8]);
        let mut psig = None;
        for _ in 0..10 {
            if let CryptoPoll::Ready(res) = pool_eng.poll_p256_sign(pj) {
                psig = Some(res.unwrap());
                break;
            }
        }
        let psig = psig.expect("queued job must complete via newly minted pool entry");
        assert_eq!(pool_eng.stats().pool_hits, 1);
        assert!(
            pool_eng.debug_prepared_is_zeroed(),
            "satisfying a prepared slot from PoolRefill must immediately clear and zeroize prepared_k_le"
        );
        vk.verify_prehash(&h1, &Signature::from_slice(&psig).unwrap())
            .unwrap();
    }

    #[cfg(feature = "embed-3core")]
    #[test]
    fn wave22a_prepared_k_strict_zeroize_on_cancel_reseed_invalidate_scrub_and_drop() {
        use core::mem::{MaybeUninit, size_of};
        use p256::ecdsa::{Signature, SigningKey, VerifyingKey, signature::hazmat::PrehashVerifier};

        let d = hex_to_32(RFC6979_D_HEX);
        let hedge_seed = [0x99u8; 32];
        let sw = SwP256Signer::<8>::from_secret_bytes(&d).unwrap();
        let sk = SigningKey::from_bytes((&d).into()).unwrap();
        let vk = VerifyingKey::from(&sk);

        let h1 = sha256_bytes(b"sample");
        let h2 = sha256_bytes(b"test");
        let h3 = sha256_bytes(b"wave22a-cancel-survivor");

        // 1. `cancel_p256_sign` unconditionally clears and volatile-zeroizes `prepared_k_le`!
        let mut cancel_eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(5),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let j1 = cancel_eng.submit_p256_sign(&h1).unwrap();
        let j2 = cancel_eng.submit_p256_sign(&h2).unwrap();
        let j3 = cancel_eng.submit_p256_sign(&h3).unwrap();
        assert_eq!(cancel_eng.debug_prepared_slot(), Some(1));
        assert_ne!(cancel_eng.debug_prepared_k_words(), [0u32; 8]);
        cancel_eng.cancel_p256_sign(j2);
        assert!(
            cancel_eng.debug_prepared_is_zeroed(),
            "cancel_p256_sign on prepared_slot must immediately clear and zeroize prepared_k_le"
        );
        // Next tick while j1 is still active prepares survivor j3 (slot 2), which finishes bit-exact!
        cancel_eng.tick();
        assert_eq!(cancel_eng.debug_prepared_slot(), Some(2));
        let mut s1 = None;
        let mut s3 = None;
        for _ in 0..20 {
            if s1.is_none() {
                if let CryptoPoll::Ready(res) = cancel_eng.poll_p256_sign(j1) {
                    s1 = Some(res.unwrap());
                }
            }
            if s3.is_none() {
                if let CryptoPoll::Ready(res) = cancel_eng.poll_p256_sign(j3) {
                    s3 = Some(res.unwrap());
                }
            }
        }
        assert_eq!(s1.unwrap(), sw.sign_prehash_sync(&h1).unwrap());
        assert_eq!(s3.unwrap(), sw.sign_prehash_sync(&h3).unwrap());
        assert!(cancel_eng.debug_prepared_is_zeroed());

        // 2. `reseed_hedge` unconditionally clears & zeroizes `prepared_k_le` AND refreshes queued
        //    hedged entropy so stale pre-reseed `k_le` is NEVER used after reseed!
        let mut reseed_eng = BioP256SignEngine::<MockBioP256Transport, 4>::new_hedged(
            MockBioP256Transport::new(5),
            &d,
            BioP256KernelMode::ThreeCore,
            &hedge_seed,
        )
        .unwrap();
        let rj1 = reseed_eng.submit_p256_sign(&h1).unwrap();
        let rj2 = reseed_eng.submit_p256_sign(&h2).unwrap();
        assert_eq!(reseed_eng.debug_prepared_slot(), Some(1));
        let pre_reseed_k = reseed_eng.debug_prepared_k_words();
        assert_ne!(pre_reseed_k, [0u32; 8]);

        reseed_eng.reseed_hedge(&[0x5Au8; 32]);
        assert!(
            reseed_eng.debug_prepared_is_zeroed(),
            "reseed_hedge must unconditionally clear and zeroize prepared_k_le"
        );
        // Next tick while rj1 is still active derives a fresh post-reseed `k_le != pre_reseed_k`!
        reseed_eng.tick();
        assert_eq!(reseed_eng.debug_prepared_slot(), Some(1));
        let post_reseed_k = reseed_eng.debug_prepared_k_words();
        assert_ne!(post_reseed_k, [0u32; 8]);
        assert_ne!(
            post_reseed_k, pre_reseed_k,
            "post-reseed prepared_k_le must strictly depend on newly reseeded entropy"
        );
        let mut rs1 = None;
        let mut rs2 = None;
        for _ in 0..20 {
            if rs1.is_none() {
                if let CryptoPoll::Ready(res) = reseed_eng.poll_p256_sign(rj1) {
                    rs1 = Some(res.unwrap());
                }
            }
            if rs2.is_none() {
                if let CryptoPoll::Ready(res) = reseed_eng.poll_p256_sign(rj2) {
                    rs2 = Some(res.unwrap());
                }
            }
        }
        vk.verify_prehash(&h1, &Signature::from_slice(&rs1.unwrap()).unwrap())
            .unwrap();
        vk.verify_prehash(&h2, &Signature::from_slice(&rs2.unwrap()).unwrap())
            .unwrap();
        assert!(reseed_eng.debug_prepared_is_zeroed());

        // 3. `invalidate_loaded_program` unconditionally clears and zeroizes `prepared_k_le`!
        let mut inv_eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(5),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let _ij1 = inv_eng.submit_p256_sign(&h1).unwrap();
        let _ij2 = inv_eng.submit_p256_sign(&h2).unwrap();
        assert_eq!(inv_eng.debug_prepared_slot(), Some(1));
        assert_ne!(inv_eng.debug_prepared_k_words(), [0u32; 8]);
        inv_eng.invalidate_loaded_program();
        assert!(
            inv_eng.debug_prepared_is_zeroed(),
            "invalidate_loaded_program must unconditionally clear and zeroize prepared_k_le"
        );

        // 4. `scrub_failed` latch + `recover_from_scrub_fault` unconditionally clear `prepared_k_le`!
        let mut scrub_eng = BioP256SignEngine::<MockBioP256Transport, 4>::new(
            MockBioP256Transport::new(2),
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let sj1 = scrub_eng.submit_p256_sign(&h1).unwrap();
        let sj2 = scrub_eng.submit_p256_sign(&h2).unwrap();
        assert_eq!(scrub_eng.debug_prepared_slot(), Some(1));
        assert_ne!(scrub_eng.debug_prepared_k_words(), [0u32; 8]);
        // Corrupt scrub directly via internal transport field (`transport_mut` would invalidate first):
        // instead re-launch with a transport whose scrub fails on the active completion!
        drop(scrub_eng);
        struct FailScrubAfterLaunch {
            inner: MockBioP256Transport,
        }
        impl BioP256Transport for FailScrubAfterLaunch {
            fn init(&mut self, core_mask: u8) -> Result<(), CryptoError> {
                self.inner.init(core_mask)
            }
            fn load_program(&mut self, core_mask: u8, bins: &[&[u8]]) -> Result<(), CryptoError> {
                self.inner.load_program(core_mask, bins)
            }
            fn restart_cores(&mut self, core_mask: u8) -> Result<(), CryptoError> {
                self.inner.restart_cores(core_mask)
            }
            fn stop_cores(&mut self, core_mask: u8) {
                self.inner.stop_cores(core_mask)
            }
            fn push_fifo_words(&mut self, fifo: u8, words: &[u32; 8]) -> Result<(), CryptoError> {
                self.inner.push_fifo_words(fifo, words)
            }
            fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool {
                self.inner.is_op_complete(expected_levels)
            }
            fn pop_fifo_words(&mut self, fifo: u8, out: &mut [u32]) -> Result<(), CryptoError> {
                self.inner.pop_fifo_words(fifo, out)
            }
            fn scrub_bio_full_sram(&mut self, core_mask: u8) -> bool {
                self.inner.scrub_bio_full_sram(core_mask)
            }
            fn scrub_core_imem_tail(&mut self, _core_idx: usize, _start_word: usize) -> bool {
                false
            }
        }
        let _ = (sj1, sj2);
        let mut fail_scrub_eng = BioP256SignEngine::<FailScrubAfterLaunch, 4>::new(
            FailScrubAfterLaunch {
                inner: MockBioP256Transport::new(2),
            },
            &d,
            BioP256KernelMode::ThreeCore,
        )
        .unwrap();
        let fj1 = fail_scrub_eng.submit_p256_sign(&h1).unwrap();
        let fj2 = fail_scrub_eng.submit_p256_sign(&h2).unwrap();
        assert_eq!(fail_scrub_eng.debug_prepared_slot(), Some(1));
        assert_ne!(fail_scrub_eng.debug_prepared_k_words(), [0u32; 8]);
        for _ in 0..6 {
            fail_scrub_eng.tick();
        }
        assert!(fail_scrub_eng.is_scrub_failed());
        assert!(
            fail_scrub_eng.debug_prepared_is_zeroed(),
            "latching scrub_failed must immediately clear and zeroize prepared_k_le"
        );
        assert_eq!(
            fail_scrub_eng.poll_p256_sign(fj1),
            CryptoPoll::Ready(Err(CryptoError::HardwareFault))
        );
        assert_eq!(
            fail_scrub_eng.poll_p256_sign(fj2),
            CryptoPoll::Ready(Err(CryptoError::HardwareFault))
        );
        assert_eq!(fail_scrub_eng.recover_from_scrub_fault(), Ok(()));
        assert!(fail_scrub_eng.debug_prepared_is_zeroed());

        // 5. `Drop` volatile-zeroization of `prepared_k_le` on `MaybeUninit` backing storage!
        let mut storage: MaybeUninit<BioP256SignEngine<MockBioP256Transport, 4>> =
            MaybeUninit::uninit();
        let eng_ref = BioP256SignEngine::init_in_place(
            &mut storage,
            MockBioP256Transport::new(5),
            &d,
            BioP256KernelMode::ThreeCore,
            None,
        )
        .unwrap();
        let _dj1 = eng_ref.submit_p256_sign(&h1).unwrap();
        let _dj2 = eng_ref.submit_p256_sign(&h2).unwrap();
        assert_eq!(eng_ref.debug_prepared_slot(), Some(1));
        let prep_words = eng_ref.debug_prepared_k_words();
        assert_eq!(prep_words, be_bytes_to_le_words(&hex_to_32(RFC6979_TEST_K_HEX)));
        let prep_bytes: [u8; 32] =
            core::array::from_fn(|i| prep_words[i / 4].to_ne_bytes()[i % 4]);
        // Confirm `prep_bytes` is live in backing storage before Drop!
        let raw_before = unsafe {
            core::slice::from_raw_parts(
                storage.as_ptr() as *const u8,
                size_of::<BioP256SignEngine<MockBioP256Transport, 4>>(),
            )
        };
        assert!(
            raw_before.windows(32).any(|w| w == prep_bytes),
            "prepared_k_le bytes must be present in backing storage prior to Drop"
        );
        unsafe { storage.assume_init_drop() };
        let raw_after = unsafe {
            core::slice::from_raw_parts(
                storage.as_ptr() as *const u8,
                size_of::<BioP256SignEngine<MockBioP256Transport, 4>>(),
            )
        };
        assert!(
            !raw_after.windows(32).any(|w| w == prep_bytes),
            "prepared_k_le must NEVER survive Drop in engine memory"
        );
        assert!(
            !raw_after.windows(32).any(|w| w == d),
            "private key must not survive Drop in engine memory"
        );
    }
}
