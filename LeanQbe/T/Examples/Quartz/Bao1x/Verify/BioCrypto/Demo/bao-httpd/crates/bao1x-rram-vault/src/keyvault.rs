//! Sv32 M/S-Mode Key-Vault Boundary (`0x603D_9000..0x603D_A000`), compatible with
//! `dabao-sdk/src/mmu/bao_keyvault.c` and hardened against `BLEP-002` / `BLEP-004` / `BLEP-006`.
//!
//! # Architectural Design Notes (Grounded in Baochip-1x Silicon)
//! 1. **Why `0x603D_9000..0x603D_A000` instead of RRAM Key Slots or Data Slots?**
//!    - Crypto Key Slots (`0x603F_0000..0x603F_FFFF`) are **DEPRECATED & BROKEN in silicon** on
//!      both A0 and A1 steppings (`BLEP-004` / `ECO16a.2`). Never use them!
//!    - `boot1` (`boot1/src/secboot.rs:142`) **already seals `COREUSER`** (`cu.set(); cu.protect();`)
//!      before jumping to bare-metal `0x6006_0000`. Consequently, bare-metal M-mode cannot
//!      reconfigure `COREUSER` to claim RRAM Data Slots (`0x603E_0000`), which require Sv32 ASID 3.
//!    - Placing the Key-Vault in the final 4 KiB user RRAM page (`KEYVAULT_BASE = 0x603D_9000`)
//!      matches `dabao-sdk/src/mmu/bao_keyvault.c` and allows hardware Sv32 page-table isolation
//!      on Day 1!
//! 2. **Sv32 Page-Table Isolation Invariants (`dabao-sdk/src/mmu/bao_mmu.c`)**:
//!    - VexRiscv has **no RISC-V PMP CSRs**. Isolation is enforced via Sv32 page tables with
//!      `mstatus.MPRV = 1` in M-mode services (`bao_mmu.c:429`).
//!    - S-mode `httpd-tls` (`s_app_root`) MUST **NEVER** map:
//!      - `0x4000_0000..0x4008_0000` (RRC `0x4000_0000`, SCE, SYSCTRL, EVC `0x4004_4000`)
//!      - `0x6000_0000..0x6006_0000` (`boot0` + `boot1`)
//!      - `0x603D_9000..0x603D_A000` (`KEYVAULT_BASE` — private keys!)
//!      - `0x603D_A000..0x6080_0000` (OWCs, ACLs, Data Slots, deprecated Key Slots, IFR)
//!    - Even on A0 (`-WA`) silicon where `RRCCR[14:10]` can bypass RRAM HW ACLs (`BLEP-004`),
//!      keeping `0x4000_0000` unmapped from S-mode prevents untrusted HTTP/TLS code from touching
//!      `RRC_CR`.
//!    - **BIO DMA Warning (`BLEP-002`)**: BIO cores bypass the CPU Sv32 MMU. **NEVER** set
//!      `BIO SFR_CONFIG[7]` (`DISABLE_FILTER_MEM`, which disables BOTH memory & peripheral
//!      filters!). Configure `SFR_FILTER_BASE/BOUNDS` exclusively to designated IFRAM0/1 buffers
//!      so a compromised BIO kernel can never read `0x603D_9000` or write RRAM!
//! 3. **Signing Backend (`BLEP-006`)**:
//!    - Unlike stock `dabao-sdk/bao_keyvault.c` (which calls SCE PKE `ecdsa_sign_hash`), this
//!      M-mode Key-Vault signs using constant-time [`SwP256Signer`] (or our parallel 0-jitter
//!      open-RTL BIO P-256 engine), completely avoiding `BLEP-005`/`BLEP-006` and SCERAM wipes!
//!
//! # Binary Record Format (100% compatible with `dabao-sdk/src/mmu/bao_keyvault.c`)
//! Total record length: **136 bytes** (stored in 5 × 32 B = 160 B RRAM words):
//! - `0..4`:   magic `"BKV1"` (`0x3156_4B42` LE)
//! - `4..8`:   curve ID (`u32` LE, `PKE_SECP256R1 = 0x82`)
//! - `8..40`:  32-byte big-endian P-256 private scalar `d`
//! - `40..104`: 64-byte big-endian uncompressed public key `X (32 B) || Y (32 B)`
//! - `104..136`: 32-byte `SHA-256` digest over bytes `0..104`

use bao_traits::sha256::sha256;
use bao_traits::CryptoError;
use p256::ecdsa::SigningKey;
use subtle::ConstantTimeEq;
use zeroize::Zeroizing;

use crate::rram::{
    KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, RRAM_WORD_SIZE, RramBackend, RramError, RramRegion, SimRram,
};
use crate::signer::{SwP256Signer, derive_pub_sec1, tls13_server_cert_verify_digest};

/// `"BKV1"` magic matching `dabao-sdk/src/mmu/bao_keyvault.c`.
pub const BKV1_MAGIC: [u8; 4] = *b"BKV1";
/// Curve ID for NIST P-256 matching `dabao-sdk/src/bao1x/hardware_pke/include/hardware/pke.h`.
pub const BKV1_CURVE_P256: u32 = 0x82; // PKE_SECP256R1
/// Destruction confirmation magic matching `dabao-sdk/src/mmu/bao_keyvault.h` (`"DEST"`).
pub const KEYVAULT_DESTROY_MAGIC: u32 = 0x4445_5354;

/// Binary offsets inside a `"BKV1"` record.
pub const BKV1_BODY_LEN: usize = 104;
pub const BKV1_RECORD_LEN: usize = 136;
/// Rounded up to 32-byte RRAM word granularity (`5 × 32 B = 160 B`).
pub const BKV1_RRAM_SPAN: usize = 160;
/// Canonical 5-word wipe order: invalidates word 0 (`"BKV1"` magic) strictly FIRST (`Audit #89`).
const BKV1_WIPE_ORDER: [usize; BKV1_RRAM_SPAN / RRAM_WORD_SIZE] = [0, 1, 2, 3, 4];
const OFF_CURVE: usize = 4;
const OFF_PRIV: usize = 8;
const OFF_PUB: usize = 40;
const OFF_SUM: usize = 104;

/// Separate domain-isolated key slots inside the 4 KiB M-mode Key-Vault page (`0x603D_9000`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeyVaultSlot {
    /// Offset `+0x000` (`0x603D_9000`): TLS 1.3 leaf P-256 key (100% `dabao-sdk` compatible).
    TlsLeaf,
    /// Offset `+0x100` (`0x603D_9100`): ACME v2 account P-256 key.
    AcmeAccount,
    /// Offset `+0x200` (`0x603D_9200`): SSH host ECDSA P-256 (`ecdsa-sha2-nistp256`) key.
    SshHost,
}

impl KeyVaultSlot {
    /// All Key-Vault slots in ascending offset order.
    pub const ALL: [Self; 3] = [Self::TlsLeaf, Self::AcmeAccount, Self::SshHost];

    pub const fn offset(self) -> usize {
        match self {
            Self::TlsLeaf => 0x000,
            Self::AcmeAccount => 0x100,
            Self::SshHost => 0x200,
        }
    }
}

// Compile-time invariants: every Key-Vault slot is 32-byte RRAM word aligned, strictly inside
// the 4 KiB Key-Vault page (`KEYVAULT_SIZE = 0x1000`), and pairwise non-overlapping with every
// other slot's full 160-byte (`BKV1_RRAM_SPAN`) RRAM span.
const _: () = {
    assert!(BKV1_RRAM_SPAN == 0x0A0);
    assert!(BKV1_RRAM_SPAN % RRAM_WORD_SIZE == 0);
    assert!(KEYVAULT_SIZE == 0x1000);
    assert!(KeyVaultSlot::TlsLeaf.offset() == 0x000);
    assert!(KeyVaultSlot::AcmeAccount.offset() == 0x100);
    assert!(KeyVaultSlot::SshHost.offset() == 0x200);

    let slots = KeyVaultSlot::ALL;
    let mut i = 0;
    while i < slots.len() {
        let start = slots[i].offset();
        let end = start + BKV1_RRAM_SPAN;
        assert!(start % RRAM_WORD_SIZE == 0);
        assert!(end < KEYVAULT_SIZE);
        let mut j = i + 1;
        while j < slots.len() {
            let other_start = slots[j].offset();
            let other_end = other_start + BKV1_RRAM_SPAN;
            assert!(end <= other_start || other_end <= start);
            j += 1;
        }
        i += 1;
    }
};

/// Current integrity state of a Key-Vault slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeyVaultStatus {
    /// Valid `"BKV1"` record with verified SHA-256 checksum.
    Ready,
    /// Blank slot (all `0x00` or all `0xFF`).
    Empty,
    /// Corrupted or unrecognized record bytes.
    Corrupt,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeyVaultError {
    AlreadyExists,
    NoKey,
    InvalidArg,
    Hardware(RramError),
    Crypto(CryptoError),
}

fn xy_to_sec1(xy: &[u8; 64]) -> [u8; 65] {
    let mut sec1 = [0u8; 65];
    sec1[0] = 0x04;
    sec1[1..65].copy_from_slice(xy);
    sec1
}

/// M-mode Key-Vault controller backed by the dedicated 4 KiB RRAM page `0x603D_9000..0x603D_A000`.
///
/// Signs using constant-time [`SwP256Signer`] (never SCE PKE per `BLEP-006`), authenticates
/// records with constant-time SHA-256 verification, and scrubs all secret stack temporaries.
///
/// ```compile_fail
/// use bao1x_rram_vault::{HardwareRram, KeyVaultMMode};
/// // Forbidden (MED-1): hardware Key-Vault never exposes raw mutable region access.
/// let mut kv = KeyVaultMMode::new(unsafe { HardwareRram::new() });
/// let _ = kv.region_mut();
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::{HardwareRram, KeyVaultMMode};
/// // Forbidden (RA22-S2-02): hardware Key-Vault never exposes raw `region()` access.
/// let kv = KeyVaultMMode::new(unsafe { HardwareRram::new() });
/// let _ = kv.region();
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::{HardwareRram, KeyVaultMMode, KeyVaultSlot};
/// // Forbidden (RA22-S2-02): hardware Key-Vault never exposes `read_slot_bytes()`.
/// let kv = KeyVaultMMode::new(unsafe { HardwareRram::new() });
/// let mut buf = [0u8; 32];
/// let _ = kv.read_slot_bytes(KeyVaultSlot::TlsLeaf, &mut buf);
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::{BKV1_RECORD_LEN, HardwareRram, KeyVaultMMode, KeyVaultSlot};
/// // Forbidden (NEON27-KV-01): hardware Key-Vault never exposes raw `"BKV1"` record bytes via `read_slot_raw()`.
/// let kv = KeyVaultMMode::new(unsafe { HardwareRram::new() });
/// let mut buf = [0u8; BKV1_RECORD_LEN];
/// let _ = kv.read_slot_raw(KeyVaultSlot::TlsLeaf, &mut buf);
/// ```
pub struct KeyVaultMMode<B: RramBackend> {
    region: RramRegion<KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, B>,
}

impl<B: RramBackend> KeyVaultMMode<B> {
    pub const fn new(backend: B) -> Self {
        Self {
            region: RramRegion::new_keyvault(backend),
        }
    }

    /// Shared read-only view of the underlying Key-Vault [`RramRegion`] for simulator/mock tests.
    ///
    /// Compile-time forbidden for [`crate::HardwareRram`] (`RA22-S2-02`) so hardware Key-Vault
    /// handles never expose raw RRAM byte reads via safe API.
    pub fn region(&self) -> &RramRegion<KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, B> {
        const {
            assert!(
                B::ALLOW_RAW_BACKEND_REF,
                "RA22-S2-02: KeyVaultMMode<HardwareRram> cannot expose raw region() access"
            );
        }
        &self.region
    }

    /// Load and classify `slot` in a single RRAM read for M-mode BIO/SW signer initialization
    /// (`RA22-S2-02` / `NEON27-KV-02`): reads the 136-byte `"BKV1"` record into a `Zeroizing`
    /// buffer, checks magic/curve/constant-time SHA-256, P-256 scalar validity, AND derived
    /// public-key equality against stored `OFF_PUB`, returning ONLY the verified
    /// `Zeroizing<[u8; 32]>` scalar when `Ready` (never exposing raw record bytes).
    pub fn load_for_bio_signer(
        &self,
        slot: KeyVaultSlot,
    ) -> Result<(KeyVaultStatus, Option<Zeroizing<[u8; 32]>>), KeyVaultError> {
        let mut raw = Zeroizing::new([0u8; BKV1_RECORD_LEN]);
        self.read_raw_record(slot, &mut raw)?;
        if Self::verify_record(&raw) {
            let mut sk = Zeroizing::new([0u8; 32]);
            sk.copy_from_slice(&raw[OFF_PRIV..OFF_PRIV + 32]);
            let mut stored_xy = [0u8; 64];
            stored_xy.copy_from_slice(&raw[OFF_PUB..OFF_PUB + 64]);
            drop(raw);
            let Ok(signing_key) = SigningKey::from_bytes((&*sk).into()) else {
                return Ok((KeyVaultStatus::Corrupt, None));
            };
            let Ok(pub_sec1) = derive_pub_sec1(&signing_key) else {
                return Ok((KeyVaultStatus::Corrupt, None));
            };
            drop(signing_key);
            if pub_sec1[1..65] != stored_xy[..] {
                return Ok((KeyVaultStatus::Corrupt, None));
            }
            Ok((KeyVaultStatus::Ready, Some(sk)))
        } else if raw.iter().all(|&b| b == 0x00) || raw.iter().all(|&b| b == 0xFF) {
            Ok((KeyVaultStatus::Empty, None))
        } else {
            Ok((KeyVaultStatus::Corrupt, None))
        }
    }

    fn read_raw_record(
        &self,
        slot: KeyVaultSlot,
        out: &mut [u8; BKV1_RECORD_LEN],
    ) -> Result<(), KeyVaultError> {
        self.region
            .read_bytes(slot.offset(), out)
            .map_err(KeyVaultError::Hardware)
    }

    fn verify_record(raw: &[u8; BKV1_RECORD_LEN]) -> bool {
        if raw[0..4] != BKV1_MAGIC {
            return false;
        }
        let curve = u32::from_le_bytes([
            raw[OFF_CURVE],
            raw[OFF_CURVE + 1],
            raw[OFF_CURVE + 2],
            raw[OFF_CURVE + 3],
        ]);
        if curve != BKV1_CURVE_P256 {
            return false;
        }
        // MED-04: Use zeroizing `bao_traits::sha256::sha256` since `raw[8..40]` holds private key `d`.
        let expected = Zeroizing::new(sha256(&raw[0..BKV1_BODY_LEN]));
        bool::from(expected[..].ct_eq(&raw[OFF_SUM..OFF_SUM + 32]))
    }

    fn read_verified_record(
        &self,
        slot: KeyVaultSlot,
        out: &mut [u8; BKV1_RECORD_LEN],
    ) -> Result<(), KeyVaultError> {
        self.read_raw_record(slot, out)?;
        if !Self::verify_record(out) {
            return Err(KeyVaultError::NoKey);
        }
        Ok(())
    }

    /// Inspect `slot` status (`Ready` / `Empty` / `Corrupt`).
    pub fn status(&self, slot: KeyVaultSlot) -> Result<KeyVaultStatus, KeyVaultError> {
        let mut raw = Zeroizing::new([0u8; BKV1_RECORD_LEN]);
        self.read_raw_record(slot, &mut raw)?;
        let res = if Self::verify_record(&raw) {
            KeyVaultStatus::Ready
        } else if raw.iter().all(|&b| b == 0x00) || raw.iter().all(|&b| b == 0xFF) {
            KeyVaultStatus::Empty
        } else {
            KeyVaultStatus::Corrupt
        };
        Ok(res)
    }

    /// Best-effort zeroize all 5 RRAM words of `slot` in [`BKV1_WIPE_ORDER`] (invalidating
    /// word 0 `"BKV1"` magic FIRST), continuing across all words even on intermediate write
    /// errors (`Helium #105 LOW-4`) and returning the first error encountered.
    fn wipe_slot_all_words(&mut self, slot: KeyVaultSlot) -> Result<(), KeyVaultError> {
        let zero = [0u8; RRAM_WORD_SIZE];
        let base = slot.offset();
        let mut first_err: Option<KeyVaultError> = None;
        for &w in &BKV1_WIPE_ORDER {
            if let Err(err) = self.region.write_word32(base + w * RRAM_WORD_SIZE, &zero)
                && first_err.is_none()
            {
                first_err = Some(KeyVaultError::Hardware(err));
            }
        }
        match first_err {
            Some(err) => Err(err),
            None => Ok(()),
        }
    }

    /// Seal a newly generated 32-byte P-256 secret scalar into an empty Key-Vault slot.
    ///
    /// Refuses to overwrite an existing or non-empty slot (caller must explicitly call
    /// [`Self::destroy`] with [`KEYVAULT_DESTROY_MAGIC`] first, matching `bao_keyvault.c`).
    ///
    /// Commits words `1..5` first and word `0` (`"BKV1"` magic) strictly LAST (`RA22-S2-05`),
    /// wiping any already-written words on mid-write error so partial records never leave
    /// secret bytes behind in RRAM.
    pub fn provision(
        &mut self,
        slot: KeyVaultSlot,
        secret_be: &[u8; 32],
    ) -> Result<[u8; 65], KeyVaultError> {
        if self.status(slot)? != KeyVaultStatus::Empty {
            return Err(KeyVaultError::AlreadyExists);
        }
        let signing_key = SigningKey::from_bytes(secret_be.into())
            .map_err(|_| KeyVaultError::Crypto(CryptoError::InvalidInput))?;
        let pub_sec1 = derive_pub_sec1(&signing_key).map_err(KeyVaultError::Crypto)?;
        drop(signing_key);

        // RA22-S2-05: Pack into zero-padded 160-byte (`5 x 32 B`) RRAM span.
        let mut rec = Zeroizing::new([0u8; BKV1_RRAM_SPAN]);
        rec[0..4].copy_from_slice(&BKV1_MAGIC);
        rec[OFF_CURVE..OFF_CURVE + 4].copy_from_slice(&BKV1_CURVE_P256.to_le_bytes());
        rec[OFF_PRIV..OFF_PRIV + 32].copy_from_slice(secret_be);
        rec[OFF_PUB..OFF_PUB + 64].copy_from_slice(&pub_sec1[1..65]);
        // MED-04: Use zeroizing `bao_traits::sha256::sha256` since `rec[8..40]` holds private key `d`.
        let sum = Zeroizing::new(sha256(&rec[0..BKV1_BODY_LEN]));
        rec[OFF_SUM..OFF_SUM + 32].copy_from_slice(&sum[..]);

        // Commit words 1..5 first and word 0 ("BKV1" magic) strictly last!
        // `NEON27-KV-03` / `Audit #89`: On ANY write or post-status error, wipe all 5 words
        // via `BKV1_WIPE_ORDER` so word 0 ("BKV1" magic) is invalidated FIRST.
        const WRITE_ORDER: [usize; BKV1_RRAM_SPAN / RRAM_WORD_SIZE] = [1, 2, 3, 4, 0];
        let base = slot.offset();
        for &w in &WRITE_ORDER {
            let word: &[u8; RRAM_WORD_SIZE] = rec[w * RRAM_WORD_SIZE..(w + 1) * RRAM_WORD_SIZE]
                .try_into()
                .expect("BKV1_RRAM_SPAN is an exact multiple of RRAM_WORD_SIZE");
            if let Err(err) = self.region.write_word32(base + w * RRAM_WORD_SIZE, word) {
                drop(rec);
                let _ = self.wipe_slot_all_words(slot);
                return Err(KeyVaultError::Hardware(err));
            }
        }
        drop(rec);

        match self.status(slot) {
            Ok(KeyVaultStatus::Ready) => Ok(pub_sec1),
            Ok(_) => {
                let _ = self.wipe_slot_all_words(slot);
                Err(KeyVaultError::Hardware(RramError::VerifyFailed))
            }
            Err(err) => {
                let _ = self.wipe_slot_all_words(slot);
                Err(err)
            }
        }
    }

    /// Read the 64-byte big-endian public key (`X || Y`) matching `bao_keyvault_public_key()`.
    pub fn public_key_xy(&self, slot: KeyVaultSlot) -> Result<[u8; 64], KeyVaultError> {
        let mut raw = Zeroizing::new([0u8; BKV1_RECORD_LEN]);
        self.read_verified_record(slot, &mut raw)?;
        let mut xy = [0u8; 64];
        xy.copy_from_slice(&raw[OFF_PUB..OFF_PUB + 64]);
        Ok(xy)
    }

    /// Read the 65-byte uncompressed SEC1 public key (`0x04 || X || Y`).
    pub fn public_key_sec1(&self, slot: KeyVaultSlot) -> Result<[u8; 65], KeyVaultError> {
        Ok(xy_to_sec1(&self.public_key_xy(slot)?))
    }

    /// Sign a 32-byte prehash digest inside M-mode without exposing the private scalar, with
    /// optional RFC 6979 §3.6 hedging entropy and mandatory post-signature fault verification
    /// (`RA22-S2-01`).
    pub fn sign_hash(
        &self,
        slot: KeyVaultSlot,
        digest: &[u8; 32],
        extra_entropy: Option<&[u8; 32]>,
    ) -> Result<[u8; 64], KeyVaultError> {
        let mut raw = Zeroizing::new([0u8; BKV1_RECORD_LEN]);
        self.read_verified_record(slot, &mut raw)?;
        let mut priv_be = Zeroizing::new([0u8; 32]);
        priv_be.copy_from_slice(&raw[OFF_PRIV..OFF_PRIV + 32]);
        let mut stored_xy = [0u8; 64];
        stored_xy.copy_from_slice(&raw[OFF_PUB..OFF_PUB + 64]);
        drop(raw);

        let signer = SwP256Signer::<1>::from_secret_bytes(&priv_be)
            .map_err(KeyVaultError::Crypto)?;
        drop(priv_be);
        if signer.public_key_sec1() != xy_to_sec1(&stored_xy) {
            return Err(KeyVaultError::Crypto(CryptoError::HardwareFault));
        }
        // `sign_prehash_hedged_sync` performs RFC 6979 §3.6 hedging AND verifies `is_low_s` +
        // `verify_prehash(digest, &sig)` before returning (`RA22-S2-01`).
        signer
            .sign_prehash_hedged_sync(digest, extra_entropy)
            .map_err(KeyVaultError::Crypto)
    }

    /// Hardened domain-separated TLS 1.3 `CertificateVerify` signing (`TRANSPORT_AND_SECURITY.md`
    /// §4.1): enforces RFC 8446 §4.4.3 context prefix inside the M-mode TCB, ALWAYS uses
    /// [`KeyVaultSlot::TlsLeaf`], supports RFC 6979 §3.6 hedging entropy, and verifies the
    /// resulting signature before emitting it (`RA22-S2-01`).
    pub fn sign_tls13_cert_verify(
        &self,
        transcript_sha256: &[u8; 32],
        extra_entropy: Option<&[u8; 32]>,
    ) -> Result<[u8; 64], KeyVaultError> {
        let digest = tls13_server_cert_verify_digest(transcript_sha256);
        self.sign_hash(KeyVaultSlot::TlsLeaf, &digest, extra_entropy)
    }

    /// Zeroize the 160-byte (5 × 32 B RRAM word) slot backing `slot`, matching `keyvault_destroy`.
    ///
    /// `Helium #105 LOW-4`: Continues best-effort wiping all 5 words in `WIPE_ORDER` (invalidating
    /// word 0 `"BKV1"` magic FIRST) even on an intermediate word write error, returning the first
    /// error encountered so a single worn-out word never leaves subsequent secret words unzeroized.
    pub fn destroy(&mut self, slot: KeyVaultSlot, magic: u32) -> Result<(), KeyVaultError> {
        if magic != KEYVAULT_DESTROY_MAGIC {
            return Err(KeyVaultError::InvalidArg);
        }
        self.wipe_slot_all_words(slot)?;
        if self.status(slot)? != KeyVaultStatus::Empty {
            return Err(KeyVaultError::Hardware(RramError::VerifyFailed));
        }
        Ok(())
    }
}

impl KeyVaultMMode<SimRram> {
    /// Mutable simulator region access for torn-write / corruption tests (`MED-1`).
    /// Intentionally restricted to [`SimRram`] so [`HardwareRram`] Key-Vault handles never
    /// expose unchecked raw RRAM writes.
    pub fn region_mut(&mut self) -> &mut RramRegion<KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, SimRram> {
        &mut self.region
    }

    /// Read up to [`BKV1_RRAM_SPAN`] (160) bytes starting at `slot`'s base offset in simulator tests
    /// (`RA22-S2-02`: restricted to [`SimRram`] so [`crate::HardwareRram`] never exposes raw bytes).
    pub fn read_slot_bytes(&self, slot: KeyVaultSlot, out: &mut [u8]) -> Result<(), RramError> {
        if out.len() > BKV1_RRAM_SPAN {
            return Err(RramError::OutOfPartitionBounds);
        }
        self.region.read_bytes(slot.offset(), out)
    }

    /// Read a full 136-byte `"BKV1"` record for `slot` in simulator tests (`NEON27-KV-01`:
    /// restricted strictly to [`SimRram`] so [`crate::HardwareRram`] never exposes raw private
    /// scalar bytes).
    pub fn read_slot_raw(
        &self,
        slot: KeyVaultSlot,
        out: &mut [u8; BKV1_RECORD_LEN],
    ) -> Result<(), RramError> {
        self.region.read_bytes(slot.offset(), out)
    }
}

#[cfg(test)]
mod neon27_tests {
    use super::*;
    use core::cell::Cell;

    #[test]
    fn neon27_kv02_load_for_bio_signer_rejects_mismatched_stored_pubkey() {
        let sim = SimRram::new_window(KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, 0xFF);
        let mut kv = KeyVaultMMode::new(sim);
        let mut sk = [0u8; 32];
        sk[31] = 7;
        kv.provision(KeyVaultSlot::TlsLeaf, &sk).unwrap();

        let (st, loaded) = kv.load_for_bio_signer(KeyVaultSlot::TlsLeaf).unwrap();
        assert_eq!(st, KeyVaultStatus::Ready);
        assert_eq!(*loaded.unwrap(), sk);

        // Corrupt stored public key X coordinate AND recompute valid SHA-256 over bytes 0..104:
        // SHA-256 passes, scalar `d` is valid, but derived VerifyingKey != stored OFF_PUB!
        let mut rec = [0u8; BKV1_RRAM_SPAN];
        kv.read_slot_bytes(KeyVaultSlot::TlsLeaf, &mut rec).unwrap();
        rec[OFF_PUB] ^= 0x01;
        let new_sum = sha256(&rec[0..BKV1_BODY_LEN]);
        rec[OFF_SUM..OFF_SUM + 32].copy_from_slice(&new_sum);
        for w in 0..(BKV1_RRAM_SPAN / RRAM_WORD_SIZE) {
            let word: &[u8; RRAM_WORD_SIZE] = rec[w * RRAM_WORD_SIZE..(w + 1) * RRAM_WORD_SIZE]
                .try_into()
                .unwrap();
            kv.region_mut()
                .write_word32(KeyVaultSlot::TlsLeaf.offset() + w * RRAM_WORD_SIZE, word)
                .unwrap();
        }
        assert_eq!(
            kv.load_for_bio_signer(KeyVaultSlot::TlsLeaf).unwrap(),
            (KeyVaultStatus::Corrupt, None)
        );
    }

    #[test]
    fn neon27_kv03_provision_wipes_all_5_words_on_post_status_read_error() {
        struct FailPostStatusRram {
            inner: SimRram,
            reads: Cell<usize>,
        }
        impl RramBackend for FailPostStatusRram {
            fn read_raw(&self, addr: u32, dst: &mut [u8]) -> Result<(), RramError> {
                let n = self.reads.get() + 1;
                self.reads.set(n);
                // Read #1 is initial `status(slot)` (Empty); Read #2 is post-write `status(slot)`!
                if n == 2 {
                    return Err(RramError::VerifyFailed);
                }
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

        let backend = FailPostStatusRram {
            inner: SimRram::new_window(KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, 0xFF),
            reads: Cell::new(0),
        };
        let mut kv = KeyVaultMMode::new(backend);
        let mut sk = [0u8; 32];
        sk[31] = 9;
        assert_eq!(
            kv.provision(KeyVaultSlot::TlsLeaf, &sk),
            Err(KeyVaultError::Hardware(RramError::VerifyFailed))
        );
        // All 160 bytes (5 words) MUST be zeroized after post-status error!
        let mut wiped = [0xAAu8; BKV1_RRAM_SPAN];
        kv.region()
            .backend()
            .inner
            .read_raw(KEYVAULT_BASE_ADDR, &mut wiped)
            .unwrap();
        assert_eq!(wiped, [0u8; BKV1_RRAM_SPAN]);
    }

    #[test]
    fn audit89_low_provision_error_wipes_word0_magic_first() {
        struct RecordingFailRram {
            inner: SimRram,
            reads: Cell<usize>,
            zero_write_words: [usize; 8],
            zero_write_count: usize,
        }
        impl RramBackend for RecordingFailRram {
            fn read_raw(&self, addr: u32, dst: &mut [u8]) -> Result<(), RramError> {
                let n = self.reads.get() + 1;
                self.reads.set(n);
                if n == 2 {
                    return Err(RramError::VerifyFailed);
                }
                self.inner.read_raw(addr, dst)
            }
            fn write_word32_raw(
                &mut self,
                addr: u32,
                word: &[u8; RRAM_WORD_SIZE],
            ) -> Result<(), RramError> {
                if word == &[0u8; RRAM_WORD_SIZE] && self.zero_write_count < self.zero_write_words.len() {
                    let word_idx = ((addr - KEYVAULT_BASE_ADDR) as usize) / RRAM_WORD_SIZE;
                    self.zero_write_words[self.zero_write_count] = word_idx;
                    self.zero_write_count += 1;
                }
                self.inner.write_word32_raw(addr, word)
            }
        }

        let backend = RecordingFailRram {
            inner: SimRram::new_window(KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, 0xFF),
            reads: Cell::new(0),
            zero_write_words: [usize::MAX; 8],
            zero_write_count: 0,
        };
        let mut kv = KeyVaultMMode::new(backend);
        let mut sk = [0u8; 32];
        sk[31] = 11;
        assert_eq!(
            kv.provision(KeyVaultSlot::TlsLeaf, &sk),
            Err(KeyVaultError::Hardware(RramError::VerifyFailed))
        );
        let b = kv.region().backend();
        assert_eq!(b.zero_write_count, 5);
        assert_eq!(
            &b.zero_write_words[..5],
            &[0, 1, 2, 3, 4],
            "WIPE_ORDER must invalidate word 0 (BKV1 magic) FIRST on error"
        );
    }

    #[test]
    fn helium105_low4_destroy_continues_best_effort_wipe_all_5_words_and_returns_first_error() {
        struct FailWord0And2Rram {
            inner: SimRram,
            wipe_attempts: [usize; 8],
            wipe_attempt_count: usize,
        }
        impl RramBackend for FailWord0And2Rram {
            fn read_raw(&self, addr: u32, dst: &mut [u8]) -> Result<(), RramError> {
                self.inner.read_raw(addr, dst)
            }
            fn write_word32_raw(
                &mut self,
                addr: u32,
                word: &[u8; RRAM_WORD_SIZE],
            ) -> Result<(), RramError> {
                if word == &[0u8; RRAM_WORD_SIZE] {
                    let word_idx = ((addr - KEYVAULT_BASE_ADDR) as usize) / RRAM_WORD_SIZE;
                    if self.wipe_attempt_count < self.wipe_attempts.len() {
                        self.wipe_attempts[self.wipe_attempt_count] = word_idx;
                        self.wipe_attempt_count += 1;
                    }
                    if word_idx == 0 {
                        return Err(RramError::VerifyFailed);
                    }
                    if word_idx == 2 {
                        return Err(RramError::Unaligned);
                    }
                }
                self.inner.write_word32_raw(addr, word)
            }
        }

        let backend = FailWord0And2Rram {
            inner: SimRram::new_window(KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, 0xFF),
            wipe_attempts: [usize::MAX; 8],
            wipe_attempt_count: 0,
        };
        let mut kv = KeyVaultMMode::new(backend);
        let mut sk = [0x33u8; 32];
        sk[31] = 17;
        kv.provision(KeyVaultSlot::TlsLeaf, &sk).unwrap();

        // Word 0 fails with VerifyFailed, Word 2 fails with RramError::Unaligned ->
        // destroy() must attempt ALL 5 words [0, 1, 2, 3, 4], wipe words 1/3/4 (including
        // the private key tail in word 1!), and return the FIRST error (VerifyFailed).
        assert_eq!(
            kv.destroy(KeyVaultSlot::TlsLeaf, KEYVAULT_DESTROY_MAGIC),
            Err(KeyVaultError::Hardware(RramError::VerifyFailed))
        );
        let b = kv.region().backend();
        assert_eq!(b.wipe_attempt_count, 5);
        assert_eq!(&b.wipe_attempts[..5], &[0, 1, 2, 3, 4]);

        let mut after = [0xAAu8; BKV1_RRAM_SPAN];
        b.inner.read_raw(KEYVAULT_BASE_ADDR, &mut after).unwrap();
        assert_eq!(&after[32..64], &[0u8; 32], "word 1 (private key tail) must be zeroized");
        assert_eq!(&after[96..128], &[0u8; 32], "word 3 must be zeroized");
        assert_eq!(&after[128..160], &[0u8; 32], "word 4 must be zeroized");
    }

    #[test]
    fn ssh2_slot_layout_alignment_and_non_overlap() {
        assert_eq!(KEYVAULT_BASE_ADDR, 0x603D_9000);
        assert_eq!(KEYVAULT_SIZE, 0x1000);
        assert_eq!(RRAM_WORD_SIZE, 32);
        assert_eq!(BKV1_RRAM_SPAN, 0x0A0);

        let expected = [
            (KeyVaultSlot::TlsLeaf, 0x000usize, 0x0A0usize),
            (KeyVaultSlot::AcmeAccount, 0x100usize, 0x1A0usize),
            (KeyVaultSlot::SshHost, 0x200usize, 0x2A0usize),
        ];
        assert_eq!(KeyVaultSlot::ALL.len(), expected.len());

        for (idx, &(slot, exp_start, exp_end)) in expected.iter().enumerate() {
            assert_eq!(KeyVaultSlot::ALL[idx], slot);
            let start = slot.offset();
            let end = start + BKV1_RRAM_SPAN;
            assert_eq!(start, exp_start);
            assert_eq!(end, exp_end);
            assert_eq!(start % RRAM_WORD_SIZE, 0, "slot {slot:?} must be 32 B aligned");
            assert_eq!(end % RRAM_WORD_SIZE, 0, "slot {slot:?} end must be 32 B aligned");
            assert!(
                end < KEYVAULT_SIZE,
                "slot {slot:?} span {start:#x}..{end:#x} must lie strictly inside KEYVAULT_SIZE"
            );
            // Physical address strictly inside 0x603D_9000..0x603D_A000.
            let phys_start = KEYVAULT_BASE_ADDR + start as u32;
            let phys_end = KEYVAULT_BASE_ADDR + end as u32;
            assert!(phys_start >= 0x603D_9000 && phys_end < 0x603D_A000);
        }

        // Pairwise non-overlap across every pair of slots.
        for i in 0..KeyVaultSlot::ALL.len() {
            let a_start = KeyVaultSlot::ALL[i].offset();
            let a_end = a_start + BKV1_RRAM_SPAN;
            for j in (i + 1)..KeyVaultSlot::ALL.len() {
                let b_start = KeyVaultSlot::ALL[j].offset();
                let b_end = b_start + BKV1_RRAM_SPAN;
                assert!(
                    a_end <= b_start || b_end <= a_start,
                    "slots {:?} ({a_start:#x}..{a_end:#x}) and {:?} ({b_start:#x}..{b_end:#x}) overlap",
                    KeyVaultSlot::ALL[i],
                    KeyVaultSlot::ALL[j],
                );
            }
        }
    }

    #[test]
    fn ssh2_three_slots_independent_provision_load_destroy_zero_interference() {
        let sim = SimRram::new_window(KEYVAULT_BASE_ADDR, KEYVAULT_SIZE, 0xFF);
        let mut kv = KeyVaultMMode::new(sim);

        // Initially all 3 slots are Empty.
        for slot in KeyVaultSlot::ALL {
            assert_eq!(kv.status(slot).unwrap(), KeyVaultStatus::Empty);
            assert_eq!(kv.load_for_bio_signer(slot).unwrap(), (KeyVaultStatus::Empty, None));
        }

        let mut sk_tls = [0x11u8; 32];
        sk_tls[31] = 0x01;
        let mut sk_acme = [0x22u8; 32];
        sk_acme[31] = 0x02;
        let mut sk_ssh = [0x33u8; 32];
        sk_ssh[31] = 0x03;

        // 1. Provision SshHost first -> TlsLeaf & AcmeAccount remain Empty (untouched 0xFF).
        let pub_ssh = kv.provision(KeyVaultSlot::SshHost, &sk_ssh).unwrap();
        assert_eq!(kv.status(KeyVaultSlot::SshHost).unwrap(), KeyVaultStatus::Ready);
        assert_eq!(kv.status(KeyVaultSlot::TlsLeaf).unwrap(), KeyVaultStatus::Empty);
        assert_eq!(kv.status(KeyVaultSlot::AcmeAccount).unwrap(), KeyVaultStatus::Empty);

        // 2. Provision TlsLeaf and AcmeAccount -> all 3 slots Ready with distinct public keys.
        let pub_tls = kv.provision(KeyVaultSlot::TlsLeaf, &sk_tls).unwrap();
        let pub_acme = kv.provision(KeyVaultSlot::AcmeAccount, &sk_acme).unwrap();
        assert_ne!(pub_tls, pub_acme);
        assert_ne!(pub_tls, pub_ssh);
        assert_ne!(pub_acme, pub_ssh);

        // Snapshot raw 160-byte RRAM spans for every slot.
        let mut raw_tls = [0u8; BKV1_RRAM_SPAN];
        let mut raw_acme = [0u8; BKV1_RRAM_SPAN];
        let mut raw_ssh = [0u8; BKV1_RRAM_SPAN];
        kv.read_slot_bytes(KeyVaultSlot::TlsLeaf, &mut raw_tls).unwrap();
        kv.read_slot_bytes(KeyVaultSlot::AcmeAccount, &mut raw_acme).unwrap();
        kv.read_slot_bytes(KeyVaultSlot::SshHost, &mut raw_ssh).unwrap();

        // Verify exact "BKV1" record header & checksum at SshHost (+0x200 = 0x603D_9200).
        assert_eq!(&raw_ssh[0..4], &BKV1_MAGIC);
        assert_eq!(
            u32::from_le_bytes(raw_ssh[OFF_CURVE..OFF_CURVE + 4].try_into().unwrap()),
            BKV1_CURVE_P256
        );
        assert_eq!(&raw_ssh[OFF_PRIV..OFF_PRIV + 32], &sk_ssh);
        assert_eq!(&raw_ssh[OFF_PUB..OFF_PUB + 64], &pub_ssh[1..65]);
        assert_eq!(&raw_ssh[OFF_SUM..OFF_SUM + 32], &sha256(&raw_ssh[0..BKV1_BODY_LEN]));

        // Verify independent load (`load_for_bio_signer`, `public_key_sec1`, `sign_hash`) for all 3 slots.
        let digest = sha256(b"ssh2-cross-slot-independence");
        for &(slot, ref exp_sk, ref exp_pub) in &[
            (KeyVaultSlot::TlsLeaf, sk_tls, pub_tls),
            (KeyVaultSlot::AcmeAccount, sk_acme, pub_acme),
            (KeyVaultSlot::SshHost, sk_ssh, pub_ssh),
        ] {
            let (st, loaded) = kv.load_for_bio_signer(slot).unwrap();
            assert_eq!(st, KeyVaultStatus::Ready);
            assert_eq!(*loaded.unwrap(), *exp_sk);
            assert_eq!(kv.public_key_sec1(slot).unwrap(), *exp_pub);
            let sig = kv.sign_hash(slot, &digest, None).unwrap();
            assert!(SwP256Signer::<1>::verify_with_sec1(exp_pub, &digest, &sig));
        }

        // Guard gaps between slots (0x0A0..0x100, 0x1A0..0x200, 0x2A0..0x300) remain untouched 0xFF!
        for &(gap_off, gap_len) in &[(0x0A0usize, 0x60usize), (0x1A0, 0x60), (0x2A0, 0x60)] {
            let mut gap = [0u8; 0x60];
            kv.region().read_bytes(gap_off, &mut gap[..gap_len]).unwrap();
            assert!(
                gap[..gap_len].iter().all(|&b| b == 0xFF),
                "inter-slot guard gap at {gap_off:#x} was modified"
            );
        }

        // 3. Destroy AcmeAccount (middle slot) -> TlsLeaf & SshHost bytes & operations 100% untouched!
        kv.destroy(KeyVaultSlot::AcmeAccount, KEYVAULT_DESTROY_MAGIC).unwrap();
        assert_eq!(kv.status(KeyVaultSlot::AcmeAccount).unwrap(), KeyVaultStatus::Empty);
        assert_eq!(kv.load_for_bio_signer(KeyVaultSlot::AcmeAccount).unwrap(), (KeyVaultStatus::Empty, None));

        let mut check_tls = [0u8; BKV1_RRAM_SPAN];
        let mut check_ssh = [0u8; BKV1_RRAM_SPAN];
        kv.read_slot_bytes(KeyVaultSlot::TlsLeaf, &mut check_tls).unwrap();
        kv.read_slot_bytes(KeyVaultSlot::SshHost, &mut check_ssh).unwrap();
        assert_eq!(check_tls, raw_tls, "destroying AcmeAccount modified TlsLeaf");
        assert_eq!(check_ssh, raw_ssh, "destroying AcmeAccount modified SshHost");
        assert_eq!(*kv.load_for_bio_signer(KeyVaultSlot::TlsLeaf).unwrap().1.unwrap(), sk_tls);
        assert_eq!(*kv.load_for_bio_signer(KeyVaultSlot::SshHost).unwrap().1.unwrap(), sk_ssh);

        // 4. Re-provision AcmeAccount with a fresh scalar -> TlsLeaf & SshHost still byte-identical!
        let mut sk_acme2 = [0x44u8; 32];
        sk_acme2[31] = 0x04;
        let pub_acme2 = kv.provision(KeyVaultSlot::AcmeAccount, &sk_acme2).unwrap();
        assert_ne!(pub_acme2, pub_acme);
        let mut raw_acme2 = [0u8; BKV1_RRAM_SPAN];
        kv.read_slot_bytes(KeyVaultSlot::AcmeAccount, &mut raw_acme2).unwrap();
        kv.read_slot_bytes(KeyVaultSlot::TlsLeaf, &mut check_tls).unwrap();
        kv.read_slot_bytes(KeyVaultSlot::SshHost, &mut check_ssh).unwrap();
        assert_eq!(check_tls, raw_tls);
        assert_eq!(check_ssh, raw_ssh);

        // 5. Destroy SshHost -> TlsLeaf & AcmeAccount byte-identical; SshHost fully zeroized!
        kv.destroy(KeyVaultSlot::SshHost, KEYVAULT_DESTROY_MAGIC).unwrap();
        assert_eq!(kv.status(KeyVaultSlot::SshHost).unwrap(), KeyVaultStatus::Empty);
        assert_eq!(kv.load_for_bio_signer(KeyVaultSlot::SshHost).unwrap(), (KeyVaultStatus::Empty, None));
        assert_eq!(kv.sign_hash(KeyVaultSlot::SshHost, &digest, None), Err(KeyVaultError::NoKey));
        kv.read_slot_bytes(KeyVaultSlot::SshHost, &mut check_ssh).unwrap();
        assert_eq!(check_ssh, [0u8; BKV1_RRAM_SPAN], "SshHost destroy must zeroize all 160 B");

        let mut check_acme2 = [0u8; BKV1_RRAM_SPAN];
        kv.read_slot_bytes(KeyVaultSlot::TlsLeaf, &mut check_tls).unwrap();
        kv.read_slot_bytes(KeyVaultSlot::AcmeAccount, &mut check_acme2).unwrap();
        assert_eq!(check_tls, raw_tls, "destroying SshHost modified TlsLeaf");
        assert_eq!(check_acme2, raw_acme2, "destroying SshHost modified AcmeAccount");

        // 6. Destroy TlsLeaf -> AcmeAccount stays byte-identical & functional!
        kv.destroy(KeyVaultSlot::TlsLeaf, KEYVAULT_DESTROY_MAGIC).unwrap();
        assert_eq!(kv.status(KeyVaultSlot::TlsLeaf).unwrap(), KeyVaultStatus::Empty);
        kv.read_slot_bytes(KeyVaultSlot::AcmeAccount, &mut check_acme2).unwrap();
        assert_eq!(check_acme2, raw_acme2, "destroying TlsLeaf modified AcmeAccount");
        assert_eq!(*kv.load_for_bio_signer(KeyVaultSlot::AcmeAccount).unwrap().1.unwrap(), sk_acme2);
    }
}
