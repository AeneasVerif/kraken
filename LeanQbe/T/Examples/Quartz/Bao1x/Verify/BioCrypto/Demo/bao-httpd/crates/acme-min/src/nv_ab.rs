use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use bao_traits::{NvError, NvStore, SlotId};

const HEADER_MAGIC: [u8; 4] = *b"BAO1";
const COMMIT_MAGIC: [u8; 4] = *b"OK!1";
pub const RECORD_HEADER_LEN: usize = 24;
pub const RECORD_TRAILER_LEN: usize = 8;
pub const RECORD_OVERHEAD: usize = RECORD_HEADER_LEN + RECORD_TRAILER_LEN;

/// Nibble-table CRC-32 (IEEE 802.3 / ISO 3309 polynomial `0xEDB88320`, 64-byte table).
pub fn crc32_ieee(data: &[u8]) -> u32 {
    crc32_update(0, data)
}

fn crc32_update(prev: u32, data: &[u8]) -> u32 {
    const TABLE: [u32; 16] = [
        0x0000_0000, 0x1db7_1064, 0x3b6e_20c8, 0x26d9_30ac,
        0x76dc_4190, 0x6b6b_51f4, 0x4db2_6158, 0x5005_713c,
        0xedb8_8320, 0xf00f_9344, 0xd6d6_a3e8, 0xcb61_b38c,
        0x9b64_c2b0, 0x86d3_d2d4, 0xa00a_e278, 0xbdbdf21c,
    ];
    let mut crc = !prev;
    for &b in data {
        crc = TABLE[((crc ^ (b as u32)) & 0x0f) as usize] ^ (crc >> 4);
        crc = TABLE[((crc ^ ((b as u32) >> 4)) & 0x0f) as usize] ^ (crc >> 4);
    }
    !crc
}

/// Low-level byte/sector-addressable non-volatile backend (RRAM, NOR flash, host file, or RAM).
pub trait FlashStorage {
    fn total_len(&self) -> usize;
    fn read(&self, offset: usize, out: &mut [u8]) -> Result<(), NvError>;
    fn write(&mut self, offset: usize, data: &[u8]) -> Result<(), NvError>;
    /// Prepare a region for writing (erase to `0xFF` on NOR flash; optional no-op on byte-writable RRAM).
    fn erase_range(&mut self, offset: usize, len: usize) -> Result<(), NvError> {
        let _ = (offset, len);
        Ok(())
    }
}

/// Address range for one dual-slot A/B partition (`2 * half_size` bytes total).
///
/// Note for NOR flash backends (`PRO-17-07`): both `offset` and `half_size` MUST be
/// multiples of the flash erase sector size so erasing the inactive half never erases
/// bytes belonging to the active half.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SlotPartition {
    pub offset: usize,
    pub half_size: usize,
}

impl SlotPartition {
    pub const fn total_size(&self) -> usize {
        self.half_size * 2
    }

    pub const fn checked_total_size(&self) -> Option<usize> {
        self.half_size.checked_mul(2)
    }

    pub const fn checked_end(&self) -> Option<usize> {
        match self.checked_total_size() {
            Some(total) => self.offset.checked_add(total),
            None => None,
        }
    }

    pub const fn half_offset(&self, half_b: bool) -> usize {
        if half_b {
            self.offset + self.half_size
        } else {
            self.offset
        }
    }
}

/// Partition table mapping `bao_traits::SlotId` variants to non-overlapping A/B flash regions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NvLayout {
    pub cert_bundle: SlotPartition,
    pub acme_account: SlotPartition,
    pub app_counters: SlotPartition,
}

impl NvLayout {
    /// Default 16 KiB RRAM layout:
    /// - `CertBundle`: 2 × 6144 B (12 KiB)
    /// - `AcmeAccount`: 2 × 1024 B (2 KiB)
    /// - `AppCounters`: 2 × 1024 B (2 KiB)
    pub const fn default_16k() -> Self {
        Self {
            cert_bundle: SlotPartition {
                offset: 0,
                half_size: 6144,
            },
            acme_account: SlotPartition {
                offset: 12_288,
                half_size: 1024,
            },
            app_counters: SlotPartition {
                offset: 14_336,
                half_size: 1024,
            },
        }
    }

    pub const fn partition(&self, slot: SlotId) -> SlotPartition {
        match slot {
            SlotId::CertBundle => self.cert_bundle,
            SlotId::AcmeAccount => self.acme_account,
            SlotId::AppCounters => self.app_counters,
        }
    }

    /// Checked total byte span covering all partitions using overflow-safe arithmetic (`LOW-3`).
    pub const fn checked_total_bytes(&self) -> Option<usize> {
        let Some(a) = self.cert_bundle.checked_end() else {
            return None;
        };
        let Some(b) = self.acme_account.checked_end() else {
            return None;
        };
        let Some(c) = self.app_counters.checked_end() else {
            return None;
        };
        let ab = if a > b { a } else { b };
        Some(if ab > c { ab } else { c })
    }

    pub const fn total_bytes(&self) -> usize {
        match self.checked_total_bytes() {
            Some(n) => n,
            None => usize::MAX,
        }
    }
}

fn slot_tag(slot: SlotId) -> u32 {
    match slot {
        SlotId::CertBundle => 1,
        SlotId::AcmeAccount => 2,
        SlotId::AppCounters => 3,
    }
}

/// RFC 1982 modular generation comparison (generation 0 is reserved/invalid, `PRO-17-02`).
#[inline]
fn gen_is_newer(cand: u64, base: u64) -> bool {
    cand != base && cand.wrapping_sub(base) < (1u64 << 63)
}

#[inline]
fn next_generation(cur: u64) -> u64 {
    let n = cur.wrapping_add(1);
    if n == 0 { 1 } else { n }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ActiveHalf {
    half_b: bool,
    generation: u64,
    payload_len: usize,
    hdr_crc_seed: u32,
    stored_crc: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum HalfStatus {
    Empty,
    Corrupt,
    Valid {
        generation: u64,
        payload_len: usize,
        hdr_crc_seed: u32,
        stored_crc: u32,
    },
}

impl HalfStatus {
    fn into_active(self, half_b: bool) -> Option<ActiveHalf> {
        match self {
            Self::Valid {
                generation,
                payload_len,
                hdr_crc_seed,
                stored_crc,
            } => Some(ActiveHalf {
                half_b,
                generation,
                payload_len,
                hdr_crc_seed,
                stored_crc,
            }),
            Self::Empty | Self::Corrupt => None,
        }
    }
}

/// Power-loss-safe dual-slot A/B `NvStore` implementation.
pub struct DualSlotNvStore<F: FlashStorage> {
    flash: F,
    layout: NvLayout,
}

impl<F: FlashStorage> DualSlotNvStore<F> {
    pub fn new(flash: F, layout: NvLayout) -> Result<Self, NvError> {
        let parts = [layout.cert_bundle, layout.acme_account, layout.app_counters];
        let mut ranges: [(usize, usize); 3] = [(0, 0); 3];
        let mut count = 0usize;
        for part in parts {
            let end = part.checked_end().ok_or(NvError::BufferTooSmall)?;
            if end > flash.total_len() {
                return Err(NvError::BufferTooSmall);
            }
            if part.half_size > 0 {
                ranges[count] = (part.offset, end);
                count += 1;
            }
        }
        // Verify pairwise non-overlap of all active partitions (`PRO-17-06`).
        for i in 0..count {
            for j in (i + 1)..count {
                let (s1, e1) = ranges[i];
                let (s2, e2) = ranges[j];
                if s1 < e2 && s2 < e1 {
                    return Err(NvError::Corrupt);
                }
            }
        }
        Ok(Self { flash, layout })
    }

    pub fn flash(&self) -> &F {
        &self.flash
    }

    pub fn flash_mut(&mut self) -> &mut F {
        &mut self.flash
    }

    /// Inspect a single half and verify header CRC, payload CRC, and trailing commit magic.
    fn inspect_half(&self, slot: SlotId, part: SlotPartition, half_b: bool) -> HalfStatus {
        if part.half_size < RECORD_OVERHEAD {
            return HalfStatus::Corrupt;
        }
        let base = part.half_offset(half_b);
        let mut hdr = [0u8; RECORD_HEADER_LEN];
        if self.flash.read(base, &mut hdr).is_err() {
            return HalfStatus::Corrupt;
        }

        if hdr.iter().all(|&b| b == 0xff) || hdr.iter().all(|&b| b == 0x00) {
            return HalfStatus::Empty;
        }

        if hdr[0..4] != HEADER_MAGIC {
            return HalfStatus::Corrupt;
        }
        let tag = u32::from_le_bytes([hdr[4], hdr[5], hdr[6], hdr[7]]);
        if tag != slot_tag(slot) {
            return HalfStatus::Corrupt;
        }
        let generation = u64::from_le_bytes([
            hdr[8], hdr[9], hdr[10], hdr[11], hdr[12], hdr[13], hdr[14], hdr[15],
        ]);
        if generation == 0 {
            return HalfStatus::Corrupt;
        }
        let payload_len = u32::from_le_bytes([hdr[16], hdr[17], hdr[18], hdr[19]]) as usize;
        let stored_hdr_crc = u32::from_le_bytes([hdr[20], hdr[21], hdr[22], hdr[23]]);
        if crc32_ieee(&hdr[0..20]) != stored_hdr_crc {
            return HalfStatus::Corrupt;
        }
        if payload_len > part.half_size - RECORD_OVERHEAD {
            return HalfStatus::Corrupt;
        }

        // Verify full payload CRC + trailing commit magic in 256-byte chunks (bounded stack RAM)
        let hdr_crc_seed = crc32_update(0, &hdr);
        let mut crc = hdr_crc_seed;
        let mut chunk = [0u8; 256];
        let mut rem = payload_len;
        let mut off = base + RECORD_HEADER_LEN;
        while rem > 0 {
            let n = rem.min(chunk.len());
            if self.flash.read(off, &mut chunk[..n]).is_err() {
                return HalfStatus::Corrupt;
            }
            crc = crc32_update(crc, &chunk[..n]);
            off += n;
            rem -= n;
        }

        let mut trailer = [0u8; RECORD_TRAILER_LEN];
        if self.flash.read(off, &mut trailer).is_err() {
            return HalfStatus::Corrupt;
        }
        let stored_crc = u32::from_le_bytes([trailer[0], trailer[1], trailer[2], trailer[3]]);
        if stored_crc != crc || trailer[4..8] != COMMIT_MAGIC {
            return HalfStatus::Corrupt;
        }

        HalfStatus::Valid {
            generation,
            payload_len,
            hdr_crc_seed,
            stored_crc,
        }
    }

    /// Select the newer valid half of `slot`, or `Err(NvError::Corrupt)` if both halves are corrupt.
    fn select_active(&self, slot: SlotId, part: SlotPartition) -> Result<Option<ActiveHalf>, NvError> {
        let a = self.inspect_half(slot, part, false);
        let b = self.inspect_half(slot, part, true);
        match (a.into_active(false), b.into_active(true)) {
            (Some(ha), Some(hb)) => Ok(Some(if gen_is_newer(hb.generation, ha.generation) {
                hb
            } else {
                ha
            })),
            (Some(h), None) | (None, Some(h)) => Ok(Some(h)),
            (None, None) => match (a, b) {
                (HalfStatus::Corrupt, HalfStatus::Corrupt)
                | (HalfStatus::Empty, HalfStatus::Corrupt) => Err(NvError::Corrupt),
                // Both empty, or torn first-ever write into half A with virgin half B => cleanly empty
                (HalfStatus::Empty, HalfStatus::Empty)
                | (HalfStatus::Corrupt, HalfStatus::Empty) => Ok(None),
                _ => Err(NvError::Corrupt),
            },
        }
    }

    /// Return the active generation counter for `slot`, if any valid record exists.
    pub fn active_generation(&self, slot: SlotId) -> Option<u64> {
        let part = self.layout.partition(slot);
        self.select_active(slot, part)
            .ok()
            .flatten()
            .map(|h| h.generation)
    }
}

impl<F: FlashStorage> NvStore for DualSlotNvStore<F> {
    fn load(&self, slot: SlotId, out: &mut [u8]) -> Result<Option<usize>, NvError> {
        let part = self.layout.partition(slot);
        let Some(active) = self.select_active(slot, part)? else {
            return Ok(None);
        };
        if out.len() < active.payload_len {
            return Err(NvError::BufferTooSmall);
        }
        let data_off = part.half_offset(active.half_b) + RECORD_HEADER_LEN;
        self.flash.read(data_off, &mut out[..active.payload_len])?;
        // Re-verify CRC on the exact output buffer returned to caller (`PRO-17-05`, eliminates TOCTOU).
        if crc32_update(active.hdr_crc_seed, &out[..active.payload_len]) != active.stored_crc {
            out[..active.payload_len].fill(0);
            return Err(NvError::Corrupt);
        }
        Ok(Some(active.payload_len))
    }

    fn store(&mut self, slot: SlotId, data: &[u8]) -> Result<(), NvError> {
        let part = self.layout.partition(slot);
        let data_len_u32 = u32::try_from(data.len()).map_err(|_| NvError::BufferTooSmall)?;
        if part.half_size < RECORD_OVERHEAD || data.len() > part.half_size - RECORD_OVERHEAD {
            return Err(NvError::BufferTooSmall);
        }

        // Always write to the INACTIVE half so the latest valid generation stays untouched!
        // Never silently swallow `NvError::Corrupt` when both halves are corrupt or half B is
        // corrupt on a virgin half A (`Audit #77`).
        let (target_half_b, next_gen) = match self.select_active(slot, part)? {
            Some(active) => (!active.half_b, next_generation(active.generation)),
            None => (false, 1),
        };

        let mut hdr = [0u8; RECORD_HEADER_LEN];
        hdr[0..4].copy_from_slice(&HEADER_MAGIC);
        hdr[4..8].copy_from_slice(&slot_tag(slot).to_le_bytes());
        hdr[8..16].copy_from_slice(&next_gen.to_le_bytes());
        hdr[16..20].copy_from_slice(&data_len_u32.to_le_bytes());
        let hdr_crc = crc32_ieee(&hdr[0..20]);
        hdr[20..24].copy_from_slice(&hdr_crc.to_le_bytes());

        let mut total_crc = crc32_update(0, &hdr);
        total_crc = crc32_update(total_crc, data);

        let base = part.half_offset(target_half_b);
        self.flash.erase_range(base, part.half_size)?;
        let crc_off = base + RECORD_HEADER_LEN + data.len();
        // On byte-writable RRAM where `erase_range` is a no-op, clear any stale `COMMIT_MAGIC`
        // at the target trailer offset BEFORE writing the new header so `COMMIT_MAGIC` is always
        // committed strictly LAST (`PRO-17-07`).
        let mut existing_magic = [0u8; 4];
        self.flash.read(crc_off + 4, &mut existing_magic)?;
        if existing_magic == COMMIT_MAGIC {
            self.flash.write(crc_off + 4, &[0u8; 4])?;
        }
        self.flash.write(base, &hdr)?;
        if !data.is_empty() {
            self.flash.write(base + RECORD_HEADER_LEN, data)?;
        }
        self.flash.write(crc_off, &total_crc.to_le_bytes())?;
        // Commit magic is written strictly LAST.
        self.flash.write(crc_off + 4, &COMMIT_MAGIC)?;
        Ok(())
    }
}

/// In-memory flash simulator with optional byte-accurate power-loss fault injection.
#[derive(Debug, Clone)]
pub struct MemFlash {
    buf: Vec<u8>,
    /// If `Some(n)`, allows `n` more bytes to be written before simulating sudden power loss
    /// (`Err(NvError::WriteFailed)` mid-write).
    pub fail_after_bytes: Option<usize>,
}

impl MemFlash {
    pub fn new(size: usize) -> Self {
        Self {
            buf: vec![0xffu8; size],
            fail_after_bytes: None,
        }
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.buf
    }

    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        &mut self.buf
    }
    fn checked_range(&self, offset: usize, len: usize) -> Result<core::ops::Range<usize>, NvError> {
        let end = offset.checked_add(len).ok_or(NvError::BufferTooSmall)?;
        if end > self.buf.len() {
            return Err(NvError::BufferTooSmall);
        }
        Ok(offset..end)
    }
}

impl FlashStorage for MemFlash {
    fn total_len(&self) -> usize {
        self.buf.len()
    }

    fn read(&self, offset: usize, out: &mut [u8]) -> Result<(), NvError> {
        let range = self.checked_range(offset, out.len())?;
        out.copy_from_slice(&self.buf[range]);
        Ok(())
    }

    fn write(&mut self, offset: usize, data: &[u8]) -> Result<(), NvError> {
        let range = self.checked_range(offset, data.len())?;
        if let Some(remaining) = self.fail_after_bytes {
            if data.len() > remaining {
                // Write only `remaining` bytes (simulating a torn write!) then lose power.
                self.buf[offset..offset + remaining].copy_from_slice(&data[..remaining]);
                self.fail_after_bytes = Some(0);
                return Err(NvError::WriteFailed);
            }
            self.fail_after_bytes = Some(remaining - data.len());
        }
        self.buf[range].copy_from_slice(data);
        Ok(())
    }

    fn erase_range(&mut self, offset: usize, len: usize) -> Result<(), NvError> {
        let range = self.checked_range(offset, len)?;
        self.buf[range].fill(0xff);
        Ok(())
    }
}

// --- Compact binary codecs for CertBundle & AcmeAccount NvStore slots ---

/// Persisted certificate bundle stored in `SlotId::CertBundle`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredCertBundle {
    pub not_before_unix: u64,
    pub not_after_unix: u64,
    pub chain_der: Vec<Vec<u8>>,
}

impl StoredCertBundle {
    /// Fallibly encode certificate bundle parts without silent integer truncation (`XAUD-02-12`).
    pub fn try_encode_parts(
        not_before_unix: u64,
        not_after_unix: u64,
        chain_der: &[Vec<u8>],
    ) -> Result<Vec<u8>, NvError> {
        if chain_der.is_empty() || chain_der.len() > 8 || not_before_unix > not_after_unix {
            return Err(NvError::BufferTooSmall);
        }
        let count_u16 = u16::try_from(chain_der.len()).map_err(|_| NvError::BufferTooSmall)?;
        let mut cap = 18usize;
        for cert in chain_der {
            if cert.is_empty() || u32::try_from(cert.len()).is_err() {
                return Err(NvError::BufferTooSmall);
            }
            cap = cap
                .checked_add(4)
                .and_then(|n| n.checked_add(cert.len()))
                .ok_or(NvError::BufferTooSmall)?;
        }
        let mut out = Vec::new();
        out.try_reserve_exact(cap)
            .map_err(|_| NvError::BufferTooSmall)?;
        out.extend_from_slice(&not_before_unix.to_le_bytes());
        out.extend_from_slice(&not_after_unix.to_le_bytes());
        out.extend_from_slice(&count_u16.to_le_bytes());
        for cert in chain_der {
            let len_u32 = u32::try_from(cert.len()).map_err(|_| NvError::BufferTooSmall)?;
            out.extend_from_slice(&len_u32.to_le_bytes());
            out.extend_from_slice(cert);
        }
        Ok(out)
    }

    /// Encode certificate bundle parts without cloning `chain_der`.
    pub fn encode_parts(not_before_unix: u64, not_after_unix: u64, chain_der: &[Vec<u8>]) -> Vec<u8> {
        Self::try_encode_parts(not_before_unix, not_after_unix, chain_der)
            .expect("cert bundle parts fit wire format")
    }

    pub fn try_encode(&self) -> Result<Vec<u8>, NvError> {
        Self::try_encode_parts(self.not_before_unix, self.not_after_unix, &self.chain_der)
    }

    pub fn encode(&self) -> Vec<u8> {
        Self::encode_parts(self.not_before_unix, self.not_after_unix, &self.chain_der)
    }

    pub fn decode(mut rest: &[u8]) -> Result<Self, NvError> {
        fn take<'a>(rest: &mut &'a [u8], n: usize) -> Result<&'a [u8], NvError> {
            let (head, tail) = rest.split_at_checked(n).ok_or(NvError::Corrupt)?;
            *rest = tail;
            Ok(head)
        }
        fn take_array<const N: usize>(rest: &mut &[u8]) -> Result<[u8; N], NvError> {
            take(rest, N)?
                .try_into()
                .map_err(|_| NvError::Corrupt)
        }

        let not_before_unix = u64::from_le_bytes(take_array(&mut rest)?);
        let not_after_unix = u64::from_le_bytes(take_array(&mut rest)?);
        if not_before_unix > not_after_unix {
            return Err(NvError::Corrupt);
        }
        let count = u16::from_le_bytes(take_array(&mut rest)?) as usize;
        if count == 0 || count > 8 {
            return Err(NvError::Corrupt);
        }
        let mut chain_der = Vec::new();
        chain_der
            .try_reserve_exact(count)
            .map_err(|_| NvError::BufferTooSmall)?;
        for _ in 0..count {
            // Overflow-safe bounds check on 32-bit RV32IMAC via `split_at_checked` (`PRO-17-01`).
            let len = u32::from_le_bytes(take_array(&mut rest)?) as usize;
            if len == 0 {
                return Err(NvError::Corrupt);
            }
            let bytes = take(&mut rest, len)?;
            let mut cert = Vec::new();
            cert.try_reserve_exact(bytes.len())
                .map_err(|_| NvError::BufferTooSmall)?;
            cert.extend_from_slice(bytes);
            chain_der.push(cert);
        }
        if !rest.is_empty() {
            return Err(NvError::Corrupt);
        }
        Ok(Self {
            not_before_unix,
            not_after_unix,
            chain_der,
        })
    }
}

/// Persisted ACME account metadata stored in `SlotId::AcmeAccount`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredAcmeAccount {
    pub account_url: String,
}

impl StoredAcmeAccount {
    /// Fallibly encode account metadata without silent `u16` truncation (`XAUD-02-12`).
    pub fn try_encode(&self) -> Result<Vec<u8>, NvError> {
        let len_u16 = u16::try_from(self.account_url.len()).map_err(|_| NvError::BufferTooSmall)?;
        let cap = 2usize
            .checked_add(self.account_url.len())
            .ok_or(NvError::BufferTooSmall)?;
        let mut out = Vec::new();
        out.try_reserve_exact(cap)
            .map_err(|_| NvError::BufferTooSmall)?;
        out.extend_from_slice(&len_u16.to_le_bytes());
        out.extend_from_slice(self.account_url.as_bytes());
        Ok(out)
    }

    pub fn encode(&self) -> Vec<u8> {
        self.try_encode().expect("account_url len fits u16")
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, NvError> {
        if bytes.len() < 2 {
            return Err(NvError::Corrupt);
        }
        let len = u16::from_le_bytes([bytes[0], bytes[1]]) as usize;
        if bytes.len() != 2 + len {
            return Err(NvError::Corrupt);
        }
        let s = core::str::from_utf8(&bytes[2..]).map_err(|_| NvError::Corrupt)?;
        let mut account_url = String::new();
        account_url
            .try_reserve_exact(s.len())
            .map_err(|_| NvError::BufferTooSmall)?;
        account_url.push_str(s);
        Ok(Self { account_url })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crc32_check_vector() {
        assert_eq!(crc32_ieee(b"123456789"), 0xcbf4_3926);
    }

    #[test]
    fn dual_slot_survives_every_single_byte_torn_write() {
        let layout = NvLayout::default_16k();
        let mut store = DualSlotNvStore::new(MemFlash::new(layout.total_bytes()), layout).unwrap();

        let v1 = b"initial-valid-cert-bundle-payload-v1";
        let v2 = b"updated-cert-bundle-payload-v2-longer-payload-0123456789";

        store.store(SlotId::CertBundle, v1).unwrap();
        assert_eq!(store.active_generation(SlotId::CertBundle), Some(1));

        let total_v2_record = RECORD_OVERHEAD + v2.len();
        // Inject a power loss at EVERY SINGLE byte offset from 0..total_v2_record!
        for cut in 0..total_v2_record {
            let mut flash_copy = store.flash().clone();
            flash_copy.fail_after_bytes = Some(cut);
            let mut torn_store = DualSlotNvStore::new(flash_copy, layout).unwrap();

            // Write of v2 MUST fail with WriteFailed mid-write
            assert_eq!(
                torn_store.store(SlotId::CertBundle, v2),
                Err(NvError::WriteFailed),
                "expected torn write failure at byte offset {cut}"
            );

            // Recovery load MUST still return intact v1 at generation 1!
            let mut buf = [0u8; 256];
            let len = torn_store
                .load(SlotId::CertBundle, &mut buf)
                .unwrap()
                .expect("v1 must survive torn write");
            assert_eq!(&buf[..len], v1, "mismatch after torn write at byte {cut}");
            assert_eq!(torn_store.active_generation(SlotId::CertBundle), Some(1));

            // Subsequent healthy write MUST succeed and advance to generation 2!
            torn_store.flash_mut().fail_after_bytes = None;
            torn_store.store(SlotId::CertBundle, v2).unwrap();
            let len2 = torn_store.load(SlotId::CertBundle, &mut buf).unwrap().unwrap();
            assert_eq!(&buf[..len2], v2);
            assert_eq!(torn_store.active_generation(SlotId::CertBundle), Some(2));
        }
    }

    #[test]
    fn low2_select_active_rejects_empty_a_corrupt_b() {
        let layout = NvLayout::default_16k();
        let mut flash = MemFlash::new(layout.total_bytes());
        // Corrupt half B while leaving half A virgin 0xFF (`(Empty, Corrupt)`).
        let half_b_off = layout.cert_bundle.half_offset(true);
        flash.as_mut_slice()[half_b_off..half_b_off + 4].copy_from_slice(b"BAD!");
        let store = DualSlotNvStore::new(flash, layout).unwrap();
        let mut buf = [0u8; 64];
        assert_eq!(store.load(SlotId::CertBundle, &mut buf), Err(NvError::Corrupt));

        // Torn first-ever write into half A with virgin half B (`(Corrupt, Empty)`) stays cleanly empty.
        let mut flash2 = MemFlash::new(layout.total_bytes());
        let half_a_off = layout.cert_bundle.half_offset(false);
        flash2.as_mut_slice()[half_a_off..half_a_off + 4].copy_from_slice(b"BAO1");
        let mut store2 = DualSlotNvStore::new(flash2, layout).unwrap();
        assert_eq!(store2.load(SlotId::CertBundle, &mut buf), Ok(None));
        // Store recovers cleanly from a torn first-ever write into half A.
        assert_eq!(store2.store(SlotId::CertBundle, b"recovered"), Ok(()));

        // Audit #77: `store()` MUST propagate `NvError::Corrupt` rather than silently swallowing it
        // when `(Empty, Corrupt)` or `(Corrupt, Corrupt)`.
        let mut flash_ec = MemFlash::new(layout.total_bytes());
        flash_ec.as_mut_slice()[half_b_off..half_b_off + 4].copy_from_slice(b"BAD!");
        let mut store_ec = DualSlotNvStore::new(flash_ec, layout).unwrap();
        assert_eq!(
            store_ec.store(SlotId::CertBundle, b"should-fail"),
            Err(NvError::Corrupt)
        );

        let mut flash_cc = MemFlash::new(layout.total_bytes());
        flash_cc.as_mut_slice()[half_a_off..half_a_off + 4].copy_from_slice(b"BAD1");
        flash_cc.as_mut_slice()[half_b_off..half_b_off + 4].copy_from_slice(b"BAD2");
        let mut store_cc = DualSlotNvStore::new(flash_cc, layout).unwrap();
        assert_eq!(
            store_cc.store(SlotId::CertBundle, b"should-fail"),
            Err(NvError::Corrupt)
        );
    }

    #[test]
    fn low3_layout_checked_total_bytes_and_cert_bundle_roundtrip() {
        let layout = NvLayout::default_16k();
        assert_eq!(layout.checked_total_bytes(), Some(16_384));
        assert_eq!(layout.total_bytes(), 16_384);

        let overflow_layout = NvLayout {
            cert_bundle: SlotPartition {
                offset: usize::MAX - 4,
                half_size: 16,
            },
            acme_account: SlotPartition {
                offset: 0,
                half_size: 64,
            },
            app_counters: SlotPartition {
                offset: 128,
                half_size: 64,
            },
        };
        assert_eq!(overflow_layout.checked_total_bytes(), None);
        assert_eq!(overflow_layout.total_bytes(), usize::MAX);

        let bundle = StoredCertBundle {
            not_before_unix: 1_798_260_000,
            not_after_unix: 1_798_360_000,
            chain_der: vec![vec![0x30, 0x03, 0x01, 0x02, 0x03]],
        };
        let encoded = bundle.try_encode().unwrap();
        assert_eq!(StoredCertBundle::decode(&encoded).unwrap(), bundle);
    }
}
