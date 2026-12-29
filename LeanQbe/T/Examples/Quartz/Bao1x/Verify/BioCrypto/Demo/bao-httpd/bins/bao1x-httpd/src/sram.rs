//! Unified `.bss` SRAM container (`FirmwareSram`), link-time aligned `HttpsTxSlab`,
//! single `INIT_MASK` bitmask, and single-span volatile scrub primitives (Wave 30).
//!
//! Invariants:
//! - `HTTPS_FAST_TX_SLOTS = 8` is **LOCKED** (`8 * 29,200 + 120 * 7,300 = 1,109,600 B`).
//! - `HttpsTxSlab` statically guarantees `buf.as_ptr() as usize % 4 == 2` at link time.
//! - `BOOT_LOG_BUF` (in `bao1x-boot-rt`) and `UsbHoldSlot` live strictly **outside**
//!   `FirmwareSram` so single-span scrubs preserve the 20 s USB CDC-ACM diagnostic drain.

use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicU32, Ordering};

pub const MAX_HTTPS_CONNS: usize = 128;
pub const HTTPS_TX_BUF_FAST: usize = 29_200; // 20 x 1,460 B MSS
pub const HTTPS_TX_BUF_OVERFLOW: usize = 7_300; // 5 x 1,460 B MSS
pub const HTTPS_FAST_TX_SLOTS: usize = 8; // LOCKED! Do NOT increase to 12.
pub const HTTPS_OVERFLOW_TX_SLOTS: usize = MAX_HTTPS_CONNS - HTTPS_FAST_TX_SLOTS;
pub const HTTPS_TX_SLAB_BYTES: usize =
    HTTPS_FAST_TX_SLOTS * HTTPS_TX_BUF_FAST + HTTPS_OVERFLOW_TX_SLOTS * HTTPS_TX_BUF_OVERFLOW;

/// Statically aligned HTTPS TX slab guaranteeing `buf.as_ptr() as usize % 4 == 2` at link time.
#[repr(C, align(4))]
pub struct HttpsTxSlab {
    _pad: [u8; 2],
    pub buf: [u8; HTTPS_TX_SLAB_BYTES],
}

impl HttpsTxSlab {
    pub const fn zeroed() -> Self {
        Self {
            _pad: [0u8; 2],
            buf: [0u8; HTTPS_TX_SLAB_BYTES],
        }
    }
}

const _: () = {
    assert!(HTTPS_FAST_TX_SLOTS == 8);
    assert!(HTTPS_TX_SLAB_BYTES == 1_109_600);
    assert!(core::mem::align_of::<HttpsTxSlab>() == 4);
    assert!(core::mem::offset_of!(HttpsTxSlab, buf) == 2);
    assert!(core::mem::size_of::<HttpsTxSlab>() == 1_109_604);
};

/// Contiguous byte span holding all secret-bearing cryptographic engines and key material
/// (including the ACME account P-256 private key so `wipe_secret_vault()` always wipes it).
#[repr(C)]
pub struct SecretVault<Sym, X25519, P256, Mlkem, SshHost, AcmeSym, AcmeAcct> {
    pub sym: MaybeUninit<Sym>,
    pub x25519: MaybeUninit<X25519>,
    pub p256: MaybeUninit<P256>,
    pub mlkem: MaybeUninit<Mlkem>,
    pub ssh_host_key: MaybeUninit<SshHost>,
    pub acme_sym: MaybeUninit<AcmeSym>,
    pub acme_acct: MaybeUninit<AcmeAcct>,
}

impl<Sym, X25519, P256, Mlkem, SshHost, AcmeSym, AcmeAcct>
    SecretVault<Sym, X25519, P256, Mlkem, SshHost, AcmeSym, AcmeAcct>
{
    pub const fn uninit() -> Self {
        Self {
            sym: MaybeUninit::uninit(),
            x25519: MaybeUninit::uninit(),
            p256: MaybeUninit::uninit(),
            mlkem: MaybeUninit::uninit(),
            ssh_host_key: MaybeUninit::uninit(),
            acme_sym: MaybeUninit::uninit(),
            acme_acct: MaybeUninit::uninit(),
        }
    }
}

/// Contiguous byte span holding all static service controllers and status cache.
#[repr(C)]
pub struct ServiceSlots<Server, SshServer, AcmeRunner, AcmeDemux, Vfs, StatusCache> {
    pub server: MaybeUninit<Server>,
    pub ssh_server: MaybeUninit<SshServer>,
    pub acme_runner: MaybeUninit<AcmeRunner>,
    pub acme_demux: MaybeUninit<AcmeDemux>,
    pub vfs: MaybeUninit<Vfs>,
    pub status_cache: MaybeUninit<StatusCache>,
}

impl<Server, SshServer, AcmeRunner, AcmeDemux, Vfs, StatusCache>
    ServiceSlots<Server, SshServer, AcmeRunner, AcmeDemux, Vfs, StatusCache>
{
    pub const fn uninit() -> Self {
        Self {
            server: MaybeUninit::uninit(),
            ssh_server: MaybeUninit::uninit(),
            acme_runner: MaybeUninit::uninit(),
            acme_demux: MaybeUninit::uninit(),
            vfs: MaybeUninit::uninit(),
            status_cache: MaybeUninit::uninit(),
        }
    }
}

/// Single authoritative `.bss` container for all secret-bearing engines and service slots.
#[repr(C)]
pub struct FirmwareSram<Secrets, Services> {
    pub secrets: Secrets,
    pub services: Services,
}

impl<Secrets, Services> FirmwareSram<Secrets, Services> {
    pub const fn new(secrets: Secrets, services: Services) -> Self {
        Self { secrets, services }
    }
}

/// Scrub-exempt USB crash-log hold state kept **outside** `FirmwareSram` and off the heap (`RT-09`).
#[repr(C)]
pub struct UsbHoldSlot<Usb> {
    pub usb: MaybeUninit<Usb>,
    pub acm_log_cursor: usize,
    pub acm_prev_dtr: bool,
}

impl<Usb> UsbHoldSlot<Usb> {
    pub const fn uninit() -> Self {
        Self {
            usb: MaybeUninit::uninit(),
            acm_log_cursor: 0,
            acm_prev_dtr: false,
        }
    }
}

// Single `INIT_MASK` bitmask replacing 5+ scattered `AtomicBool`s.
pub const INIT_SERVER: u32 = 1 << 0;
pub const INIT_ACME_SYM: u32 = 1 << 1;
pub const INIT_ACME_RUNNER: u32 = 1 << 2;
pub const INIT_SSH_SERVER: u32 = 1 << 3;
pub const INIT_VFS: u32 = 1 << 4;

pub static INIT_MASK: AtomicU32 = AtomicU32::new(0);

#[inline]
pub fn mark_initialized(bit: u32) {
    INIT_MASK.fetch_or(bit, Ordering::Release);
}

#[inline]
pub fn is_initialized(bit: u32) -> bool {
    (INIT_MASK.load(Ordering::Acquire) & bit) != 0
}

#[inline]
pub fn clear_initialized(bit: u32) -> bool {
    (INIT_MASK.fetch_and(!bit, Ordering::AcqRel) & bit) != 0
}

#[inline]
pub fn take_all_initialized() -> u32 {
    INIT_MASK.swap(0, Ordering::AcqRel)
}

#[inline]
pub fn clear_all_initialized_lockfree() {
    INIT_MASK.store(0, Ordering::Release);
}

/// Volatile-zero `[ptr .. ptr + len)` via [`bao1x_boot_rt::volatile_zero_bytes`].
///
/// # Safety
/// `ptr` must be valid for writes of `len` contiguous bytes (or null / `len == 0`).
#[inline]
pub unsafe fn wipe_raw_volatile(ptr: *mut u8, len: usize) {
    unsafe { bao1x_boot_rt::volatile_zero_bytes(ptr, len) };
}

/// Single-span volatile scrub of `SecretVault`.
/// # Safety
/// `ptr` must point to `len` writable bytes of `SecretVault` with no live references.
#[inline]
pub unsafe fn wipe_secret_vault(ptr: *mut u8, len: usize) {
    unsafe { wipe_raw_volatile(ptr, len) };
}

/// Single-span volatile scrub of the entire `FirmwareSram` container.
/// # Safety
/// `ptr` must point to `len` writable bytes of `FirmwareSram` with no live references.
#[inline]
pub unsafe fn wipe_firmware_sram(ptr: *mut u8, len: usize) {
    unsafe { wipe_raw_volatile(ptr, len) };
}

/// Single-span volatile scrub of the dynamic heap region (`_sheap.._eheap`).
/// # Safety
/// `ptr` must point to `len` writable bytes of the heap region after marking the allocator scrubbed.
#[inline]
pub unsafe fn wipe_heap_region(ptr: *mut u8, len: usize) {
    unsafe { wipe_raw_volatile(ptr, len) };
}

#[cfg(test)]
mod tests {
    use super::*;

    static STATIC_TX_SLAB: HttpsTxSlab = HttpsTxSlab::zeroed();

    #[test]
    fn https_tx_slab_alignment_and_size() {
        assert_eq!(HTTPS_FAST_TX_SLOTS, 8);
        assert_eq!(HTTPS_TX_SLAB_BYTES, 1_109_600);
        assert_eq!(core::mem::size_of::<HttpsTxSlab>(), 1_109_604);
        assert_eq!(core::mem::offset_of!(HttpsTxSlab, buf), 2);
        assert_eq!((STATIC_TX_SLAB.buf.as_ptr() as usize) % 4, 2);
    }

    #[test]
    fn wipe_secret_vault_sram_and_heap_preserves_boot_log() {
        type TestVault =
            SecretVault<[u8; 32], [u8; 48], [u8; 64], [u8; 24], [u8; 16], [u8; 20], [u8; 32]>;
        type TestServices =
            ServiceSlots<[u8; 40], [u8; 28], [u8; 36], [u8; 24], [u8; 16], [u8; 64]>;
        type TestSram = FirmwareSram<TestVault, TestServices>;

        #[repr(C)]
        struct SimMemory {
            sram: TestSram,
            boot_log_buf: [u8; 256],
            usb_hold: UsbHoldSlot<[u8; 64]>,
        }

        let mut mem = SimMemory {
            sram: FirmwareSram::new(TestVault::uninit(), TestServices::uninit()),
            boot_log_buf: [0x5Au8; 256],
            usb_hold: UsbHoldSlot::uninit(),
        };
        let mut heap = [0xA5u8; 512];

        let sram_ptr = (&raw mut mem.sram).cast::<u8>();
        let sram_len = core::mem::size_of::<TestSram>();
        let vault_ptr = (&raw mut mem.sram.secrets).cast::<u8>();
        let vault_len = core::mem::size_of::<TestVault>();
        let svc_ptr = (&raw mut mem.sram.services).cast::<u8>();
        let svc_len = core::mem::size_of::<TestServices>();
        let usb_ptr = (&raw mut mem.usb_hold.usb).cast::<u8>();

        unsafe {
            core::ptr::write_bytes(sram_ptr, 0xA5, sram_len);
            core::ptr::write_bytes(usb_ptr, 0x3C, 64);

            wipe_secret_vault(vault_ptr, vault_len);
            assert!(core::slice::from_raw_parts(vault_ptr, vault_len).iter().all(|&b| b == 0));
            assert!(
                core::slice::from_raw_parts((&raw const mem.sram.secrets.acme_acct).cast::<u8>(), 32)
                    .iter()
                    .all(|&b| b == 0)
            );
            assert!(core::slice::from_raw_parts(svc_ptr, svc_len).iter().all(|&b| b == 0xA5));
            assert!(mem.boot_log_buf.iter().all(|&b| b == 0x5A));

            core::ptr::write_bytes(vault_ptr, 0xA5, vault_len);
            wipe_firmware_sram(sram_ptr, sram_len);
            wipe_heap_region(heap.as_mut_ptr(), heap.len());

            assert!(core::slice::from_raw_parts(sram_ptr, sram_len).iter().all(|&b| b == 0));
            assert!(heap.iter().all(|&b| b == 0));
            assert!(mem.boot_log_buf.iter().all(|&b| b == 0x5A));
            assert!(core::slice::from_raw_parts(usb_ptr, 64).iter().all(|&b| b == 0x3C));
        }
    }

    #[test]
    fn wipe_raw_volatile_handles_unaligned_head_and_tail() {
        let mut buf = [0xEEu8; 32];
        for (start, len) in [(1, 1), (1, 3), (2, 7), (3, 15), (5, 19)] {
            buf.fill(0xEE);
            unsafe { wipe_raw_volatile(buf.as_mut_ptr().add(start), len) };
            assert!(buf[..start].iter().all(|&b| b == 0xEE));
            assert!(buf[start..start + len].iter().all(|&b| b == 0));
            assert!(buf[start + len..].iter().all(|&b| b == 0xEE));
        }
    }

    #[test]
    fn init_mask_lifecycle() {
        clear_all_initialized_lockfree();
        mark_initialized(INIT_SERVER | INIT_SSH_SERVER | INIT_VFS);
        assert!(is_initialized(INIT_SERVER));
        assert!(clear_initialized(INIT_SSH_SERVER));
        assert!(!clear_initialized(INIT_SSH_SERVER));
        assert_eq!(take_all_initialized(), INIT_SERVER | INIT_VFS);
        assert_eq!(take_all_initialized(), 0);
    }
}
