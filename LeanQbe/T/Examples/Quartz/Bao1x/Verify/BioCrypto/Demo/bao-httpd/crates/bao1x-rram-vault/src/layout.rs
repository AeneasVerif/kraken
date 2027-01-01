//! Unified Baochip-1x User-Data + Key-Vault RRAM Partition Table (`0x603B_0000..0x603D_A000`).
//!
//! All `168 KiB` of writable post-firmware ReRAM is partitioned into three contiguous,
//! non-overlapping, 4 KiB Sv32 page-aligned regions strictly below the forbidden hardware
//! region (`0x603D_A000..0x6040_0400`):
//!
//! | Partition | Physical Address Range | Size | Pages (4 KiB) | Owner |
//! | :--- | :--- | :---: | :---: | :--- |
//! | **ACME + Cert A/B** | `0x603B_0000..0x603B_4000` | `16 KiB` | 4 | `HardwareAcmeNvStore` (`CertBundle` 2×6 KiB + `AcmeAccount` 2×2 KiB) |
//! | **RRAM FS (`BaoRramFs`)** | `0x603B_4000..0x603D_9000` | `148 KiB` | 37 | `bao_sftp::BaoRramFs` CoW filesystem |
//! | **Sv32 Key-Vault** | `0x603D_9000..0x603D_A000` | `4 KiB` | 1 | M-mode ONLY (`KeyVaultMMode`; excluded from user-data writes) |
//! | **FORBIDDEN HW** | `0x603D_A000..0x6040_0400` | `153 KiB` | — | OWCs, ACLs, Data Slots, deprecated Key Slots, IFR — **HARD REJECTED** |

use crate::rram::{
    HARD_MAX_WRITE_ADDR, KEYVAULT_BASE_ADDR, KEYVAULT_END_ADDR, KEYVAULT_SIZE, USER_DATA_MAX_ADDR,
    USER_DATA_MIN_ADDR,
};

/// 4 KiB Sv32 page granularity shared by all RRAM partitions.
pub const RRAM_PAGE_SIZE: usize = 4 * 1024;

/// 16 KiB Dual-Slot A/B ACME & Cert partition (`0x603B_0000..0x603B_4000`).
pub const PART_ACME_AB_BASE: u32 = USER_DATA_MIN_ADDR; // 0x603B_0000
pub const PART_ACME_AB_LEN: usize = 16 * 1024; // 0x4000
pub const PART_ACME_AB_END: u32 = PART_ACME_AB_BASE + PART_ACME_AB_LEN as u32; // 0x603B_4000

/// 148 KiB CoW RRAM filesystem partition (`0x603B_4000..0x603D_9000`), owned by `bao_sftp::BaoRramFs`.
pub const PART_RRAM_FS_BASE: u32 = PART_ACME_AB_END; // 0x603B_4000
pub const PART_RRAM_FS_LEN: usize = 148 * 1024; // 0x2_5000
pub const PART_RRAM_FS_END: u32 = PART_RRAM_FS_BASE + PART_RRAM_FS_LEN as u32; // 0x603D_9000

/// 4 KiB M-mode Sv32 Key-Vault partition (`0x603D_9000..0x603D_A000`).
pub const PART_KEYVAULT_BASE: u32 = KEYVAULT_BASE_ADDR; // 0x603D_9000
pub const PART_KEYVAULT_LEN: usize = KEYVAULT_SIZE; // 0x1000
pub const PART_KEYVAULT_END: u32 = KEYVAULT_END_ADDR; // 0x603D_A000

/// Total size of the unified user-data + Key-Vault RRAM area (`168 KiB`).
pub const VAULT_TOTAL_LEN: usize = PART_ACME_AB_LEN + PART_RRAM_FS_LEN + PART_KEYVAULT_LEN;

/// Descriptor for one partition in the unified `168 KiB` Baochip-1x vault map.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RramPartition {
    pub name: &'static str,
    pub base: u32,
    pub len: usize,
}

impl RramPartition {
    /// Exclusive upper physical address (`base + len`).
    pub const fn end(&self) -> u32 {
        self.base + self.len as u32
    }
}

/// Complete, ordered partition table for `0x603B_0000..0x603D_A000`.
pub const VAULT_PARTITIONS: [RramPartition; 3] = [
    RramPartition {
        name: "acme_ab",
        base: PART_ACME_AB_BASE,
        len: PART_ACME_AB_LEN,
    },
    RramPartition {
        name: "rram_fs",
        base: PART_RRAM_FS_BASE,
        len: PART_RRAM_FS_LEN,
    },
    RramPartition {
        name: "keyvault",
        base: PART_KEYVAULT_BASE,
        len: PART_KEYVAULT_LEN,
    },
];

/// Compile-time non-overlap, contiguity, alignment, and anti-brick upper-bound assertions.
const _: () = {
    // Exact canonical addresses
    assert!(PART_ACME_AB_BASE == 0x603B_0000);
    assert!(PART_RRAM_FS_BASE == 0x603B_4000);
    assert!(PART_KEYVAULT_BASE == 0x603D_9000);
    assert!(PART_KEYVAULT_END == 0x603D_A000);

    // Non-empty, strictly ordered, contiguous, non-overlapping
    assert!(PART_ACME_AB_LEN == 16 * 1024);
    assert!(PART_RRAM_FS_LEN == 148 * 1024);
    assert!(PART_KEYVAULT_LEN == 4 * 1024);
    assert!(VAULT_TOTAL_LEN == 168 * 1024);

    assert!(PART_ACME_AB_BASE < PART_ACME_AB_END);
    assert!(PART_ACME_AB_END <= PART_RRAM_FS_BASE);
    assert!(PART_ACME_AB_END == PART_RRAM_FS_BASE);
    assert!(PART_RRAM_FS_BASE < PART_RRAM_FS_END);
    assert!(PART_RRAM_FS_END <= PART_KEYVAULT_BASE);
    assert!(PART_RRAM_FS_END == PART_KEYVAULT_BASE);
    assert!(PART_KEYVAULT_BASE < PART_KEYVAULT_END);

    // User-data partitions stay strictly below KEYVAULT_BASE_ADDR (`0x603D_9000`)
    assert!(PART_RRAM_FS_END == USER_DATA_MAX_ADDR);
    // Entire table ends strictly at HARD_MAX_WRITE_ADDR (`0x603D_A000`, below forbidden HW!)
    assert!(PART_KEYVAULT_END == HARD_MAX_WRITE_ADDR);
    assert!(PART_KEYVAULT_END - PART_ACME_AB_BASE == VAULT_TOTAL_LEN as u32);

    // 4 KiB Sv32 page alignment for every partition base and length
    assert!(PART_ACME_AB_BASE as usize % RRAM_PAGE_SIZE == 0);
    assert!(PART_ACME_AB_LEN % RRAM_PAGE_SIZE == 0);
    assert!(PART_RRAM_FS_BASE as usize % RRAM_PAGE_SIZE == 0);
    assert!(PART_RRAM_FS_LEN % RRAM_PAGE_SIZE == 0);
    assert!(PART_KEYVAULT_BASE as usize % RRAM_PAGE_SIZE == 0);
    assert!(PART_KEYVAULT_LEN % RRAM_PAGE_SIZE == 0);
};
