#![no_std]
//! Anti-brick Baochip-1x ReRAM driver, unified 168 KiB partition layout, dual-slot A/B
//! ACME/certificate store, constant-time software ECDSA P-256 signer, and Sv32 M/S-mode
//! Key-Vault boundary for `bao-httpd`.

extern crate alloc;

pub mod keyvault;
pub mod layout;
pub mod nv_store;
pub mod rram;
pub mod signer;

pub use keyvault::{
    BKV1_CURVE_P256, BKV1_MAGIC, BKV1_RECORD_LEN, BKV1_RRAM_SPAN, KEYVAULT_DESTROY_MAGIC,
    KeyVaultError, KeyVaultMMode, KeyVaultSlot, KeyVaultStatus,
};
pub use layout::{
    PART_ACME_AB_BASE, PART_ACME_AB_END, PART_ACME_AB_LEN, PART_KEYVAULT_BASE, PART_KEYVAULT_END,
    PART_KEYVAULT_LEN, PART_RRAM_FS_BASE, PART_RRAM_FS_END, PART_RRAM_FS_LEN, RRAM_PAGE_SIZE,
    RramPartition, VAULT_PARTITIONS, VAULT_TOTAL_LEN,
};
pub use nv_store::{
    BAO_ACME_LAYOUT_16K, HardwareAcmeNvStore, HardwareAcmeRegion, mount_hardware_acme_only,
};
pub use rram::{
    CheckedUserRram, HARD_MAX_WRITE_ADDR, HARD_MIN_WRITE_ADDR, HardwareRram, KEYVAULT_BASE_ADDR,
    KEYVAULT_END_ADDR, KEYVAULT_SIZE, RRAM_ACL_START, RRAM_BASE, RRAM_BOOT_END, RRAM_BOOT0_START,
    RRAM_BOOT1_START, RRAM_DATA_SLOTS_START, RRAM_DEPRECATED_KEY_SLOTS_END,
    RRAM_DEPRECATED_KEY_SLOTS_START, RRAM_IFR_END, RRAM_IFR_START, RRAM_OWC_START,
    RRAM_TOTAL_SIZE, RRAM_WORD_SIZE, RRAM_WRITE_RETRIES, RRC_CR_ADDR, RRC_CR_NORMAL,
    RRC_CR_SECURITY, RRC_CR_WRITE_CMD, RRC_LOAD_BUFFER, RRC_MMIO_END, RRC_WRITE_BUFFER,
    RramBackend, RramError, RramRegion, SimRram, USER_DATA_MAX_ADDR, USER_DATA_MIN_ADDR,
    cache_flush, validate_hardware_write_range, validate_user_data_range,
};
pub use signer::{
    P256_HALF_ORDER_BE, P256SignEngine, PluggableP256Signer, SwP256Signer, is_low_s,
    tls13_server_cert_verify_digest,
};
