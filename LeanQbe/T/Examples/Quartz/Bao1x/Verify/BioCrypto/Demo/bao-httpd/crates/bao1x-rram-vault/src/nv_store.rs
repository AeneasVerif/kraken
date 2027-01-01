//! Dual-Slot A/B ACME/certificate RRAM store (`HardwareAcmeNvStore`) on `0x603B_0000..0x603B_4000`.
//!
//! See [`crate::layout`] for the unified `168 KiB` user-data + Key-Vault partition table
//! (`16 KiB` ACME A/B + `148 KiB` `BaoRramFs` + `4 KiB` M-mode Sv32 Key-Vault).

use acme_min::{DualSlotNvStore, NvLayout, SlotPartition};
use bao_traits::NvError;

use crate::layout::{PART_ACME_AB_BASE, PART_ACME_AB_LEN};
use crate::rram::{HardwareRram, RramRegion};

/// 16 KiB `acme_min::NvLayout` dedicated to `CertBundle` (2×6 KiB = 12 KiB) and
/// `AcmeAccount` (2×2 KiB = 4 KiB). `AppCounters` are kept in SRAM.
pub const BAO_ACME_LAYOUT_16K: NvLayout = NvLayout {
    cert_bundle: SlotPartition {
        offset: 0,
        half_size: 6 * 1024,
    },
    acme_account: SlotPartition {
        offset: 12 * 1024,
        half_size: 2 * 1024,
    },
    app_counters: SlotPartition {
        offset: 16 * 1024,
        half_size: 0,
    },
};

/// Type alias for the hardware Baochip-1x 16 KiB Dual-Slot ACME/Cert RRAM partition.
pub type HardwareAcmeRegion = RramRegion<PART_ACME_AB_BASE, PART_ACME_AB_LEN, HardwareRram>;

/// Type alias for the hardware Baochip-1x dual-slot ACME/Cert-only `NvStore` (`0x603B_0000..0x603B_4000`).
pub type HardwareAcmeNvStore = DualSlotNvStore<HardwareAcmeRegion>;

/// Mount the 16 KiB dual-slot A/B ACME/Cert partition (`0x603B_0000..0x603B_4000`) directly
/// onto Baochip-1x hardware ReRAM, leaving `0x603B_4000..0x603D_9000` (`148 KiB`) exclusively
/// for `bao_sftp::BaoRramFs` and `0x603D_9000..0x603D_A000` (`4 KiB`) for `KeyVaultMMode`.
///
/// # Safety
/// - Caller MUST execute in RISC-V M-mode with exclusive access to the Baochip-1x RRC
///   controller (`0x4000_0000`) and user-data partition `0x603B_0000..0x603B_4000`.
/// - Must be mounted at most once (or externally serialized) so no two handles concurrently
///   mutate `0x603B_0000..0x603B_4000` or interleave RRC commit sequences.
/// - `HardwareAcmeRegion` enforces at compile time (`RVAULT-44-H1` / `MED-1`) that raw backend
///   accessors cannot be called, preventing escape into `KEYVAULT_BASE_ADDR` or forbidden zones.
pub unsafe fn mount_hardware_acme_only() -> Result<HardwareAcmeNvStore, NvError> {
    let acme_region = RramRegion::new_user_data(unsafe { HardwareRram::new() });
    DualSlotNvStore::new(acme_region, BAO_ACME_LAYOUT_16K)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rram::SimRram;
    use bao_traits::{NvStore, SlotId};

    #[test]
    fn mount_hardware_acme_only_succeeds_without_touching_rram() {
        let _store: HardwareAcmeNvStore = unsafe { mount_hardware_acme_only() }.unwrap();

        let sim = SimRram::new_bao1x_vault();
        let region = RramRegion::<PART_ACME_AB_BASE, PART_ACME_AB_LEN, SimRram>::new_user_data(sim);
        let mut acme = DualSlotNvStore::new(region, BAO_ACME_LAYOUT_16K).unwrap();
        acme.store(SlotId::CertBundle, b"cert-payload").unwrap();
        acme.store(SlotId::AcmeAccount, b"acct-payload").unwrap();

        let mut buf = [0u8; 64];
        let n_cert = acme.load(SlotId::CertBundle, &mut buf).unwrap().unwrap();
        assert_eq!(&buf[..n_cert], b"cert-payload");
        let n_acct = acme.load(SlotId::AcmeAccount, &mut buf).unwrap().unwrap();
        assert_eq!(&buf[..n_acct], b"acct-payload");
    }
}
