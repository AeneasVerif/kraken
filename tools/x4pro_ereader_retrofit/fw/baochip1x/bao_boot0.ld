/*
 * bao_boot0.ld — Vendor-Compliant Stage-A Boot Verifier Linker Script (BaoInk-X4P Rev K)
 *
 * Closes R1-H13, R1-M30, R1-L23, R1-L24r, R2K-H1 & R2K-L3:
 *   - Matches upstream `betrusted-io/xous-core` (`libs/bao1x-api/src/signatures.rs` &
 *     `docs/datasheets/bao1x_vendor_boot1_rram_reference.md`) at `LOADER_START = 0x6006_0000`:
 *       * `0x6006_0000..0x6006_02FF` (`768 B` `.boot_sig`): `SignatureInFlash` (`Ed25519ph`,
 *         `_jal_instruction = 0x3000006F` = `jal x0, +0x300`).
 *       * `0x6006_0300..0x6006_03FF` (`256 B` `.text.entry`): `_boot0_entry` trampoline
 *         (`0x1000006F` = `jal x0, +0x100` -> `_boot0_start`), zero-padded to `0x6006_0400`.
 *       * `0x6006_0400..0x6006_7FFF` (`31 KiB` `.text` + `.rodata` + `.data` LMA): `_boot0_start`,
 *         all 7 silicon-verified RV32IM kernels, and Stage-A's embedded `"x4p1"` public key.
 *   - Stage-A's dual-copy A/B non-volatile anti-rollback journal resides at 32-byte-aligned
 *     `BAO_NV_ANTIROLLBACK_ADDR = 0x6016_0000..0x6016_003F` (start of writable Runtime Storage RRAM),
 *     strictly outside Stage-A's signed image so anti-rollback commits never mutate Stage-A!
 *   - Taped-out Baochip-1x `VexRiscvAxi4` implements 37 CSRs (`CsrId.all`, ZERO unimplemented CSRs);
 *     Stage-A protection relies on factory `boot1` re-verification on reset, `[0x6006_8000, 0x603D_A000)`
 *     write bounds in `bao_rram_write_32b_staged()`, and 0 RRAM writers linked into Stage-B!
 */

OUTPUT_ARCH(riscv)
ENTRY(_boot0_entry)

MEMORY
{
    RRAM_SIG   (rx)  : ORIGIN = 0x60060000, LENGTH = 0x00000300
    RRAM_ENTRY (rx)  : ORIGIN = 0x60060300, LENGTH = 0x00000100
    RRAM_BOOT0 (rx)  : ORIGIN = 0x60060400, LENGTH = 0x00007C00
    SRAM_BOOT0 (rwx) : ORIGIN = 0x611F0000, LENGTH = 0x00010000
    IFRAM0     (rw)  : ORIGIN = 0x50000000, LENGTH = 0x0001F000
    IFRAM1     (rw)  : ORIGIN = 0x50020000, LENGTH = 0x00020000
}

SECTIONS
{
    /* LOADABLE 768-byte vendor SignatureInFlash header emitted at 0x6006_0000 */
    .boot_sig : ALIGN(4)
    {
        _boot0_sig_start = .;
        KEEP(*(.boot_sig .boot_sig.*))
        . = ORIGIN(RRAM_SIG) + LENGTH(RRAM_SIG);
        _boot0_sig_end = .;
    } > RRAM_SIG

    /* 256-byte trampoline at 0x6006_0300 (`jal x0, +0x100` -> 0x6006_0400) */
    .text.entry :
    {
        _boot0_entry_sec_start = .;
        KEEP(*(.text.entry))
        . = ORIGIN(RRAM_ENTRY) + LENGTH(RRAM_ENTRY);
        _boot0_entry_sec_end = .;
    } > RRAM_ENTRY =0x00

    .text : ALIGN(4)
    {
        _boot0_text_start = .;
        KEEP(*(.text.boot0_start))
        KEEP(*(.text.verified_kernels))
        KEEP(*(.rodata.otp_root_pubkey))
        *(.text .text.*)
        *(.rodata .rodata.* .srodata .srodata.*)
        . = ALIGN(4);
        _boot0_etext = .;
    } > RRAM_BOOT0

    _boot0_sidata = LOADADDR(.data);

    .data : ALIGN(4)
    {
        _boot0_sdata = .;
        *(.data .data.* .sdata .sdata.*)
        . = ALIGN(4);
        _boot0_edata = .;
    } > SRAM_BOOT0 AT > RRAM_BOOT0

    _boot0_image_end = _boot0_sidata + (_boot0_edata - _boot0_sdata);

    .bss (NOLOAD) : ALIGN(4)
    {
        _boot0_sbss = .;
        *(.bss .bss.* .sbss .sbss.*)
        *(COMMON)
        . = ALIGN(16);
        _boot0_ebss = .;
    } > SRAM_BOOT0

    _boot0_stack_top = ORIGIN(SRAM_BOOT0) + LENGTH(SRAM_BOOT0);

    ASSERT((_boot0_sig_end - _boot0_sig_start) == 0x300, "ERROR: Stage-A .boot_sig must be exact 768 bytes (0x300)!")
    ASSERT(_boot0_entry == 0x60060300, "ERROR: Stage-A _boot0_entry must sit at 0x6006_0300!")
    ASSERT(_boot0_start == 0x60060400, "ERROR: Stage-A _boot0_start must sit at 0x6006_0400!")
    ASSERT(_boot0_image_end <= 0x60068000, "ERROR: Stage-A Boot0 image overflows 32 KiB slot 0x6006_0000..0x6006_7FFF!")
    ASSERT(_boot0_ebss <= (_boot0_stack_top - 0x4000), "ERROR: Boot0 SRAM stack space below 16 KiB!")
}
