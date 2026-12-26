/*
 * bao_x4p.ld — Baochip-1x Bare-Metal Linker Script for Signed Stage-B E-Reader App (Rev K)
 *
 * Two-Stage Silicon-True RRAM Layout (Closes NEW-1):
 *   - RRAM 0x6006_0000..0x6006_7FFF: 32 KiB Stage-A Two-Hop Signed Verifier (`bao_boot0_rom.bin`)
 *   - RRAM 0x6006_8000..0x6006_82FF: 768-byte LOADABLE signed Stage-B header (`.boot_sig`)
 *   - RRAM 0x6006_8300..0x6006_83FF: `.text.entry` trampoline (`_entry`)
 *   - RRAM 0x6006_8400..0x6015_FFFF: `_start + .text + .rodata` (Stage-B application slot)
 *   - SRAM 0x6100_0000..0x611F_FFFF: 2 MiB Main SRAM (.data, .bss, stacks)
 *   - IFRAM0 0x5000_0000..0x5001_EFFF: 124 KiB UDMA DMA SRAM (top 4 KiB 0x5001_F000
 *     strictly reserved for boot1 UART TX buffer!)
 *   - IFRAM1 0x5002_0000..0x5003_FFFF: 128 KiB Corigine USB UDC DMA SRAM
 */

OUTPUT_ARCH(riscv)
ENTRY(_entry)

MEMORY
{
    RRAM_SIG   (rx)  : ORIGIN = 0x60068000, LENGTH = 0x00000300
    RRAM_ENTRY (rx)  : ORIGIN = 0x60068300, LENGTH = 0x00000100
    RRAM_PROG  (rx)  : ORIGIN = 0x60068400, LENGTH = 0x000F7C00
    SRAM       (rwx) : ORIGIN = 0x61000000, LENGTH = 0x00200000
    IFRAM0     (rw)  : ORIGIN = 0x50000000, LENGTH = 0x0001F000
    IFRAM1     (rw)  : ORIGIN = 0x50020000, LENGTH = 0x00020000
}

SECTIONS
{
    /* LOADABLE 768-byte .boot_sig emitted at 0x6006_8000 */
    .boot_sig : ALIGN(4)
    {
        _boot_sig_start = .;
        KEEP(*(.boot_sig .boot_sig.*))
        . = ORIGIN(RRAM_SIG) + LENGTH(RRAM_SIG);
        _boot_sig_end = .;
    } > RRAM_SIG

    .text.entry :
    {
        _boot_image_start = .;
        KEEP(*(.text.entry))
        . = ORIGIN(RRAM_ENTRY) + LENGTH(RRAM_ENTRY);
    } > RRAM_ENTRY =0x00

    .text : ALIGN(4)
    {
        KEEP(*(.text.start))
        KEEP(*(.text.verified_kernels))
        *(.text .text.*)
        *(.rodata .rodata.* .srodata .srodata.*)
        . = ALIGN(4);
        _etext = .;
    } > RRAM_PROG

    _sidata = LOADADDR(.data);

    .data : ALIGN(4)
    {
        _sdata = .;
        *(.data .data.* .sdata .sdata.*)
        . = ALIGN(4);
        _edata = .;
    } > SRAM AT > RRAM_PROG

    _boot_image_end = _sidata + (_edata - _sdata);

    .bss (NOLOAD) : ALIGN(4)
    {
        _sbss = .;
        *(.bss .bss.* .sbss .sbss.*)
        *(COMMON)
        . = ALIGN(16);
        _ebss = .;
    } > SRAM

    .dma_buffers (NOLOAD) : ALIGN(64)
    {
        _sdma0 = .;
        KEEP(*(.dma_buffers .dma_buffers.*))
        . = ALIGN(64);
        _edma0 = .;
    } > IFRAM0

    .udc_dma_buffers (NOLOAD) : ALIGN(64)
    {
        _sdma1 = .;
        KEEP(*(.udc_dma_buffers .udc_dma_buffers.*))
        . = ALIGN(64);
        _edma1 = .;
    } > IFRAM1

    _stack_top = ORIGIN(SRAM) + LENGTH(SRAM);

    ASSERT((_boot_sig_end - _boot_sig_start) == 0x300, "ERROR: .boot_sig must be exact 768 bytes!")
    ASSERT(_edma0 <= 0x5001F000, "ERROR: .dma_buffers overlaps boot1 reserved IFRAM0 0x5001_F000!")
    ASSERT(_boot_image_end <= 0x60100000, "ERROR: Stage-B RRAM program image exceeds DFU limit 0x600F_FFFF!")
    ASSERT(_ebss <= (_stack_top - 0x4000), "ERROR: SRAM stack space below 16 KiB!")
}
