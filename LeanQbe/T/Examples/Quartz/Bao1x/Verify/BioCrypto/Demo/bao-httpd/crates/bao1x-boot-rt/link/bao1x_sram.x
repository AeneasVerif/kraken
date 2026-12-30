/*
 * bao1x_sram.x — Bare-metal SRAM-boot linker script for Baochip-1x (Dabao).
 *
 * Designed for zero-RRAM-wear Stage-1.5 SRAM iteration:
 *   Stage-1.5 receives a raw binary into SRAM0 @ 0x6100_0000, flushes caches
 *   (`fence.i; .word 0x500F`), arms WDT, and jumps directly to 0x6100_0000.
 *
 * Uses the exact same `_start`, `_sdata`/`_edata`/`_sidata`, `_sbss`/`_ebss`,
 * `_main_stack_top`, and `_trap_stack_top` symbols as `bao1x.x`. Because
 * `_sidata == _sdata`, the `.data` copy loop in `_start` is a 1-cycle no-op.
 *
 * ANTI-BRICK RULES:
 *   - NEVER touches RRAM (< 0x6006_0000 or >= 0x603D_A000).
 *   - NEVER uses flip-link.
 */

ENTRY(_start)

MEMORY
{
    SRAM (rwx)   : ORIGIN = 0x61000000, LENGTH = 0x00200000
    IFRAM0 (rw)  : ORIGIN = 0x50000000, LENGTH = 0x0001F000
    IFRAM1 (rw)  : ORIGIN = 0x50020000, LENGTH = 0x00020000
}

/* DEP-01: 64 KiB main stack accommodates rustls-webpki P-384 chain verify (~25.5 KiB) with >38 KiB headroom. */
PROVIDE(_trap_stack_size = 0x1000);  /* 4 KiB dedicated machine trap stack (0x611F_EFE0..0x611F_FFE0) */
PROVIDE(_main_stack_size = 0x10000); /* 64 KiB main thread stack (0x611E_EFE0..0x611F_EFE0) */

/* Leave a full 32-byte VexRiscv D-cache line gutter at the very top of SRAM (`0x611F_FFE0..0x6120_0000`)
 * so BIO `DEFAULT_MEM_GUTTER_ADDR = 0x611F_FFFC` never shares a D-cache line with `_trap_stack_top` (`LOW-03`). */
_sram_top       = ORIGIN(SRAM) + LENGTH(SRAM);
_trap_stack_top = _sram_top - 32;
_main_stack_top = _trap_stack_top - _trap_stack_size;
_stack_bottom   = _main_stack_top - _main_stack_size;

SECTIONS
{
    /* `_start` is placed directly at 0x6100_0000 for direct Stage-1.5 jump. */
    .text ORIGIN(SRAM) :
    {
        _stext = .;
        _sstart = .;
        KEEP(*(.text.start));
        . = ALIGN(4);
        KEEP(*(.text.entry));
        . = ALIGN(4);
        KEEP(*(.text.trap));
        *(.text .text.*);
        . = ALIGN(4);
    } > SRAM

    .rodata : ALIGN(4)
    {
        _srodata = .;
        *(.srodata .srodata.*);
        *(.rodata .rodata.*);
        . = ALIGN(4);
        _etext = .;
    } > SRAM

    /* Hot inner-loop code in SRAM (VMA == LMA so the copy loop in `_start` is a 1-cycle no-op).
     * Ordered `.sram_hot.dp` (data-plane), then `.sram_hot.hs` (handshake), then legacy `.sram_hot`. */
    .sram_hot : ALIGN(32)
    {
        _ssram_hot = .;
        *(.sram_hot.dp .sram_hot.dp.*);
        *(.sram_hot.hs .sram_hot.hs.*);
        *(.sram_hot .sram_hot.*);
        /* BAORT-44-L3: Pad to a full 32 B VexRiscv cache line so .sram_hot never shares a
         * D-cache line with mutable .data immediately following it. */
        . = ALIGN(32);
        _esram_hot = .;
    } > SRAM

    _sisram_hot = LOADADDR(.sram_hot);

    .data : ALIGN(32)
    {
        _sdata = .;
        PROVIDE(__global_pointer$ = . + 0x800);
        *(.sdata .sdata.* .sdata2 .sdata2.*);
        *(.data .data.*);
        . = ALIGN(4);
        _edata = .;
    } > SRAM

    _sidata = LOADADDR(.data);
    _image_end = MAX(_edata, _esram_hot);

    .bss (NOLOAD) : ALIGN(4)
    {
        _sbss = .;
        *(.sbss .sbss.* .bss .bss.*);
        *(COMMON);
        . = ALIGN(4);
        _ebss = .;
    } > SRAM

    .heap (NOLOAD) : ALIGN(16)
    {
        _sheap = .;
    } > SRAM
    _eheap = _stack_bottom;

    .stack _stack_bottom (NOLOAD) :
    {
        . = . + _main_stack_size + _trap_stack_size;
    } > SRAM

    .ifram0 (NOLOAD) : ALIGN(4)
    {
        _sifram0 = .;
        *(.ifram0 .ifram0.*);
        . = ALIGN(4);
        _eifram0 = .;
    } > IFRAM0

    .ifram1 (NOLOAD) : ALIGN(4)
    {
        _sifram1 = .;
        *(.ifram1 .ifram1.*);
        . = ALIGN(4);
        _eifram1 = .;
    } > IFRAM1

    .got (INFO) :
    {
        KEEP(*(.got .got.*));
    }

    /DISCARD/ :
    {
        *(.eh_frame);
        *(.eh_frame_hdr);
        *(.note.*);
    }
}

ASSERT(ADDR(.text) == 0x61000000, "ERROR(bao1x_sram.x): .text must start at 0x6100_0000");
ASSERT(_sstart == 0x61000000, "ERROR(bao1x_sram.x): _start must sit at 0x6100_0000");
ASSERT(_sisram_hot == _ssram_hot, "ERROR(bao1x_sram.x): SRAM image must have VMA == LMA for .sram_hot");
ASSERT(_sidata == _sdata, "ERROR(bao1x_sram.x): SRAM image must have VMA == LMA for .data");
ASSERT(_stack_bottom >= ORIGIN(SRAM), "ERROR(bao1x_sram.x): stack sizes exceed SRAM capacity");
ASSERT(_sheap <= _eheap, "ERROR(bao1x_sram.x): SRAM heap start (_sheap) collides with stack (_eheap)");
ASSERT(_ebss <= _stack_bottom, "ERROR(bao1x_sram.x): SRAM image + .bss collides with stack");
ASSERT((_main_stack_top & 0xF) == 0 && (_trap_stack_top & 0xF) == 0, "ERROR(bao1x_sram.x): stack tops must be 16-byte aligned");
ASSERT((_ssram_hot & 31) == 0 && (_esram_hot & 31) == 0 && (_sisram_hot & 3) == 0, "ERROR(bao1x_sram.x): .sram_hot must be 32-byte cache-line aligned in SRAM");
ASSERT((_esram_hot - _ssram_hot) <= 0x10000, "ERROR(bao1x_sram.x): .sram_hot exceeds 64 KiB cap");
ASSERT((_sdata & 3) == 0 && (_edata & 3) == 0 && (_sidata & 3) == 0, "ERROR(bao1x_sram.x): .data must be 4-byte aligned");
ASSERT((_sbss & 3) == 0 && (_ebss & 3) == 0, "ERROR(bao1x_sram.x): .bss must be 4-byte aligned");
/* Reserve IFRAM0 Page 31 (0x5001_F000..0x5002_0000: boot1/console UART TX DMA). */
ASSERT(_eifram0 <= 0x5001F000, "ERROR(bao1x_sram.x): .ifram0 overlaps 0x5001_F000 IFRAM0 console UART reserved page");
ASSERT(SIZEOF(.got) == 0, "ERROR(bao1x_sram.x): .got section detected");
