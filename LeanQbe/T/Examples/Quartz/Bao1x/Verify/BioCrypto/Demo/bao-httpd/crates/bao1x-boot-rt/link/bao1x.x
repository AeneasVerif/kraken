/*
 * bao1x.x — Bare-metal RRAM-boot linker script for Baochip-1x (Dabao).
 *
 * Ground-truth Baochip-1x memory map (xous-core offsets/common.rs, dabao-sdk bao1x.ld):
 *   0x6000_0000 .. 0x6001_FFFF  boot0 (128 KiB, immutable RoT — FORBIDDEN)
 *   0x6002_0000 .. 0x6005_FFFF  boot1 (256 KiB, USB/UF2/REPL  — FORBIDDEN)
 *   0x6006_0000 .. 0x6006_02FF  SIGBLOCK (768 B, Ed25519ph SignatureInFlash, prepended by mkuf2.py)
 *   0x6006_0300 .. 0x6006_03FF  .text.entry trampoline (`j _start`, dual-compat with legacy boot1 & JAL)
 *   0x6006_0400 .. _image_end   .text.start (`_start` — exact jump target of current boot1 sigcheck.rs:478)
 *   0x603B_0000 .. 0x603D_9FFF  Persistent ACME / Cert / Key-Vault RRAM (168 KiB — PROTECTED)
 *   0x603D_A000 .. 0x6040_03FF  OWC / ACL / Data Slots / deprecated Key Slots / IFR — FORBIDDEN
 *   0x6100_0000 .. 0x611F_FFFF  Main SRAM (2 MiB contiguous: SRAM0 + SRAM1, cached)
 *   0x5000_0000 .. 0x5001_EFFF  IFRAM0 (124 KiB usable; top 4 KiB 0x5001_F000 reserved for console UART DMA)
 *   0x5002_0000 .. 0x5003_FFFF  IFRAM1 (128 KiB uncached DMA RAM for Corigine USB & BIO)
 *
 * ANTI-BRICK RULES:
 *   - NEVER use flip-link on Baochip-1x.
 *   - Hard link-time ASSERT prevents any code or .data LMA below 0x6006_0300 or >= 0x603B_0000
 *     (protecting persistent ACME/Cert/Key-Vault at 0x603B_0000..0x603D_A000 and OWC/ACL/Slots >= 0x603D_A000).
 *   - Default safety ceiling `_bao1x_program_limit` = 0x603B_0000 (3,391 KiB XIP RRAM, strictly below the 0x603B_0000 NvStore/Vault).
 */

ENTRY(_start)

MEMORY
{
    /* Populated by mkuf2.py (768 B SignatureInFlash), never emitted by the linker. */
    SIGBLOCK (r)  : ORIGIN = 0x60060000, LENGTH = 0x00000300

    /* Safe firmware RRAM window: 0x6006_0300 .. 0x603B_0000 (3,391 KiB max; protects Vault @ 0x603B_0000). */
    RRAM (rx)     : ORIGIN = 0x60060300, LENGTH = 0x0034FD00

    /* Main cached SRAM: SRAM0 (1 MiB) + SRAM1 (1 MiB) = 2 MiB. */
    SRAM (rwx)    : ORIGIN = 0x61000000, LENGTH = 0x00200000

    /* Uncached DMA SRAM banks (IFRAM0 top 4 KiB reserved for boot1/console UART TX buffer). */
    IFRAM0 (rw)   : ORIGIN = 0x50000000, LENGTH = 0x0001F000
    IFRAM1 (rw)   : ORIGIN = 0x50020000, LENGTH = 0x00020000
}

/* Absolute safety boundaries (protects boot0/1 < 0x6006_0000 and persisted Vault >= 0x603B_0000). */
_bao1x_baremetal_start = 0x60060000;
_bao1x_rram_hard_limit = 0x603B0000;
/* Default firmware ceiling (3,391 KiB XIP RRAM; strictly below persisted NvStore/Vault @ 0x603B_0000). */
PROVIDE(_bao1x_program_limit = 0x603B0000);

/* Stack configuration (standard top-of-SRAM downward growth; NEVER flip-link!).
 * DEP-01: 64 KiB main stack accommodates rustls-webpki P-384 chain verify (~25.5 KiB) with >38 KiB headroom. */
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
    /* Dual-entry header:
     *   0x6006_0300: `_entry` (`j _start`, 4 B) — target of SIGBLOCK `jal x0, +0x300` & legacy boot1
     *   0x6006_0400: `_start`                   — exact target of current boot1 (`HEADER_LEN = 0x400`)
     */
    .text ORIGIN(RRAM) :
    {
        _stext = .;
        KEEP(*(.text.entry));
        . = ORIGIN(RRAM) + 0x100;
        _sstart = .;
        KEEP(*(.text.start));
        . = ALIGN(4);
        KEEP(*(.text.trap));
        *(.text .text.*);
        . = ALIGN(4);
    } > RRAM

    .rodata : ALIGN(4)
    {
        _srodata = .;
        *(.srodata .srodata.*);
        *(.rodata .rodata.*);
        . = ALIGN(4);
        _etext = .;
    } > RRAM

    /* Hot inner-loop code placed in cached SRAM (VMA, 32 B VexRiscv cache-line aligned)
     * and stored in RRAM (LMA) to eliminate 4-6x RRAM XIP I-cache refill stalls.
     * Functions opt in via:
     *   - `#[link_section = ".sram_hot.dp"]` (data-plane hot code — placed first)
     *   - `#[link_section = ".sram_hot.hs"]` (handshake hot code — placed second)
     *   - `#[link_section = ".sram_hot"]`    (legacy unsplit hot code — backward-compatible) */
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
    } > SRAM AT > RRAM

    _sisram_hot = LOADADDR(.sram_hot);

    .data : ALIGN(32)
    {
        _sdata = .;
        /* Must be named __global_pointer$ for RISC-V linker relaxations. */
        PROVIDE(__global_pointer$ = . + 0x800);
        *(.sdata .sdata.* .sdata2 .sdata2.*);
        *(.data .data.*);
        . = ALIGN(4);
        _edata = .;
    } > SRAM AT > RRAM

    _sidata = LOADADDR(.data);
    _image_end = MAX(_sidata + (_edata - _sdata), _sisram_hot + (_esram_hot - _ssram_hot));

    .bss (NOLOAD) : ALIGN(4)
    {
        _sbss = .;
        *(.sbss .sbss.* .bss .bss.*);
        *(COMMON);
        . = ALIGN(4);
        _ebss = .;
    } > SRAM

    /* Remaining SRAM between _ebss and _stack_bottom is available for heap / pools. */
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

    /* Detect unsupported dynamic relocations. */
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

/* --- Link-Time Anti-Brick & Layout Assertions --- */
ASSERT(ADDR(.text) == 0x60060300, "ERROR(bao1x.x): .text must start at 0x6006_0300 (right after 768 B SIGBLOCK)");
ASSERT(_sstart == 0x60060400, "ERROR(bao1x.x): _start must sit at 0x6006_0400 (exact boot1 HEADER_LEN jump target)");
ASSERT(_sisram_hot >= 0x60060300, "ANTI-BRICK(bao1x.x): .sram_hot LMA is inside boot0/boot1 (< 0x6006_0300)");
ASSERT(_sidata >= 0x60060300, "ANTI-BRICK(bao1x.x): .data LMA is inside boot0/boot1 (< 0x6006_0300)");
ASSERT(_image_end <= _bao1x_rram_hard_limit, "ANTI-BRICK(bao1x.x): image overflows into persisted Vault/OWC/ACL/Slots (>= 0x603B_0000)");
ASSERT(_image_end <= _bao1x_program_limit, "ERROR(bao1x.x): image exceeds _bao1x_program_limit (default 0x603B_0000)");
ASSERT(_stack_bottom >= ORIGIN(SRAM), "ERROR(bao1x.x): stack sizes exceed SRAM capacity");
ASSERT(_sheap <= _eheap, "ERROR(bao1x.x): SRAM heap start (_sheap) collides with stack (_eheap)");
ASSERT((_eheap - _sheap) >= 0x34000, "ERROR(bao1x.x): SRAM heap below 208 KiB floor");
ASSERT(_ebss <= _stack_bottom, "ERROR(bao1x.x): SRAM .bss collides with stack");
ASSERT((_main_stack_top & 0xF) == 0 && (_trap_stack_top & 0xF) == 0, "ERROR(bao1x.x): stack tops must be 16-byte aligned");
ASSERT((_ssram_hot & 31) == 0 && (_esram_hot & 31) == 0 && (_sisram_hot & 3) == 0, "ERROR(bao1x.x): .sram_hot must be 32-byte cache-line aligned in SRAM and 4-byte aligned in LMA");
ASSERT((_esram_hot - _ssram_hot) <= 0x7000, "ERROR(bao1x.x): .sram_hot exceeds 28 KiB cap");
ASSERT((_sdata & 3) == 0 && (_edata & 3) == 0 && (_sidata & 3) == 0, "ERROR(bao1x.x): .data must be 4-byte aligned");
ASSERT((_sbss & 3) == 0 && (_ebss & 3) == 0, "ERROR(bao1x.x): .bss must be 4-byte aligned");
/* Reserve IFRAM0 Page 31 (0x5001_F000..0x5002_0000: boot1/console UART TX DMA). */
ASSERT(_eifram0 <= 0x5001F000, "ERROR(bao1x.x): .ifram0 overlaps 0x5001_F000 IFRAM0 console UART reserved page");
ASSERT(SIZEOF(.got) == 0, "ERROR(bao1x.x): .got section detected (PIC/dynamic relocations unsupported)");
