/*
 * c5_companion.ld — Freestanding ESP32-C5HF4 RV32IMAC Unified Internal SRAM Application Linker Script
 *
 * Target: ESP32-C5HF4 unified internal IRAM/DRAM (SOC_MEM_INTERNAL_LOW = 0x4080_0000 .. 0x4086_0000).
 *   - 0x4080_0000 .. 0x4084_FFFF (320 KiB): Application .text, .rodata, .data, .bss (_start = 0x40800000).
 *   - 0x4085_0000 .. 0x4085_7FFF (32 KiB) : Used by 2nd-stage bootloader at boot (@ flash 0x2000),
 *     then reclaimed as Application downward runtime stack (_c5_stack_top = 0x40858000, strictly
 *     below SOC_ROM_STACK_START = 0x4085e5a0).
 *   - Packaged into 0xE9 chip_id=0x0017 esp_image_header_t format so it boots directly out of
 *     internal SRAM with zero flash-cache MMU dependency whether loaded by 2nd-stage bootloader
 *     from factory partition @ 0x10000 OR directly by ESP32-C5 mask ROM @ 0x2000.
 */

OUTPUT_ARCH(riscv)
ENTRY(_c5_start)

MEMORY
{
    HP_SRAM (rwx) : ORIGIN = 0x40800000, LENGTH = 0x00050000
}

PHDRS
{
    text PT_LOAD FLAGS(5); /* PF_R | PF_X */
    data PT_LOAD FLAGS(6); /* PF_R | PF_W */
}

SECTIONS
{
    .text ORIGIN(HP_SRAM) : ALIGN(4)
    {
        _c5_stext = .;
        _start = .;
        KEEP(*(.text.entry))
        *(.text .text.*)
        . = ALIGN(4);
        _c5_etext = .;
    } > HP_SRAM :text

    .rodata : ALIGN(4)
    {
        _c5_srodata = .;
        *(.rodata .rodata.* .srodata .srodata.*)
        . = ALIGN(4);
        _c5_erodata = .;
    } > HP_SRAM :data

    .data : ALIGN(4)
    {
        _c5_sdata = .;
        *(.data .data.* .sdata .sdata.*)
        . = ALIGN(4);
        _c5_edata = .;
    } > HP_SRAM :data

    _c5_sidata = LOADADDR(.data);

    .bss (NOLOAD) : ALIGN(4)
    {
        _c5_sbss = .;
        *(.bss .bss.* .sbss .sbss.*)
        *(COMMON)
        . = ALIGN(16);
        _c5_ebss = .;
    } > HP_SRAM :data

    /* Runtime stack top strictly below ESP32-C5 SOC_ROM_STACK_START (0x4085e5a0) */
    _c5_stack_top = 0x40858000;

    ASSERT(_c5_start == 0x40800000, "ERROR: _c5_start must be placed at 0x40800000!")
    ASSERT(_c5_ebss <= 0x40850000, "ERROR: Companion app overlaps 2nd-stage bootloader region 0x40850000!")
    ASSERT(_c5_stack_top < 0x4085E5A0, "ERROR: _c5_stack_top exceeds ESP32-C5 SOC_ROM_STACK_START!")
}
