/*
 * c5_bootloader_2nd_stage.ld — ESP32-C5HF4 RV32IMAC 2nd-Stage Bootloader Linker Script (@ Flash 0x2000)
 *
 * Linked strictly inside 0x4085_0000 .. 0x4085_7FFF (32 KiB):
 *   - Strictly above companion app SRAM [0x4080_0000 .. 0x4084_FFFF] (ZERO segment overlap!)
 *   - Strictly below ESP32-C5 SOC_ROM_STACK_START (0x4085e5a0) & ROM SPI flash data (0x4085ffec)!
 */

OUTPUT_ARCH(riscv)
ENTRY(_c5_bl_start)

MEMORY
{
    BL_SRAM (rwx) : ORIGIN = 0x40850000, LENGTH = 0x00008000
}

PHDRS
{
    text PT_LOAD FLAGS(5); /* PF_R | PF_X */
    data PT_LOAD FLAGS(6); /* PF_R | PF_W */
}

SECTIONS
{
    .text ORIGIN(BL_SRAM) : ALIGN(4)
    {
        _c5_bl_stext = .;
        KEEP(*(.text.entry))
        *(.text .text.*)
        . = ALIGN(4);
        _c5_bl_etext = .;
    } > BL_SRAM :text

    .rodata : ALIGN(4)
    {
        _c5_bl_srodata = .;
        *(.rodata .rodata.* .srodata .srodata.*)
        . = ALIGN(4);
        _c5_bl_erodata = .;
    } > BL_SRAM :data

    .data : ALIGN(4)
    {
        _c5_bl_sdata = .;
        *(.data .data.* .sdata .sdata.*)
        . = ALIGN(4);
        _c5_bl_edata = .;
    } > BL_SRAM :data

    .bss (NOLOAD) : ALIGN(4)
    {
        _c5_bl_sbss = .;
        *(.bss .bss.* .sbss .sbss.*)
        *(COMMON)
        . = ALIGN(16);
        _c5_bl_ebss = .;
    } > BL_SRAM :data

    _c5_bl_stack_top = ORIGIN(BL_SRAM) + LENGTH(BL_SRAM); /* 0x40858000 < 0x4085e5a0 */

    ASSERT(_c5_bl_stext == 0x40850000, "ERROR: 2nd-stage bootloader entry must be at 0x40850000!")
    ASSERT(_c5_bl_ebss <= (_c5_bl_stack_top - 0x2000), "ERROR: 2nd-stage bootloader stack < 8 KiB!")
}
