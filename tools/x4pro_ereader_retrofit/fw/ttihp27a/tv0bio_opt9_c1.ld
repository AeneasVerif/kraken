/* TV0Bio-Harvard (Opt 9 C1: pcHi[21:2] 20b -> 2 MiB XIP Window) Hardened Linker Script
 * Compatible with LLVM ld.lld & GNU riscv32-unknown-elf-ld for fw/ttihp27a/*.elf.
 */
ENTRY(_start)

MEMORY {
  FLASH (rx)  : ORIGIN = 0x00000000, LENGTH = 2M
  PSRAM (rwx) : ORIGIN = 0x00400000, LENGTH = 2M
  DTCM  (rwx) : ORIGIN = 0x20000000, LENGTH = 512
}

SECTIONS {
  .text.boot 0x00000000 : {
    KEEP(*(.text.init))
    . = ALIGN(64);
    KEEP(*(.text.vec))
  } > FLASH

  .text.hot : ALIGN(128) {
    _stext_hot = .;
    KEEP(*(.text.hot .text.hot.*))
    _etext_hot = .;
  } > FLASH

  ASSERT((_etext_hot - _stext_hot) <= 512, "ERROR: .text.hot exceeds 512B 4-line I-Cache!")

  .text : ALIGN(4) {
    *(.text .text.*)
    _etext = .;
  } > FLASH

  .rodata : ALIGN(4) {
    *(.rodata .rodata.* .srodata .srodata.*)
    . = ALIGN(4);
    _erodata = .;
  } > FLASH

  _sidata = LOADADDR(.data);
  .data : ALIGN(4) {
    _sdata = .;
    *(.data.hot .data.hot.*)
    *(.data .data.* .sdata .sdata.*)
    . = ALIGN(4);
    _edata = .;
  } > DTCM AT > FLASH

  /* Opt 9 C1 (pcHi[21:2] 20-bit): hard 2 MiB (0x00200000) XIP + LMA guardrail! */
  __xip_code_end = _etext;
  __flash_end    = LOADADDR(.data) + SIZEOF(.data);
  ASSERT(_etext <= 0x00200000, "Opt9-C1: code exceeds 2 MiB XIP pcHi[21:2] window")
  ASSERT(__xip_code_end <= 0x00200000, "Opt9-C1: code exceeds 2 MiB XIP pcHi[21:2] window")
  ASSERT(__flash_end <= 0x00200000, "Opt9-C1: flash image exceeds 2 MiB XIP window")

  .bss (NOLOAD) : ALIGN(4) {
    _sbss = .;
    *(.bss .bss.* .sbss .sbss.* COMMON)
    . = ALIGN(4);
    _ebss = .;
  } > DTCM

  _dtcm_used = _ebss - ORIGIN(DTCM);
  _stack_top = ORIGIN(DTCM) + LENGTH(DTCM);

  ASSERT(_dtcm_used <= 512, "ERROR: Static .data + .bss exceeds 512B D-TCM!")

  /DISCARD/ : {
    *(.comment)
    *(.eh_frame*)
    *(.riscv.attributes)
  }
}
