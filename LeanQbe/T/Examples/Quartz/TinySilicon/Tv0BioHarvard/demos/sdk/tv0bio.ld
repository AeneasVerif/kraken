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
  } > FLASH

  .rodata : ALIGN(4) {
    *(.rodata .rodata.* .srodata .srodata.*)
  } > FLASH

  _sidata = LOADADDR(.data);
  .data : ALIGN(4) {
    _sdata = .;
    *(.data.hot .data.hot.*)
    *(.data .data.* .sdata .sdata.*)
    . = ALIGN(4);
    _edata = .;
  } > DTCM AT > FLASH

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
