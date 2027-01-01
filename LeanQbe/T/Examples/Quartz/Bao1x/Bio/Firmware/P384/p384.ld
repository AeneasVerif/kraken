ENTRY(_start)
SECTIONS {
  . = 0x60090000;
  .text : {
    *(.text._start)
    *(.text .text.*)
  }
  . = ALIGN(4);
  .rodata : {
    *(.rodata .rodata.*)
  }
  /DISCARD/ : {
    *(.eh_frame*)
    *(.comment*)
    *(.riscv.attributes*)
    *(.debug*)
  }
}
