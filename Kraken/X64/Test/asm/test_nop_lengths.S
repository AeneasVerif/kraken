before_nops:
.nops 7
between_nops:
.nops 12
after_nops:
movq $between_nops-before_nops, %rax
movq $after_nops-between_nops, %rdx
before_zero:
.nops 0
after_zero:
movq $after_zero-before_zero, %rcx
