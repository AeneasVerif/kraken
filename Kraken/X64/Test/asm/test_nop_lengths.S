before_nops:
.nops 7
between_nops:
.nops 12
after_nops:
movq $between_nops-before_nops, %rax
movq $after_nops-between_nops, %rdx
