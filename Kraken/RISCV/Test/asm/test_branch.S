# RV32I/RV64I conditional branches (BEQ/BNE/BLT/BGE/BLTU/BGEU) and JAL/JALR loops

addi x6, x0, -1
addi x7, x0, 1
addi x8, x0, 0

# BEQ / BNE (taken and not-taken)
beq x6, x6, _beq_taken
addi x8, x8, 1
_beq_taken:
beq x6, x7, _beq_not_taken
addi x8, x8, 2
_beq_not_taken:
bne x6, x7, _bne_taken
addi x8, x8, 4
_bne_taken:
bne x6, x6, _bne_not_taken
addi x8, x8, 8
_bne_not_taken:

# BLT / BGE signed (-1 < 1)
blt x6, x7, _blt_taken
addi x8, x8, 16
_blt_taken:
bge x6, x7, _bge_not_taken
addi x8, x8, 32
_bge_not_taken:
bge x7, x6, _bge_taken
addi x8, x8, 64
_bge_taken:

# BLTU / BGEU unsigned (-1 >u 1)
bltu x7, x6, _bltu_taken
addi x8, x8, 128
_bltu_taken:
bltu x6, x7, _bltu_not_taken
addi x8, x8, 256
_bltu_not_taken:
bgeu x6, x7, _bgeu_taken
addi x8, x8, 512
_bgeu_taken:

# Random-input branches (exercises x1 vs x3 under --fuzz)
addi x9, x0, 0
blt x1, x3, _rand_blt
addi x9, x9, 1
_rand_blt:
bltu x1, x3, _rand_bltu
addi x9, x9, 2
_rand_bltu:
bge x1, x3, _rand_bge
addi x9, x9, 4
_rand_bge:
bgeu x1, x3, _rand_bgeu
addi x9, x9, 8
_rand_bgeu:

# Counted loop via BNE: sum 1 + 2 + 3 + 4 + 5 = 15
addi x10, x0, 5
addi x11, x0, 0
_sum_loop:
add x11, x11, x10
addi x10, x10, -1
bne x10, x0, _sum_loop

# Subroutine call/return in a loop via JAL and JALR
addi x12, x0, 4
addi x13, x0, 0
_call_loop:
jal x1, _accum
addi x12, x12, -1
bne x12, x0, _call_loop
jal x0, _after_accum
_accum:
add x13, x13, x12
addi x13, x13, 10
jalr x0, 0(x1)
_after_accum:

# JALR with non-zero odd offset: (x5 + 5) & ~1 == x5 + 4 skips one 4-byte instruction
addi x14, x0, 1
jal x5, _jalr_odd
addi x14, x14, 100
addi x14, x14, 50
jal x0, _after_jalr
_jalr_odd:
jalr x0, 5(x5)
_after_jalr:

# Clear absolute PC values from link registers before comparing final register state
addi x1, x0, 0
addi x5, x0, 0
