# Requires: rv64
# RV64IM-only instructions: ld, sd, lwu, addiw, slliw, srliw, sraiw,
# addw, subw, sllw, srlw, sraw, mulw, divw, divuw, remw, remuw;
# RV64 shifts >= 32; jalr rd, 0(rd) aliasing; fence and fence.i.

# Build 64-bit test values in x5, x6, x7 (with distinct upper & lower 32-bit halves)
lui x5, 0x80000          # 0xffffffff80000000 (-2^31)
addi x5, x5, -1          # 0xffffffff7fffffff
slli x6, x5, 33          # shift >= 32
srli x7, x6, 40          # logical right shift >= 32
srai x8, x6, 35          # arithmetic right shift >= 32

# Variable register shifts >= 32
addi x9, x0, 37
sll x10, x1, x9
srl x11, x1, x9
sra x12, x1, x9

# RV64 memory: sd, ld, lwu (zero-extending 32-bit load vs lw sign-extending)
sd x5, -16(x2)
ld x13, -16(x2)
lwu x14, -16(x2)
lwu x15, -12(x2)

# RV64I 32-bit word immediate ops: addiw, slliw, srliw, sraiw
addiw x16, x5, 1         # 0x7fffffff + 1 = 0x80000000 -> sign-extended 0xffffffff80000000
slliw x17, x16, 1        # 0x80000000 << 1 = 0
srliw x18, x16, 1        # 0x40000000
sraiw x19, x16, 4        # 0xfffffffff8000000

# RV64I 32-bit word register-register ops: addw, subw, sllw, srlw, sraw
addw x20, x1, x3
subw x21, x1, x3
sllw x22, x1, x9         # shamt = 37 & 31 = 5
srlw x23, x16, x9        # shamt = 37 & 31 = 5
sraw x24, x16, x9        # shamt = 37 & 31 = 5

# RV64M 32-bit word multiply/divide/remainder: mulw, divw, divuw, remw, remuw
addi x25, x0, -7
addi x26, x0, 3
mulw x27, x16, x26
divw x28, x16, x25
divuw x29, x16, x26
remw x30, x16, x25
remuw x31, x16, x26

# Edge cases: divw/remw by zero and INT32_MIN / -1
addi x25, x0, -1
divw x4, x16, x25        # INT32_MIN / -1 = INT32_MIN (sign-extended)
remw x26, x16, x25       # INT32_MIN % -1 = 0
divuw x25, x16, x0       # div by 0 -> -1 (0xffffffffffffffff)

# Memory ordering fences
fence rw, rw
fence iorw, iorw
fence.i

# JALR aliasing: jalr rd, 0(rd) reads old rd for jump target and writes pc+4 into rd
jal x1, _jalr_alias_setup
_jalr_alias_setup:
addi x5, x1, 12          # x5 := addr(_jalr_alias_land)
jalr x5, 0(x5)           # jumps to _jalr_alias_land; writes x5 := addr(_jalr_alias_setup) + 8
addi x29, x0, 99         # skipped!
_jalr_alias_land:
sub x5, x5, x1           # PC-independent check: x5 = 8
addi x1, x0, 0           # clear PC from x1 before comparing final state
