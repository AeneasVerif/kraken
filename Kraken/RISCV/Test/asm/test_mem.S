# RV32I/RV64I stack load/store round-trips (SB/SH/SW and LB/LH/LW/LBU/LHU)

# Allocate 64-byte aligned frame within Kraken's 800-byte stack [sp - 800, sp)
addi x2, x2, -64

# Verify initial 0xff stack fill with signed vs unsigned loads
lb x6, 0(x2)
lbu x7, 0(x2)
lh x8, 0(x2)
lhu x9, 0(x2)
lw x10, 0(x2)

# Byte store/load round-trips (negative 0x80 and positive 0x7f)
addi x5, x0, -128
sb x5, 0(x2)
addi x5, x0, 127
sb x5, 1(x2)
lb x11, 0(x2)
lbu x12, 0(x2)
lb x13, 1(x2)
lbu x14, 1(x2)

# Halfword store/load round-trips at 2-byte aligned offsets
addi x5, x0, -255
sh x5, 4(x2)
addi x5, x0, 1234
sh x5, 6(x2)
lh x15, 4(x2)
lhu x16, 4(x2)
lh x17, 6(x2)
lhu x18, 6(x2)

# Word store/load and little-endian byte/halfword aliasing at 4-byte aligned offset
lui x5, 0x807f0
addi x5, x5, 0x201
sw x5, 8(x2)
lw x19, 8(x2)
lb x20, 8(x2)
lb x21, 9(x2)
lb x22, 10(x2)
lb x23, 11(x2)
lbu x24, 11(x2)
lh x25, 8(x2)
lh x26, 10(x2)
lhu x27, 10(x2)

# Negative-offset stores/loads with random initial register values (x1, x3, x4)
addi x28, x2, 32
sw x1, -16(x28)
lw x29, -16(x28)
sh x3, -8(x28)
lhu x30, -8(x28)
sb x4, -1(x28)
lb x31, -1(x28)

# Load into x0 must leave x0 hardwired to zero
lw x0, 8(x2)

# Restore stack pointer
addi x2, x2, 64
