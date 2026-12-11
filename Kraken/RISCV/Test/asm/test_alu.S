# RV32I/RV64I ALU immediate & register operations, shifts, slt/sltu, and x0 immutability

# Upper immediate (positive and bit-31-set sign-extended on RV64)
lui x5, 0x12345
lui x6, 0x80000

# Register-immediate arithmetic and logical ops
addi x7, x5, 42
addi x8, x5, -17
xori x9, x7, 0x555
ori x10, x7, 0x0f0
andi x11, x7, 0x7ff

# Immediate shifts (shift amounts in 0..31 so valid on both RV32I and RV64I)
slli x12, x7, 5
srli x13, x6, 4
srai x14, x6, 4

# Immediate signed vs unsigned comparisons
addi x15, x0, -1
slti x16, x15, 0
sltiu x17, x15, 1
slti x18, x15, -2
sltiu x19, x0, 1

# Register-register arithmetic, logical, and variable shifts (using random x1, x3 too)
add x20, x1, x3
sub x21, x1, x3
xor x22, x1, x3
or x23, x1, x3
and x24, x1, x3
addi x25, x0, 7
sll x26, x1, x25
srl x27, x6, x25
sra x28, x6, x25

# Register-register signed vs unsigned comparisons (-1 vs 1, and random x1 vs x3)
addi x29, x0, 1
slt x30, x15, x29
sltu x31, x15, x29
slt x4, x1, x3
sltu x25, x1, x3

# x0 immutability: writes to x0 must be discarded
addi x0, x1, 123
add x0, x1, x3
lui x0, 0x7ffff
addi x29, x0, 0
