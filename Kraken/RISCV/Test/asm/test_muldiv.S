# RV32M/RV64M multiply, divide, and remainder (including div-by-0 and INT_MIN / -1)

# Multiply variants on random initial registers x1, x3
mul x8, x1, x3
mulh x9, x1, x3
mulhsu x10, x1, x3
mulhu x11, x1, x3

# Divide and remainder on random initial registers x1, x3
div x12, x1, x3
divu x13, x1, x3
rem x14, x1, x3
remu x15, x1, x3

# Non-trapping division and remainder by zero (RISC-V spec Table 7.1)
div x16, x1, x0
divu x17, x1, x0
rem x18, x1, x0
remu x19, x1, x0

# Construct -1 (x5), INT_MAX (x6), and INT_MIN (x7) portably for both RV32 and RV64
addi x5, x0, -1
srli x6, x5, 1
addi x7, x6, 1

# Signed overflow corner case: DIV(INT_MIN, -1) = INT_MIN, REM(INT_MIN, -1) = 0
div x20, x7, x5
rem x21, x7, x5
divu x22, x7, x5
remu x23, x7, x5

# Upper-half multiply edge cases with negative and unsigned operands
mul x24, x7, x5
mulh x25, x7, x5
mulhsu x26, x7, x5
mulhu x27, x7, x5

# Mixed-sign multiplication and division
addi x28, x0, -17
lui x29, 0x12345
addi x29, x29, 77
div x30, x29, x28
rem x31, x29, x28

# x0 immutability with M-extension ops
mul x0, x1, x3
div x0, x7, x5
