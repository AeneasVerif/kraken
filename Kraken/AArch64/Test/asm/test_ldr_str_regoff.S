# Undefined flags: n, z, c, v

// Allocate a 64-byte frame and address it through x9 (frame base) and x13 (frame base + 32)
sub sp, sp, #64
mov x9, sp
add x13, x9, #32

// 64-bit index, lsl #3: store at x9 + 16, read back through sp and with an immediate offset
mov x10, #2
str x1, [x9, x10, lsl #3]
ldr x11, [sp, x10, lsl #3]
ldr x8, [x9, #16]

// Negative 64-bit index, lsl #3: store at x13 - 8 = x9 + 24
mov x12, #-1
str x2, [x13, x12, lsl #3]
ldr x14, [x9, #24]

// Negative 64-bit index, sxtx without shift: load from x13 - 8
mov x15, #-8
ldr x16, [x13, x15, sxtx]

// Negative 32-bit index, sxtw #3: store at x13 - 16 = x9 + 16
mov w17, #-2
str x3, [x13, w17, sxtw #3]
ldr x18, [x9, x10, sxtx #3]

// uxtw #2 ignores the upper half of the index register: store at x9 + 12
mov x19, #3
movk x19, #0xffff, lsl #48
str w4, [x9, w19, uxtw #2]
ldr w20, [x9, #12]

// Negative 32-bit index, sxtw #2, 32-bit transfer: load from x13 - 4 (upper half of x2)
mov w21, #-1
ldr w22, [x13, w21, sxtw #2]

// Unshifted 64-bit index, unaligned 32-bit and 64-bit loads from untouched and written bytes
ldr w23, [x9, x10]
ldr x24, [x9, x10, lsl #0]
mov x25, #20
ldr x26, [x9, x25]

// Unshifted 32-bit index, sxtw: store at x13 + (-6), read back with a 64-bit index
mov w27, #-6
str w5, [x13, w27, sxtw]
mov x28, #26
ldr w29, [x9, x28]

// Clean up stack pointer
add sp, sp, #64
